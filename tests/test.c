/* Differential tests against tests/ref.h, hand-written cases, and guard pages
   to catch out-of-bounds reads and writes. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <sys/mman.h>
#include <unistd.h>
#endif
#include "vjson.h"
#include "ref.h"

static uint64_t rng = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static int failures = 0;
#define CHECK(c, ...) do { if (!(c)) { failures++; fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); if (failures > 20) exit(1); } } while (0)

static void require(int ok, const char *what) {
  if (!ok) { fprintf(stderr, "%s failed\n", what); exit(1); }
}
#if defined(_WIN32)
static size_t page_size(void) { SYSTEM_INFO info; GetSystemInfo(&info); return info.dwPageSize; }
static uint8_t *map_pages(size_t n) {
  uint8_t *p = VirtualAlloc(NULL, n, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
  require(p != NULL, "VirtualAlloc");
  return p;
}
static void protect(uint8_t *p, size_t n, DWORD access) {
  DWORD old;
  require(VirtualProtect(p, n, access, &old), "VirtualProtect");
}
static void no_access(uint8_t *p, size_t n) { protect(p, n, PAGE_NOACCESS); }
static void read_only(uint8_t *p, size_t n) { protect(p, n, PAGE_READONLY); }
static void read_write(uint8_t *p, size_t n) { protect(p, n, PAGE_READWRITE); }
#else
static size_t page_size(void) { return (size_t)sysconf(_SC_PAGESIZE); }
static uint8_t *map_pages(size_t n) {
  uint8_t *p = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  require(p != MAP_FAILED, "mmap");
  return p;
}
static void no_access(uint8_t *p, size_t n) { require(!mprotect(p, n, PROT_NONE), "mprotect"); }
static void read_only(uint8_t *p, size_t n) { require(!mprotect(p, n, PROT_READ), "mprotect"); }
static void read_write(uint8_t *p, size_t n) { require(!mprotect(p, n, PROT_READ | PROT_WRITE), "mprotect"); }
#endif

/* An arena with an inaccessible page on each side. Buffers are placed against
   either end, so reads and writes past both ends fault. */
typedef struct { uint8_t *data; size_t len; } arena;
static arena arena_new(size_t n) {
  size_t pg = page_size();
  size_t len = (n + pg - 1) / pg * pg + pg;
  uint8_t *base = map_pages(len + 2 * pg);
  no_access(base, pg);
  no_access(base + pg + len, pg);
  return (arena){base + pg, len};
}
static uint8_t *arena_end(arena a, size_t n) { return a.data + a.len - n; }

enum { BIG = 1 << 21 };
static arena src_arena, tape_arena;
static vjson_entry *want;

static void show(const uint8_t *s, size_t n) {
  fprintf(stderr, "  input (%zu bytes): ", n);
  for (size_t i = 0; i < n && i < 120; i++) fprintf(stderr, s[i] >= 32 && s[i] < 127 ? "%c" : "\\x%02x", s[i]);
  fputc('\n', stderr);
}

/* Parse with a tape of exactly cap entries, both buffers against a guard page. */
typedef int32_t (*parser)(vjson_entry *, size_t, const uint8_t *, size_t);
static int32_t parse_at(parser f, const uint8_t *in, size_t n, size_t cap, int low, vjson_entry **tape) {
  uint8_t *src = low ? src_arena.data : arena_end(src_arena, n);
  vjson_entry *t = (vjson_entry *)(low ? tape_arena.data : arena_end(tape_arena, cap * sizeof *t));
  memcpy(src, in, n);
  if (n < 4096) read_only(src_arena.data, src_arena.len); /* catch even a write that restores the byte */
  int32_t r = f(t, cap, src, n);
  if (n < 4096) read_write(src_arena.data, src_arena.len);
  *tape = t;
  return r;
}

/* Returns what the parser says with enough room. */
static int32_t check_with(parser f, parser ref, const char *name, const uint8_t *in, size_t n) {
  vjson_entry *t;
  int32_t full = ref(want, n, in, n);
  /* the smallest capacity that gives the full answer, and one less */
  size_t lo = 0, hi = n;
  while (lo < hi && n < 4096) {
    size_t mid = lo + (hi - lo) / 2;
    if (ref(want, mid, in, n) == full) hi = mid;
    else lo = mid + 1;
  }
  size_t caps[] = {n, hi, hi ? hi - 1 : 0, n ? rnd() % n : 0};
  for (int i = 0; i < 4; i++) {
    int32_t w = ref(want, caps[i], in, n);
    int32_t r = parse_at(f, in, n, caps[i], i & 1, &t);
    CHECK(r == w, "%s cap=%zu got %d want %d", name, caps[i], r, w);
    if (r != w) show(in, n);
    else if (r > 0) {
      int same = !memcmp(t, want, (size_t)r * sizeof *t);
      CHECK(same, "tape differs");
      if (!same) show(in, n);
    }
  }
  CHECK(full != 0 || n == 0, "a tape as long as the input was too short");
  return full;
}
static int32_t check(const uint8_t *in, size_t n) {
  return check_with(vjson_parse_allow_duplicates, ref_parse, "allow_duplicates", in, n);
}
static int32_t check_strict(const uint8_t *in, size_t n) { return check_with(vjson_parse, ref_parse_strict, "strict", in, n); }

/* Decode every string on the tape and compare. */
static void check_strings(const uint8_t *in, size_t n) {
  static vjson_entry tape[1 << 16];
  static uint8_t ref_out[1 << 16];
  if (n >= sizeof ref_out) return;
  int32_t k = vjson_parse_allow_duplicates(tape, n, in, n);
  for (int32_t i = 0; i < k; i++) {
    if (in[tape[i].start] != '"') continue;
    size_t len = tape[i].stop - tape[i].start - 2;
    uint8_t *src = arena_end(src_arena, len), *dst = arena_end(tape_arena, len);
    memcpy(src, in + tape[i].start + 1, len);
    int32_t r = vjson_unescape(dst, src, len);
    size_t w = ref_unescape(ref_out, src, len);
    CHECK((size_t)r == w && !memcmp(dst, ref_out, w), "unescape got %d want %zu", r, w);
    if ((size_t)r != w) show(src, len);
  }
}

static void accepts(const char *s) {
  int32_t r = check((const uint8_t *)s, strlen(s));
  CHECK(r > 0, "rejected: %s", s);
  CHECK(check_strict((const uint8_t *)s, strlen(s)) == r, "strict parser rejected: %s", s);
  check_strings((const uint8_t *)s, strlen(s));
}
static void rejects(const char *s, size_t offset) {
  int32_t r = check((const uint8_t *)s, strlen(s));
  CHECK(r < 0 && vjson_error_offset(r) == offset, "expected an error at %zu, got %d: %s", offset, r, s);
  CHECK(check_strict((const uint8_t *)s, strlen(s)) == r, "strict parser disagrees: %s", s);
}
static void repeats(const char *s, size_t offset) {
  int32_t r = check_strict((const uint8_t *)s, strlen(s));
  CHECK(r < 0 && vjson_error_offset(r) == offset, "expected a repeat at %zu, got %d: %s", offset, r, s);
  CHECK(check((const uint8_t *)s, strlen(s)) > 0, "a repeat is not a syntax error: %s", s);
}

static void cases(void) {
  static const char *good[] = {
    "null", "true", "false", "0", "-0", "1", "-1", "10", "0.0", "1.50", "0e0", "1E+9", "1e-9", "-0.1e10",
    "123456789012345678901234567890", "\"\"", "\"a\"", "[]", "{}", " [ ] ", "\t{\n}\r ", "[[]]", "[{}]",
    "[1,2,3]", "[ 1 , 2 ]", "{\"a\":1}", "{ \"a\" : 1 , \"b\" : [ ] }", "{\"\":{\"\":{}}}", "{\"a\":{\"a\":[{\"a\":1},{\"a\":2}]}}",
    "{\"a\":\"b\",\"b\":\"a\",\"A\":0,\"\":0,\"aa\":0}", "{\"\\u00e9\":0,\"e\\u0301\":0}", "[\"a\",\"a\"]",
    "[0,-0,1e1,\"x\",null,true,false,[],{}]", "\"\\\"\\\\\\/\\b\\f\\n\\r\\t\"", "\"\\u0000\\u0041\\uFFFF\\uD7FF\\uE000\"",
    "\"\\uD834\\uDD1E\\udbff\\udfff\\ud800\\udc00\"", "\"\x7f\"", "\"\xC2\x80\xDF\xBF\"", "\"\xE0\xA0\x80\xED\x9F\xBF\xEE\x80\x80\xEF\xBF\xBF\"",
    "\"\xF0\x90\x80\x80\xF4\x8F\xBF\xBF\"", "\"\xEF\xBB\xBF\"", "[true]", "[1]\n", "-9.99E-99"};
  for (size_t i = 0; i < sizeof good / sizeof *good; i++) accepts(good[i]);
  static const struct { const char *s; size_t at; } bad[] = {
    {"", 0}, {" ", 1}, {"n", 1}, {"nul", 3}, {"nulL", 3}, {"True", 0}, {"NaN", 0}, {"Infinity", 0}, {"-", 1}, {"-a", 1},
    {"+1", 0}, {"01", 1}, {"-01", 2}, {"1.", 2}, {".5", 0}, {"1.e1", 2}, {"1e", 2}, {"1e+", 3}, {"0x1", 1}, {"1 2", 2},
    {"1_0", 1}, {"[", 1}, {"[1", 2}, {"[1,", 3}, {"[1,]", 3}, {"[,1]", 1}, {"[1 2]", 3}, {"[1}", 2}, {"]", 0}, {"[]]", 2},
    {"{", 1}, {"{,", 1}, {"{a:1}", 1}, {"{'a':1}", 1}, {"{\"a\"}", 4}, {"{\"a\" 1}", 5}, {"{\"a\":}", 5}, {"{\"a\":1,}", 7},
    {"{\"a\":1]", 6}, {"{\"a\":1 \"b\":2}", 7}, {"{1:1}", 1}, {"{\"a\":1}}", 7}, {"[}", 1}, {"{]", 1}, {"\"", 1}, {"\"a", 2},
    {"'a'", 0}, {"\"\n\"", 1}, {"\"\t\"", 1}, {"\"\x1f\"", 1}, {"\"\\x\"", 2}, {"\"\\", 2}, {"\"\\u\"", 3}, {"\"\\u123\"", 6},
    {"\"\\u123g\"", 6}, {"\"\\U0041\"", 2}, {"\"\\uD800\"", 7}, {"\"\\uD800\\n\"", 8}, {"\"\\uD800\\u0041\"", 9},
    {"\"\\uD800\\uD800\"", 10}, {"\"\\uDC00\"", 4}, {"\"\\uDFFF\\uD800\"", 4}, {"\"\x80\"", 1}, {"\"\xC0\x80\"", 1}, {"\"\xC1\xBF\"", 1},
    {"\"\xC2\"", 2}, {"\"\xE0\x80\x80\"", 2}, {"\"\xE0\x9F\xBF\"", 2}, {"\"\xED\xA0\x80\"", 2}, {"\"\xF0\x8F\xBF\xBF\"", 2},
    {"\"\xF4\x90\x80\x80\"", 2}, {"\"\xF5\x80\x80\x80\"", 1}, {"\"\xFF\"", 1}, {"\xEF\xBB\xBF{}", 0}, {"\xFE\xFF", 0},
    {"[1]//", 3}, {"/**/1", 0}, {"[1]\f", 3}, {"\v1", 0}, {"\xC2\xA0" "1", 0}, {"\"a\" \"b\"", 4}, {"nullnull", 4}, {"[true false]", 6}};
  for (size_t i = 0; i < sizeof bad / sizeof *bad; i++) rejects(bad[i].s, bad[i].at);
  static const struct { const char *s; size_t at; } twice[] = {
    {"{\"a\":1,\"a\":2}", 7}, {"{\"\":1,\"\":2}", 6}, {"{\"a\":1,\"\\u0061\":2}", 7}, {"[{\"b\":{\"x\":0,\"y\":0,\"x\":0}}]", 19},
    {"{\"b\":1,\"a\":1,\"a\":1,\"b\":1}", 13}, {"{\"a\":[{\"b\":1,\"b\":1}],\"a\":1}", 21}, {"{\"/\":0,\"\\/\":0}", 7},
    {"{\"\\n\":0,\"\\u000a\":0}", 8}, {"{\"\xC3\xA9\":0,\"\\u00E9\":0}", 8}, {"{\"\xF0\x9F\x98\x80\":0,\"\\ud83d\\uDE00\":0}", 10}};
  for (size_t i = 0; i < sizeof twice / sizeof *twice; i++) repeats(twice[i].s, twice[i].at);
  /* NUL is not white space and does not end the input. */
  CHECK(check((const uint8_t *)"1\0", 2) == -2, "trailing NUL");
  CHECK(check((const uint8_t *)"\"\0\"", 3) == -2, "NUL in a string");
}

/* Fast comparison for the exhaustive loops. */
static void quick_with(parser f, parser ref, const uint8_t *s, size_t n) {
  vjson_entry a[24], b[24];
  int32_t r = f(a, 24, s, n), w = ref(b, 24, s, n);
  int same = r == w && (r <= 0 || !memcmp(a, b, (size_t)r * sizeof *a));
  CHECK(same, "got %d want %d", r, w);
  if (!same) show(s, n);
}
static void quick(const uint8_t *s, size_t n) {
  quick_with(vjson_parse_allow_duplicates, ref_parse, s, n);
  quick_with(vjson_parse, ref_parse_strict, s, n);
}

static void exhaustive(void) {
  /* every byte at every position of a document that visits most states */
  static const char *templates[] = {
    "[{\"a\\n\":-1.5e+3,\"b\":[]},true,false,null]", "\"\\uD834\\uDD1E\xC3\xA9\xE2\x82\xAC\xF0\x9F\x98\x80\"", " { } ", "0", "-0.0E-0 ",
    "[\"more than 32 plain characters in a row\",1]"};
  for (size_t t = 0; t < sizeof templates / sizeof *templates; t++) {
    uint8_t buf[64];
    size_t n = strlen(templates[t]);
    for (size_t i = 0; i < n; i++)
      for (int c = 0; c < 256; c++) {
        memcpy(buf, templates[t], n);
        buf[i] = (uint8_t)c;
        quick(buf, n);
        quick(buf, i + 1); /* and cut off right there */
      }
  }
  /* UTF-8: every first and second byte, with edge values after them */
  static const uint8_t edge[] = {0x22, 0x7F, 0x80, 0xBF, 0xC0};
  for (int a = 0; a < 256; a++)
    for (int b = 0; b < 256; b++)
      for (int c = 0; c < 5; c++)
        for (int d = 0; d < 5; d++) {
          uint8_t s[] = {'"', (uint8_t)a, (uint8_t)b, edge[c], edge[d], '"'};
          quick(s, sizeof s);
        }
  /* every 16-bit escape alone, and next to the edges of the surrogate ranges */
  static const unsigned after[] = {0x0041, 0xD7FF, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0xE000};
  for (unsigned u = 0; u < 0x10000; u++) {
    char s[32];
    int n = snprintf(s, sizeof s, u & 1 ? "\"\\u%04x\"" : "\"\\u%04X\"", u);
    quick((uint8_t *)s, (size_t)n);
    if (u < 0xD800 || u > 0xDFFF) check_strings((uint8_t *)s, (size_t)n);
    for (int i = 0; i < 7; i++) {
      n = snprintf(s, sizeof s, "\"\\u%04X\\u%04X\"", u, after[i]);
      quick((uint8_t *)s, (size_t)n);
      if (u % 97 == 0 || (u >= 0xD800 && u < 0xDC00)) check_strings((uint8_t *)s, (size_t)n);
    }
  }
}

/* Every way to write a character is the same key, and no two characters are.
   The "a" after each one shows that both spellings end in the same place. */
static size_t utf8(uint8_t *d, uint32_t c) {
  if (c < 0x80) { d[0] = (uint8_t)c; return 1; }
  size_t more = c < 0x800 ? 1 : c < 0x10000 ? 2 : 3;
  d[0] = (uint8_t)((0xFF80 >> more) | c >> (6 * more));
  for (size_t i = 1; i <= more; i++) d[i] = (uint8_t)(0x80 | (c >> (6 * (more - i)) & 0x3F));
  return more + 1;
}
static size_t two_keys(uint8_t *d, const uint8_t *a, size_t na, const uint8_t *b, size_t nb) {
  uint8_t *p = d;
  memcpy(p, "{\"", 2); p += 2; memcpy(p, a, na); p += na;
  memcpy(p, "\":0,\"", 5); p += 5; memcpy(p, b, nb); p += nb;
  memcpy(p, "\":0}", 4);
  return (size_t)(p + 4 - d);
}
static void spellings(int step) {
  vjson_entry t[24];
  for (uint32_t c = 0; c < 0x110000; c += (uint32_t)step) {
    if (c >= 0xD800 && c < 0xE000) continue;
    char escape[16];
    uint8_t raw[8], next[16], doc[64];
    size_t ne = (size_t)(c < 0x10000 ? snprintf(escape, sizeof escape, "\\u%04xa", c)
                                     : snprintf(escape, sizeof escape, "\\u%04X\\u%04xa", 0xD7C0 + (c >> 10), 0xDC00 + (c & 0x3FF)));
    size_t nr = utf8(raw, c), n;
    raw[nr++] = 'a';
    if (c >= 0x20 && c != '"' && c != '\\') {
      n = two_keys(doc, (uint8_t *)escape, ne, raw, nr);
      CHECK(vjson_parse(t, 24, doc, n) == -(int32_t)(ne + 6) - 1, "U+%04X and its escape differ", c);
    }
    uint32_t other = c ^ (1u << (rnd() % 17));
    if (other >= 0x110000 || (other >= 0xD800 && other < 0xE000) || other < 0x20 || other == '"' || other == '\\') continue;
    size_t no = utf8(next, other);
    next[no++] = 'a';
    n = two_keys(doc, (uint8_t *)escape, ne, next, no);
    CHECK(vjson_parse(t, 24, doc, n) == 5, "U+%04X and U+%04X are the same key", c, other);
  }
  /* every three of these as the keys of one object */
  static const char *word[] = {"", "a", "\\u0061", "b", "ab", "a\\u0062", "aa", "\\\\", "\\u005c", "\\/", "/", "\\t", "\\u0009", "\\\"", "\\u0022", "\\u0000",
                               "\x7f", "\xC2\x80", "\\u0080", "\xDF\xBF", "\\u07ff", "\xE0\xA0\x80", "\xEF\xBF\xBF", "\\uFFFF", "\xF0\x90\x80\x80", "\\uD800\\uDC00", "\xF4\x8F\xBF\xBF", "\\uDBFF\\uDFFF", "a\xF0\x90\x80\x80"};
  enum { WORDS = sizeof word / sizeof *word };
  for (int a = 0; a < WORDS; a++)
    for (int b = 0; b < WORDS; b++)
      for (int c = 0; c < WORDS; c++) {
        char s[80];
        int n = snprintf(s, sizeof s, "{\"%s\":0,\"%s\":[],\"%s\":{}}", word[a], word[b], word[c]);
        quick((uint8_t *)s, (size_t)n);
      }
}

/* Objects of every size around the powers of two that the sort works in, with
   few enough names that repeats are common. */
static void many_keys(int rounds) {
  static uint8_t buf[1 << 14];
  for (int i = 0; i < rounds; i++) {
    size_t n = 0, keys = rnd() % (i % 8 ? 20 : 140), names = 1 + rnd() % (rnd() % 2 ? 1000000 : 4 * keys + 1);
    int shape = (int)(rnd() % 4);
    buf[n++] = '{';
    for (size_t k = 0; k < keys; k++) {
      unsigned long long v = shape == 0 ? k : shape == 1 ? keys - k : rnd() % names;
      n += (size_t)snprintf((char *)buf + n, sizeof buf - n, "%s\"%s%llu\":%s", k ? "," : "", shape == 3 ? "a common beginning " : "", v, rnd() % 8 ? "0" : "{\"0\":[1]}");
    }
    buf[n++] = '}';
    check_strict(buf, n);
  }
  /* large ones, and the answer known in advance */
  uint8_t *big = src_arena.data;
  for (int shape = 0; shape < 3; shape++) {
    enum { KEYS = 100000 };
    size_t n = 0, last = 0;
    big[n++] = '{';
    for (uint32_t k = 0; k < KEYS; k++) {
      uint32_t v = shape == 0 ? k : shape == 1 ? KEYS - 1 - k : (uint32_t)(k * 7919ull % KEYS);
      last = n;
      n += (size_t)snprintf((char *)big + n, BIG - n, "\"key%06u\":0,", v);
    }
    big[n - 1] = '}';
    vjson_entry *t = (vjson_entry *)tape_arena.data;
    CHECK(vjson_parse(t, BIG, big, n) == 2 * KEYS + 1, "large object, shape %d", shape);
    CHECK(vjson_parse(t, 4 * KEYS + 1, big, n) == 2 * KEYS + 1, "large object, least capacity");
    CHECK(vjson_parse(t, 4 * KEYS, big, n) == 0, "large object, one entry short");
    memcpy(big + last, big + 1, 11);
    CHECK(vjson_parse(t, BIG, big, n) == -(int32_t)last - 1, "large object with a repeat, shape %d", shape);
  }
}

/* Random documents, then random damage. */
static uint8_t *gen_p, *gen_end;
static void put(const char *s) { while (*s && gen_p < gen_end) *gen_p++ = (uint8_t)*s++; }
static void gen_ws(void) { static const char *w[] = {"", "", "", " ", "\n", "\t ", "\r\n"}; put(w[rnd() % 7]); }
static void gen_string(void) {
  static const char *part[] = {"a", "key", "0", " ", "\\n", "\\\"", "\\\\", "\\/", "\\u0041", "\\u00e9", "\\uD83D\\uDE00", "\\uFFFF",
                               "\xC3\xA9", "\xE2\x82\xAC", "\xED\x9F\xBF", "\xF0\x9F\x98\x80", "[", "}", ":", ","};
  put("\"");
  for (uint64_t n = rnd() % 6; n; n--) put(part[rnd() % 20]);
  put("\"");
}
static void gen_value(int depth) {
  static const char *lit[] = {"null", "true", "false", "0", "-0", "7", "-12", "3.25", "1e5", "6.02E+23", "-1.0e-7", "100"};
  uint64_t kind = rnd() % (depth > 0 ? 8 : 4);
  if (kind < 2) put(lit[rnd() % 12]);
  else if (kind < 4) gen_string();
  else {
    int object = kind & 1;
    put(object ? "{" : "[");
    gen_ws();
    for (uint64_t n = rnd() % 5, i = 0; i < n; i++) {
      if (i) { put(","); gen_ws(); }
      if (object) { gen_string(); gen_ws(); put(":"); gen_ws(); }
      gen_value(depth - 1);
      gen_ws();
    }
    put(object ? "}" : "]");
  }
}
static void random_documents(int rounds) {
  static uint8_t buf[1 << 14];
  static const char bytes[] = "[]{}\",:\\u0-9.eEtfn \n";
  int valid = 0, invalid = 0;
  for (int i = 0; i < rounds; i++) {
    gen_p = buf; gen_end = buf + sizeof buf;
    gen_ws(); gen_value((int)(rnd() % 7)); gen_ws();
    size_t n = (size_t)(gen_p - buf);
    if (n == sizeof buf) continue;
    CHECK(check(buf, n) > 0, "generated document rejected");
    check_strict(buf, n);
    check_strings(buf, n);
    for (int j = 0; j < 4; j++) {
      size_t at = rnd() % (n + 1), m = n;
      switch (rnd() % 5) {
        case 0: if (at < n) buf[at] = (uint8_t)rnd(); break;
        case 1: if (at < n) buf[at] = (uint8_t)bytes[rnd() % (sizeof bytes - 1)]; break;
        case 2: if (n) { memmove(buf + at, buf + at + 1, n > at ? n - at - 1 : 0); m = n > at ? n - 1 : n; } break;
        case 3: m = at; break;
        default: if (n < sizeof buf) { memmove(buf + at + 1, buf + at, n - at); buf[at] = (uint8_t)bytes[rnd() % (sizeof bytes - 1)]; m = n + 1; }
      }
      n = m;
      if (check(buf, n) > 0) { valid++; check_strings(buf, n); } else invalid++;
      check_strict(buf, n);
    }
  }
  printf("random damage: %d still valid, %d rejected\n", valid, invalid);
}

/* The decoder must stay in bounds even on text the parser rejects. */
static void unescape_garbage(int rounds) {
  static const char bytes[] = "\\\\\\\\uuudD89abcCfF0123xn\"";
  for (int i = 0; i < rounds; i++) {
    size_t n = rnd() % 40;
    uint8_t *src = arena_end(src_arena, n), *dst = arena_end(tape_arena, n);
    for (size_t j = 0; j < n; j++) src[j] = rnd() % 8 ? (uint8_t)bytes[rnd() % (sizeof bytes - 1)] : (uint8_t)rnd();
    int32_t r = vjson_unescape(dst, src, n);
    CHECK(r >= 0 && (size_t)r <= n, "unescape wrote %d of %zu", r, n);
  }
}

/* Deep nesting, whole and broken in every way a parser stack can be left
   half-unwound. The shape of CVE-2026-143945. */
static void nesting(void) {
  enum { DEPTH = 1000 };
  static uint8_t buf[DEPTH * 8];
  static const char *open[] = {"[", "{\"a\":", "[0,", "{\"a\":0,\"b\":"}, *tail[] = {"", "]", "}", ",", ":", "1", "\"", "\"\\", "x", "1]", "1}", "1,]", "{\"a\"", "{\"a\":1", "\"\\ud800\""};
  for (size_t o = 0; o < 4; o++)
    for (size_t t = 0; t < sizeof tail / sizeof *tail; t++)
      for (size_t depth = 1; depth <= 300; depth = depth * 3 / 2 + 1) {
        size_t n = 0;
        for (size_t i = 0; i < depth; i++) {
          const char *s = open[(o + (t & 1 ? i : 0)) % 4];
          memcpy(buf + n, s, strlen(s)); n += strlen(s);
        }
        memcpy(buf + n, tail[t], strlen(tail[t])); n += strlen(tail[t]);
        check(buf, n);
      }
  uint8_t *big = arena_end(src_arena, BIG);
  vjson_entry *t = (vjson_entry *)tape_arena.data;
  memset(big, '[', BIG / 2);
  memset(big + BIG / 2, ']', BIG / 2);
  CHECK(vjson_parse(t, BIG, big, BIG) == BIG / 2, "a million nested arrays");
  for (size_t i = 0; i < BIG / 2; i++) if (t[i].start != i || t[i].stop != BIG / 2) { CHECK(0, "nested tape at %zu", i); break; }
  big[BIG - 1] = '}';
  CHECK(vjson_parse(t, BIG, big, BIG) == -BIG, "wrong last bracket");
  CHECK(vjson_parse(t, BIG, big, BIG - 1) == -BIG, "one bracket short");
  CHECK(vjson_parse(t, BIG / 2 - 1, big, BIG) == 0, "one entry short");
}

static void limits(void) {
  /* Neither pointer may be touched. */
  uint8_t *bad = src_arena.data - 1;
  CHECK(vjson_parse((vjson_entry *)bad, SIZE_MAX, bad, VJSON_MAX_INPUT + 1) == VJSON_TOO_LARGE, "parse limit");
  CHECK(vjson_parse((vjson_entry *)bad, SIZE_MAX, bad, SIZE_MAX) == VJSON_TOO_LARGE, "parse SIZE_MAX");
  CHECK(vjson_parse_allow_duplicates((vjson_entry *)bad, SIZE_MAX, bad, VJSON_MAX_INPUT + 1) == VJSON_TOO_LARGE, "allow_duplicates limit");
  CHECK(vjson_unescape(bad, bad, VJSON_MAX_INPUT + 1) == VJSON_TOO_LARGE, "unescape limit");
  if (sizeof(void *) == 4) { /* a buffer this large cannot exist, so it is really much smaller */
    size_t n = SIZE_MAX / sizeof(vjson_entry) + 1;
    CHECK(vjson_parse((vjson_entry *)bad, n, bad, n) == VJSON_TOO_LARGE, "impossible tape");
    CHECK(vjson_parse_allow_duplicates((vjson_entry *)bad, n, bad, n) == VJSON_TOO_LARGE, "impossible tape");
    CHECK(vjson_parse((vjson_entry *)bad, n, bad, 1) == VJSON_TOO_LARGE, "impossible tape, short input");
    CHECK(vjson_parse_allow_duplicates((vjson_entry *)bad, n, bad, 1) == VJSON_TOO_LARGE, "impossible tape, short input");
  }
  CHECK(vjson_parse(NULL, 0, NULL, 0) == -1 && vjson_parse_allow_duplicates(NULL, 0, NULL, 0) == -1, "empty input");
  CHECK(vjson_unescape(NULL, NULL, 0) == 0, "empty string");
  vjson_entry e;
  CHECK(vjson_parse(&e, SIZE_MAX / sizeof e, (const uint8_t *)"1", 1) == 1, "huge capacity");
  CHECK(vjson_parse_allow_duplicates(&e, SIZE_MAX / sizeof e, (const uint8_t *)"1", 1) == 1, "huge capacity");
  /* The proofs need this limit. Nothing after a wrong first byte is read, so the rest need not exist. */
  CHECK(VJSON_MAX_INPUT == 2147483646, "longest input");
  CHECK(vjson_parse(&e, 1, (const uint8_t *)"]", VJSON_MAX_INPUT) == -1, "parse longest input");
  CHECK(vjson_parse_allow_duplicates(&e, 1, (const uint8_t *)"]", VJSON_MAX_INPUT) == -1, "allow_duplicates longest input");
}

#if defined(_WIN32) && defined(__x86_64__)
typedef struct { uint8_t xmm[10][16]; uint64_t rdi, rsi, rbx, rbp, r12; } saved_regs;
typedef struct { void *fn; uint64_t arg[4]; } call;
int64_t call_with_regs(const call *c, const saved_regs *before, saved_regs *after);

/* Load the registers that Windows callers expect preserved, call c->fn with
   the Windows convention and record them again. r13 and r14 are preserved too,
   and hold what is needed after the call. */
__asm__(
  ".intel_syntax noprefix\n.globl call_with_regs\n"
  "call_with_regs:\n"
  "push rbx\n push rbp\n push rdi\n push rsi\n push r12\n push r13\n push r14\n"
  "sub rsp, 192\n" /* 32 bytes of home space, then this function's own xmm6-15 */
  ".irp i, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15\n movdqu [rsp + 32 + 16 * (\\i - 6)], xmm\\i\n .endr\n"
  "mov r13, r8\n mov rax, rcx\n"
  ".irp i, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15\n movdqu xmm\\i, [rdx + 16 * (\\i - 6)]\n .endr\n"
  "mov rdi, [rdx + 160]\n mov rsi, [rdx + 168]\n mov rbx, [rdx + 176]\n mov rbp, [rdx + 184]\n mov r12, [rdx + 192]\n"
  "mov rcx, [rax + 8]\n mov rdx, [rax + 16]\n mov r8, [rax + 24]\n mov r9, [rax + 32]\n"
  "call [rax]\n"
  ".irp i, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15\n movdqu [r13 + 16 * (\\i - 6)], xmm\\i\n .endr\n"
  "mov [r13 + 160], rdi\n mov [r13 + 168], rsi\n mov [r13 + 176], rbx\n mov [r13 + 184], rbp\n mov [r13 + 192], r12\n"
  ".irp i, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15\n movdqu xmm\\i, [rsp + 32 + 16 * (\\i - 6)]\n .endr\n"
  "add rsp, 192\n"
  "pop r14\n pop r13\n pop r12\n pop rsi\n pop rdi\n pop rbp\n pop rbx\n ret\n.att_syntax prefix\n");

static void windows_registers(void) {
  static const char doc[] = "[{\"a\":1,\"b\":\"\\u00e9\",\"c\":[2,3]},{\"\\n\":{},\"z\":0}]";
  vjson_entry tape[64];
  uint8_t text[64];
  const call calls[] = {
    {(void *)vjson_parse, {(uint64_t)tape, 64, (uint64_t)doc, sizeof doc - 1}},
    {(void *)vjson_parse_allow_duplicates, {(uint64_t)tape, 64, (uint64_t)doc, sizeof doc - 1}},
    {(void *)vjson_unescape, {(uint64_t)text, (uint64_t)"\\u20ac and \\t", 13, 0}}};
  const int64_t want_result[] = {15, 15, 9};
  for (int i = 0; i < 3; i++) {
    saved_regs before, after;
    for (size_t j = 0; j < sizeof before; j++) ((uint8_t *)&before)[j] = (uint8_t)rnd();
    int32_t r = (int32_t)call_with_regs(&calls[i], &before, &after);
    CHECK(r == want_result[i], "call %d with saved registers gave %d", i, r);
    CHECK(!memcmp(&before, &after, sizeof before), "call %d changed a register Windows expects preserved", i);
  }
  printf("Windows saved registers preserved\n");
}
#endif

int main(void) {
  src_arena = arena_new(BIG);
  tape_arena = arena_new((size_t)BIG * sizeof(vjson_entry));
  want = malloc((size_t)BIG * sizeof *want);
  require(want != NULL, "malloc");
  int quick_run = getenv("VJSON_TEST_QUICK") != NULL;
  cases();
  limits();
  nesting();
  exhaustive();
  spellings(quick_run ? 97 : 1);
  many_keys(quick_run ? 500 : 20000);
  random_documents(quick_run ? 1000 : 20000);
  unescape_garbage(quick_run ? 5000 : 200000);
#if defined(_WIN32) && defined(__x86_64__)
  windows_registers();
#endif
  if (failures) { fprintf(stderr, "%d failures\n", failures); return 1; }
  printf("all tests passed (%s)\n", vjson_impl());
  return 0;
}
