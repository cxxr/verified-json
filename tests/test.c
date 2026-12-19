/* Differential tests against tests/ref.h, hand-written cases, and guard pages
   to catch out-of-bounds reads and writes. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "vjson.h"
#include "ref.h"

static uint64_t rng = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static int failures = 0;
#define CHECK(c, ...) do { if (!(c)) { failures++; fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); if (failures > 20) exit(1); } } while (0)

static void require(int ok, const char *what) {
  if (!ok) { fprintf(stderr, "%s failed\n", what); exit(1); }
}
static size_t page_size(void) { return (size_t)sysconf(_SC_PAGESIZE); }
static uint8_t *map_pages(size_t n) {
  uint8_t *p = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  require(p != MAP_FAILED, "mmap");
  return p;
}
static void no_access(uint8_t *p, size_t n) { require(!mprotect(p, n, PROT_NONE), "mprotect"); }
static void read_only(uint8_t *p, size_t n) { require(!mprotect(p, n, PROT_READ), "mprotect"); }
static void read_write(uint8_t *p, size_t n) { require(!mprotect(p, n, PROT_READ | PROT_WRITE), "mprotect"); }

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
static int32_t parse_at(const uint8_t *in, size_t n, size_t cap, int low, vjson_entry **tape) {
  uint8_t *src = low ? src_arena.data : arena_end(src_arena, n);
  vjson_entry *t = (vjson_entry *)(low ? tape_arena.data : arena_end(tape_arena, cap * sizeof *t));
  memcpy(src, in, n);
  if (n < 4096) read_only(src_arena.data, src_arena.len); /* catch even a write that restores the byte */
  int32_t r = vjson_parse(t, cap, src, n);
  if (n < 4096) read_write(src_arena.data, src_arena.len);
  *tape = t;
  return r;
}

static int32_t check(const uint8_t *in, size_t n) {
  vjson_entry *t;
  int32_t full = ref_parse(want, n, in, n);
  size_t used = full > 0 ? (size_t)full : 0;
  size_t caps[] = {n, used, used ? used - 1 : 0, n ? rnd() % n : 0};
  for (int i = 0; i < 4; i++) {
    int32_t w = i ? ref_parse(want, caps[i], in, n) : full;
    int32_t r = parse_at(in, n, caps[i], i & 1, &t);
    CHECK(r == w, "cap=%zu got %d want %d", caps[i], r, w);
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

/* Decode every string on the tape and compare. */
static void check_strings(const uint8_t *in, size_t n) {
  static vjson_entry tape[1 << 16];
  static uint8_t ref_out[1 << 16];
  if (n >= sizeof ref_out) return;
  int32_t k = vjson_parse(tape, n, in, n);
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
  check_strings((const uint8_t *)s, strlen(s));
}
static void rejects(const char *s, size_t offset) {
  int32_t r = check((const uint8_t *)s, strlen(s));
  CHECK(r < 0 && vjson_error_offset(r) == offset, "expected an error at %zu, got %d: %s", offset, r, s);
}

static void cases(void) {
  static const char *good[] = {
    "null", "true", "false", "0", "-0", "1", "-1", "10", "0.0", "1.50", "0e0", "1E+9", "1e-9", "-0.1e10",
    "123456789012345678901234567890", "\"\"", "\"a\"", "[]", "{}", " [ ] ", "\t{\n}\r ", "[[]]", "[{}]",
    "[1,2,3]", "[ 1 , 2 ]", "{\"a\":1}", "{ \"a\" : 1 , \"b\" : [ ] }", "{\"\":{\"\":{}}}", "{\"a\":1,\"a\":2}",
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
  /* NUL is not white space and does not end the input. */
  CHECK(check((const uint8_t *)"1\0", 2) == -2, "trailing NUL");
  CHECK(check((const uint8_t *)"\"\0\"", 3) == -2, "NUL in a string");
}

/* Fast comparison for the exhaustive loops. */
static void quick(const uint8_t *s, size_t n) {
  vjson_entry a[16], b[16];
  int32_t r = vjson_parse(a, 16, s, n), w = ref_parse(b, 16, s, n);
  int same = r == w && (r <= 0 || !memcmp(a, b, (size_t)r * sizeof *a));
  CHECK(same, "got %d want %d", r, w);
  if (!same) show(s, n);
}

static void exhaustive(void) {
  /* every byte at every position of a document that visits most states */
  static const char *templates[] = {
    "[{\"a\\n\":-1.5e+3,\"b\":[]},true,false,null]", "\"\\uD834\\uDD1E\xC3\xA9\xE2\x82\xAC\xF0\x9F\x98\x80\"", " { } ", "0", "-0.0E-0 "};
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
  CHECK(vjson_unescape(bad, bad, VJSON_MAX_INPUT + 1) == VJSON_TOO_LARGE, "unescape limit");
  CHECK(vjson_parse(NULL, 0, NULL, 0) == -1, "empty input");
  CHECK(vjson_unescape(NULL, NULL, 0) == 0, "empty string");
  vjson_entry e;
  CHECK(vjson_parse(&e, SIZE_MAX, (const uint8_t *)"1", 1) == 1, "huge capacity");
}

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
  random_documents(quick_run ? 1000 : 20000);
  unescape_garbage(quick_run ? 5000 : 200000);
  if (failures) { fprintf(stderr, "%d failures\n", failures); return 1; }
  printf("all tests passed (%s)\n", vjson_impl());
  return 0;
}
