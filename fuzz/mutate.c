/* Mutations that keep a document valid. Random bytes rarely repeat a key in
   another spelling, or make an object large enough to be worth sorting. */
#include "fuzz.h"

size_t LLVMFuzzerMutate(uint8_t *data, size_t size, size_t max);

/* The new text, and the part of the document that it replaces. */
static uint8_t text[LONGEST];
static size_t length;
static const uint8_t *doc;
static vjson_entry tape[LONGEST];
static uint32_t entries;

static void put(const void *s, size_t n) { if (n <= sizeof text - length) { memcpy(text + length, s, n); length += n; } }
static void say(const char *s) { put(s, strlen(s)); }

/* One character in any of its spellings. */
static void spell(uint32_t c) {
  static const char from[] = "\"\\/\b\f\n\r\t", to[] = "\"\\/bfnrt";
  char s[16];
  uint8_t raw[4];
  const char *e = c && c < 0x80 ? strchr(from, (int)c) : NULL;
  int n = c < 0x10000 ? snprintf(s, sizeof s, rnd() % 2 ? "\\u%04x" : "\\u%04X", c)
                      : snprintf(s, sizeof s, rnd() % 2 ? "\\u%04x\\u%04X" : "\\u%04X\\u%04x", 0xD7C0 + (c >> 10), 0xDC00 + (c & 0x3FF));
  if (e && rnd() % 2) n = snprintf(s, sizeof s, "\\%c", to[e - from]);
  if (rnd() % 3 && c >= 0x20 && c != '"' && c != '\\') put(raw, ref_unescape(raw, (uint8_t *)s, (size_t)n));
  else put(s, (size_t)n);
}
/* The edges of every length and range of UTF-8 and UTF-16, and neighbours in a sort. */
static uint32_t character(void) {
  static const uint32_t edge[] = {0, 1, 8, 9, 0xA, 0xC, 0xD, 0x1F, 0x20, '"', '/', '0', 'A', '\\', 'a', 'b', 'u', 0x7F, 0x80, 0xE9, 0x7FF, 0x800, 0xFFF,
                                  0x1000, 0x20AC, 0xD7FF, 0xE000, 0xFEFF, 0xFFFF, 0x10000, 0x1F600, 0x3FFFF, 0x40000, 0xFFFFF, 0x100000, 0x10FC00, 0x10FFFF};
  if (rnd() % 4) return edge[rnd() % (sizeof edge / sizeof *edge)];
  uint32_t c = (uint32_t)(rnd() % (rnd() % 2 ? 0x110000 : 0x800));
  return c >> 11 == 0x1B ? c - 0x800 : c;
}
static void string(void) {
  say("\"");
  /* some long enough to be skipped 16 bytes at a time, with a surprise in between */
  if (rnd() % 4) for (uint64_t n = rnd() % 6; n; n--) spell(character());
  else for (uint64_t n = rnd() % 60; n; n--) if (rnd() % 24) put("plain text" + rnd() % 10, 1); else spell(character());
  say("\"");
}
/* Two surrogates, which only make a character if they are a high and a low one. */
static void surrogates(void) {
  char s[16];
  snprintf(s, sizeof s, "\"\\u%04x\\u%04X\"", 0xD800 + (unsigned)(rnd() % 0x800), 0xD800 + (unsigned)(rnd() % 0x800));
  say(s);
}
/* The text of a string, quotes included, in another spelling, or a neighbour
   that differs in one character. */
static void respell(const uint8_t *s, size_t size, int differ) {
  static uint8_t plain[LONGEST];
  size_t n = ref_unescape(plain, s + 1, size - 2), at = differ && n ? rnd() % n : n;
  say("\"");
  for (size_t j = 0; j < n;) {
    int here = j <= at, more = plain[j] < 0xC0 ? 0 : plain[j] < 0xE0 ? 1 : plain[j] < 0xF0 ? 2 : 3;
    uint32_t c = plain[j++] & (more ? 0x3Fu >> more : 0x7Fu);
    while (more--) c = c << 6 | (plain[j++] & 0x3F);
    if (here && at < j) c = rnd() % 2 ? c ^ 1 : character();
    spell(c);
  }
  if (differ && at == n) spell(character());
  say("\"");
}

static uint32_t skip_space(uint32_t p) { while (strchr(" \t\n\r", doc[p])) p++; return p; }
static int is_key(uint32_t i) { return i + 1 < entries && doc[tape[i].start] == '"' && doc[skip_space(tape[i].stop)] == ':'; }
static uint32_t value_after(uint32_t i) { return strchr("[{", doc[tape[i].start]) ? tape[i].stop : i + 1; }
/* Just past value i in the document. */
static uint32_t end_of(uint32_t i) {
  if (!strchr("[{", doc[tape[i].start])) return tape[i].stop;
  uint32_t p = tape[i].start + 1, child = i + 1;
  for (; child < tape[i].stop; child = value_after(child)) p = end_of(child);
  while (doc[p] != ']' && doc[p] != '}') p++;
  return p + 1;
}
static uint32_t any_value(void) { uint32_t i = (uint32_t)(rnd() % entries); return is_key(i) ? i + 1 : i; }
/* The first entry at or after a random one of which the test holds, or entries. */
static uint32_t find(int (*test)(uint32_t)) {
  uint32_t from = (uint32_t)(rnd() % entries);
  for (uint32_t i = 0; i < entries; i++) if (test((from + i) % entries)) return (from + i) % entries;
  return entries;
}
static int is_string(uint32_t i) { return doc[tape[i].start] == '"'; }
static int is_object(uint32_t i) { return doc[tape[i].start] == '{'; }

static void value(void) {
  static const char *simple[] = {"0", "-0", "7", "-12.50", "1E+9", "0.0e-0", "true", "false", "null", "[]", "{}", "[ ]", "{\n}", "\"\"", "[0,1]", "{\"a\":{}}"};
  uint32_t i = entries ? any_value() : 0;
  uint64_t how = rnd() % 16;
  if (how < 4 && entries) put(doc + tape[i].start, end_of(i) - tape[i].start);
  else if (how < 7) string();
  else if (how == 7) surrogates();
  else say(simple[rnd() % (sizeof simple / sizeof *simple)]);
}
/* Members for an object, about as many as a power of two, because the sort
   works in those. Some orders repeat a key and some don't. */
static void members(int more) {
  uint64_t count = (1u << rnd() % 9) + rnd() % 3, order = rnd() % 5, range = 1 + rnd() % (4 * count), first = rnd() % 1000;
  const char *prefix = rnd() % 4 ? "" : "a common beginning";
  size_t key = 0, end = 0;
  for (uint64_t k = 0; k < count && length < sizeof text / 2; k++) { /* so that every key fits */
    if (k) say(",");
    size_t start = length;
    if (order == 4 && k && rnd() % 4 == 0) respell(text + key, end - key, rnd() % 2);
    else if (order == 4) string();
    else {
      uint64_t name = first + (order == 0 ? k : order == 1 ? count - k : order == 2 ? k * 7919 % count : rnd() % range);
      char s[64];
      snprintf(s, sizeof s, "\"%s%llu\"", prefix, (unsigned long long)name);
      say(s);
    }
    key = start;
    end = length;
    say(":");
    if (rnd() % 16) say("0"); else value();
  }
  if (more) say(",");
}

static void edit(uint32_t size, uint32_t *from, uint32_t *to) {
  static const char *open[] = {"[", "{\"\":", "[0,", "{\"a\":0,\"b\":"}, *space[] = {" ", "\n", "\t", "\r\n  "};
  uint32_t i = any_value(), j;
  *from = tape[i].start;
  switch (rnd() % 9) {
    case 0: /* another value */
      *to = end_of(i);
      value();
      break;
    case 1: { /* the same value, deeper, or only the way there */
      uint64_t depth = 1 + rnd() % (1u << rnd() % 9), shape = rnd() % 4;
      if (rnd() % 2) *from = tape[i = 0].start;
      for (uint64_t d = 0; d < depth; d++) say(open[shape]);
      if (rnd() % 4 == 0) { *to = size; break; }
      put(doc + *from, (*to = end_of(i)) - *from);
      for (uint64_t d = 0; d < depth; d++) say(shape % 2 ? "}" : "]");
      break;
    }
    case 2: /* space before a token */
      *to = *from;
      say(space[rnd() % 4]);
      break;
    case 3: /* another spelling */
      if ((i = find(is_string)) == entries) break;
      *from = tape[i].start; *to = tape[i].stop;
      respell(doc + tape[i].start, *to - *from, rnd() % 4 == 0);
      break;
    case 4: case 5: /* members at the front of an object */
      if ((i = find(is_object)) == entries) break;
      *from = *to = tape[i].start + 1;
      members(tape[i].stop > i + 1);
      break;
    default: /* a key that is there already, or almost, in place of another or after a member */
      if ((i = find(is_key)) == entries || (j = find(is_key)) == entries) break;
      if (rnd() % 2) { *from = tape[j].start; *to = tape[j].stop; }
      else { *from = *to = end_of(j + 1); say(","); }
      respell(doc + tape[i].start, tape[i].stop - tape[i].start, rnd() % 4 == 0);
      if (*from == *to) { say(":"); value(); }
  }
}

size_t mutate_document(uint8_t *data, size_t size, size_t max, unsigned seed) {
  rng = (seed + 1ull) * 0x9E3779B97F4A7C15u;
  int32_t r = size && size < LONGEST ? ref_parse(tape, size, data, size) : 0;
  if (r <= 0 || rnd() % 4 == 0) return LLVMFuzzerMutate(data, size, max);
  doc = data;
  entries = (uint32_t)r;
  length = 0;
  if (rnd() % 16 == 0) return tape[rnd() % entries].start + 1; /* cut off, perhaps with everything still open */
  uint32_t from = 0, to = 0;
  edit((uint32_t)size, &from, &to);
  size_t rest = size - to;
  if (!length || from + length + rest > max) return LLVMFuzzerMutate(data, size, max);
  memmove(data + from + length, data + to, rest);
  memcpy(data + from, text, length);
  size = from + length + rest;
  return rnd() % 8 ? size : LLVMFuzzerMutate(data, size, max);
}

/* Spells the text in another way, or puts more in front of it. */
size_t mutate_string(uint8_t *data, size_t size, size_t max, unsigned seed) {
  static uint8_t quoted[LONGEST];
  rng = (seed + 1ull) * 0x9E3779B97F4A7C15u;
  doc = quoted;
  length = 0;
  if (size + 2 <= sizeof quoted) {
    quoted[0] = quoted[size + 1] = '"';
    memcpy(quoted + 1, data, size);
  }
  if (rnd() % 2 || size + 2 > sizeof quoted || ref_parse(tape, 1, quoted, size + 2) != 1) return LLVMFuzzerMutate(data, size, max);
  if (rnd() % 2) respell(quoted, size + 2, rnd() % 2);
  else { string(); length--; put(quoted + 1, size + 1); }
  if (length - 2 > max) return LLVMFuzzerMutate(data, size, max);
  memcpy(data, text + 1, length - 2);
  return length - 2;
}
