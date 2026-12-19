/* A second implementation for differential tests: plain recursive descent with
   none of the automaton, tables or parent links of the proven parser. */
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include "vjson.h"

typedef struct {
  const uint8_t *s;
  size_t n, p, k, cap;
  vjson_entry *t;
  int full;
} ref;

/* Every function returns 1 on success. On failure p is the first byte that no
   valid document could have there, or full is set. */
static int ref_byte(ref *r, uint8_t lo, uint8_t hi) {
  if (r->p < r->n && r->s[r->p] >= lo && r->s[r->p] <= hi) { r->p++; return 1; }
  return 0;
}
static int ref_ch(ref *r, char c) { return ref_byte(r, (uint8_t)c, (uint8_t)c); }
static int ref_peek(ref *r, const char *set) {
  return r->p < r->n && r->s[r->p] && strchr(set, r->s[r->p]) != NULL;
}
static void ref_ws(ref *r) { while (ref_peek(r, " \t\n\r")) r->p++; }
static int ref_open(ref *r, size_t *at) {
  if (r->k == r->cap) { r->full = 1; return 0; }
  *at = r->k++;
  r->t[*at].start = (uint32_t)r->p;
  return 1;
}
static int ref_hex(ref *r) {
  return ref_byte(r, '0', '9') || ref_byte(r, 'A', 'F') || ref_byte(r, 'a', 'f');
}
static int ref_escape(ref *r) {
  if (ref_peek(r, "\"\\/bfnrt")) { r->p++; return 1; }
  if (!ref_ch(r, 'u')) return 0;
  if (!ref_ch(r, 'D') && !ref_ch(r, 'd')) return ref_hex(r) && ref_hex(r) && ref_hex(r) && ref_hex(r);
  if (ref_byte(r, '0', '7')) return ref_hex(r) && ref_hex(r);
  if (!ref_peek(r, "89ABab")) return 0;
  r->p++;
  return ref_hex(r) && ref_hex(r) && ref_ch(r, '\\') && ref_ch(r, 'u') && (ref_ch(r, 'D') || ref_ch(r, 'd')) &&
         (ref_byte(r, 'C', 'F') || ref_byte(r, 'c', 'f')) && ref_hex(r) && ref_hex(r);
}
static int ref_string(ref *r) {
  size_t at;
  if (!ref_peek(r, "\"") || !ref_open(r, &at)) return 0;
  r->p++;
  while (!ref_ch(r, '"')) {
    if (ref_ch(r, '\\')) { if (!ref_escape(r)) return 0; continue; }
    if (ref_byte(r, 0x20, 0x7F)) continue;
    /* Unicode table 3-7: well-formed UTF-8 byte sequences */
    if (ref_byte(r, 0xC2, 0xDF)) { if (!ref_byte(r, 0x80, 0xBF)) return 0; continue; }
    if (r->p == r->n || r->s[r->p] < 0xE0 || r->s[r->p] > 0xF4) return 0;
    uint8_t b = r->s[r->p++];
    if (!ref_byte(r, b == 0xE0 ? 0xA0 : b == 0xF0 ? 0x90 : 0x80, b == 0xED ? 0x9F : b == 0xF4 ? 0x8F : 0xBF)) return 0;
    if (!ref_byte(r, 0x80, 0xBF)) return 0;
    if (b >= 0xF0 && !ref_byte(r, 0x80, 0xBF)) return 0;
  }
  r->t[at].stop = (uint32_t)r->p;
  return 1;
}
static int ref_digits(ref *r) {
  if (!ref_byte(r, '0', '9')) return 0;
  while (ref_byte(r, '0', '9')) {}
  return 1;
}
static int ref_value(ref *r);
static int ref_list(ref *r, char close, int object) {
  size_t at;
  if (!ref_open(r, &at)) return 0;
  r->p++;
  ref_ws(r);
  if (!ref_ch(r, close)) {
    for (;;) {
      ref_ws(r);
      if (object) {
        if (!ref_string(r)) return 0;
        ref_ws(r);
        if (!ref_ch(r, ':')) return 0;
        ref_ws(r);
      }
      if (!ref_value(r)) return 0;
      ref_ws(r);
      if (ref_ch(r, close)) break;
      if (!ref_ch(r, ',')) return 0;
    }
  }
  r->t[at].stop = (uint32_t)r->k;
  return 1;
}
static int ref_value(ref *r) {
  size_t at;
  if (ref_peek(r, "{")) return ref_list(r, '}', 1);
  if (ref_peek(r, "[")) return ref_list(r, ']', 0);
  if (ref_peek(r, "\"")) return ref_string(r);
  if (!ref_peek(r, "tfn-0123456789") || !ref_open(r, &at)) return 0;
  const char *word = r->s[r->p] == 't' ? "true" : r->s[r->p] == 'f' ? "false" : r->s[r->p] == 'n' ? "null" : NULL;
  if (word) {
    while (*word) if (!ref_ch(r, *word++)) return 0;
  } else {
    ref_ch(r, '-');
    if (!ref_ch(r, '0') && !ref_digits(r)) return 0;
    if (ref_ch(r, '.') && !ref_digits(r)) return 0;
    if (ref_ch(r, 'e') || ref_ch(r, 'E')) {
      if (!ref_ch(r, '+')) ref_ch(r, '-');
      if (!ref_digits(r)) return 0;
    }
  }
  r->t[at].stop = (uint32_t)r->p;
  return 1;
}
static int32_t ref_parse(vjson_entry *t, size_t cap, const uint8_t *s, size_t n) {
  ref r = {s, n, 0, 0, cap, t, 0};
  ref_ws(&r);
  int ok = ref_value(&r);
  if (ok) { ref_ws(&r); ok = r.p == n; }
  return r.full ? 0 : ok ? (int32_t)r.k : -(int32_t)r.p - 1;
}

/* Decode the inside of a valid string. */
static uint32_t ref_unit(const uint8_t *s) {
  uint32_t v = 0;
  for (int i = 0; i < 4; i++) v = v * 16 + (uint32_t)(s[i] <= '9' ? s[i] - '0' : (s[i] | 32) - 'a' + 10);
  return v;
}
__attribute__((unused)) static size_t ref_unescape(uint8_t *d, const uint8_t *s, size_t n) {
  uint8_t *o = d;
  for (size_t i = 0; i < n;) {
    if (s[i] != '\\') { *o++ = s[i++]; continue; }
    static const char from[] = "\"\\/bfnrt", to[] = "\"\\/\b\f\n\r\t";
    if (s[i + 1] != 'u') { *o++ = (uint8_t)to[strchr(from, s[i + 1]) - from]; i += 2; continue; }
    uint32_t c = ref_unit(s + i + 2);
    i += 6;
    if (c >> 10 == 0x36) { c = 0x10000 + ((c & 0x3FF) << 10 | (ref_unit(s + i + 2) & 0x3FF)); i += 6; }
    if (c < 0x80) *o++ = (uint8_t)c;
    else {
      int more = c < 0x800 ? 1 : c < 0x10000 ? 2 : 3;
      *o++ = (uint8_t)((0xFF80 >> more) | c >> (6 * more));
      while (more--) *o++ = (uint8_t)(0x80 | (c >> (6 * more) & 0x3F));
    }
  }
  return (size_t)(o - d);
}

/* The strict parser: compare every pair of keys of every object, in order. */
__attribute__((unused)) static int32_t ref_parse_strict(vjson_entry *t, size_t cap, const uint8_t *s, size_t n) {
  int32_t r = ref_parse(t, cap, s, n);
  for (int32_t j = 0; j < r; j++) {
    if (s[t[j].start] != '{') continue;
    size_t keys = 0, total = 0, repeat = 0;
    for (uint32_t i = j + 1, next; i < t[j].stop; i = next) {
      next = strchr("[{", s[t[i + 1].start]) ? t[i + 1].stop : i + 2;
      total += t[i].stop - t[i].start;
      keys++;
    }
    if ((size_t)r + 2 * keys > cap) return 0;
    uint8_t *text = malloc(total + 1), *p = text;
    size_t *length = malloc((keys + 1) * sizeof *length), k = 0;
    for (uint32_t i = j + 1, next; i < t[j].stop && !repeat; i = next, k++) {
      next = strchr("[{", s[t[i + 1].start]) ? t[i + 1].stop : i + 2;
      length[k] = ref_unescape(p, s + t[i].start + 1, t[i].stop - t[i].start - 2);
      const uint8_t *q = text;
      for (size_t e = 0; e < k && !repeat; q += length[e++])
        if (length[e] == length[k] && !memcmp(q, p, length[k])) repeat = t[i].start; /* never 0 */
      p += length[k];
    }
    free(length);
    free(text);
    if (repeat) return -(int32_t)repeat - 1;
  }
  return r;
}
