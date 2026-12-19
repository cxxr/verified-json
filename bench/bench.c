/* Parser and string decoder throughput. Reports input GB/s, best of five. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "vjson.h"
#include "ref.h"

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
}
static vjson_entry *tape;
static size_t capacity;
static volatile int32_t sink;
static void run_parse(const uint8_t *s, size_t n) { sink = vjson_parse(tape, capacity, s, n); }
static void run_permissive(const uint8_t *s, size_t n) { sink = vjson_parse_allow_duplicates(tape, capacity, s, n); }
static void run_ref(const uint8_t *s, size_t n) { sink = ref_parse(tape, capacity, s, n); }
static void run_unescape(const uint8_t *s, size_t n) { sink = vjson_unescape((uint8_t *)tape, s, n); }

static double gbps(void (*f)(const uint8_t *, size_t), const uint8_t *s, size_t n) {
  double best = 0;
  size_t reps = 1 + (size_t)(20e6 / (double)(n + 64));
  for (int trial = 0; trial < 5; trial++) {
    double t = now();
    for (size_t i = 0; i < reps; i++) f(s, n);
    double g = (double)n * (double)reps / (now() - t) * 1e-9;
    if (g > best) best = g;
  }
  return best;
}

static char *repeat(const char *open, const char *item, const char *close, size_t min) {
  size_t io = strlen(open), ii = strlen(item), ic = strlen(close), count = 1 + min / ii;
  char *s = malloc(io + ii * count + ic + 1), *p = s;
  memcpy(p, open, io); p += io;
  for (size_t i = 0; i < count; i++) { memcpy(p, item, ii); p += ii; }
  if (ic) p--; /* drop the last comma */
  strcpy(p, close);
  return s;
}

int main(void) {
  static const struct { const char *name, *open, *item, *close; } docs[] = {
    {"records", "[", "{\"id\":\"txn_8f2kq\",\"amount\":-12.50,\"pending\":false,\"category\":[\"food\",\"coffee\"],\"note\":null},", "]"},
    {"prose", "[", "\"The quick brown fox jumps over the lazy dog, again and again and again.\",", "]"},
    {"numbers", "[", "3.14159265,-271828,1e-9,42,", "]"},
    {"multilingual", "[", "\"\xE6\x97\xA5\xE6\x9C\xAC\xE8\xAA\x9E \xD0\x9F\xD1\x80\xD0\xB8\xD0\xB2\xD0\xB5\xD1\x82 \xF0\x9F\x98\x80\",", "]"}};
  static const size_t sizes[] = {100, 4096, 1 << 20};
  capacity = 1 << 21;
  tape = malloc(capacity * sizeof *tape);
  printf("%s, input GB/s\n%-14s %9s %9s %16s %9s\n", vjson_impl(), "document", "bytes", "vjson", "allow_duplicates", "ref");
  for (size_t d = 0; d < sizeof docs / sizeof *docs; d++)
    for (size_t i = 0; i < sizeof sizes / sizeof *sizes; i++) {
      char *s = repeat(docs[d].open, docs[d].item, docs[d].close, sizes[i]);
      size_t n = strlen(s);
      if (vjson_parse(tape, capacity, (uint8_t *)s, n) <= 0) return 1;
      printf("%-14s %9zu %9.2f %16.2f %9.2f\n", docs[d].name, n, gbps(run_parse, (uint8_t *)s, n), gbps(run_permissive, (uint8_t *)s, n), gbps(run_ref, (uint8_t *)s, n));
      free(s);
    }
  char *s = repeat("", "line one\\nline \\u00e9 \\uD83D\\uDE00 and some more plain text ", "", 1 << 16);
  printf("unescape       %9zu %9.2f\n", strlen(s), gbps(run_unescape, (uint8_t *)s, strlen(s)));
  free(s);
  return 0;
}
