/* A second thread rewrites the input while it is parsed. The answers mean
   nothing then, but no access may leave the buffers, every call must return,
   and the offsets on the tape must be inside the input. Guard pages turn a
   stray access into a crash. */
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "vjson.h"

static uint8_t *src;
static size_t length;
static const char *original;
static atomic_int stop;

static uint64_t next(uint64_t *x) { *x ^= *x << 13; *x ^= *x >> 7; *x ^= *x << 17; return *x; }

/* Every write restores the byte soon after, so that most of the input is valid
   at any moment and the parser gets far enough to be surprised. */
static void *disturb(void *seed) {
  uint64_t x = (uint64_t)(uintptr_t)seed;
  static const uint8_t bytes[] = "\\\\\\{[\"}]u\xF0\xE2\xC3";
  while (!atomic_load_explicit(&stop, memory_order_relaxed)) {
    size_t i = next(&x) % length;
    ((volatile uint8_t *)src)[i] = bytes[next(&x) % (sizeof bytes - 1)];
    ((volatile uint8_t *)src)[i] = (uint8_t)original[i];
  }
  return NULL;
}

static uint8_t *guarded_end(size_t n) {
  size_t page = (size_t)sysconf(_SC_PAGESIZE), len = (n + page - 1) / page * page + page;
  uint8_t *base = mmap(NULL, len + 2 * page, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (base == MAP_FAILED || mprotect(base, page, PROT_NONE) || mprotect(base + page + len, page, PROT_NONE)) { perror("mmap"); exit(2); }
  return base + page + len - n;
}

int main(void) {
  static const char *docs[] = {
    /* If the a turns into a backslash, the last key ends in half of a surrogate
       pair, and the other half would begin past the end of the input. */
    "{\"b\":0,\"aud8\":0}", "[{\"aud8b\":0,\"aud8c\":0,\"aud8a\":0,\"aud8\":0}]",
    "{\"a\":1,\"b\":2,\"c\":3,\"d\":4,\"e\":5,\"f\":6,\"g\":7,\"h\":8}",
    "[{\"key one\":[1,2],\"key two\":{\"x\":0}},{\"\\u00e9\":0,\"\xC3\xAA\":0,\"\\n\":0,\"z\":0}]",
    "{\"\":{\"\":{\"\":{\"\":{\"\":{}}}}},\"aaaaaaaa\":0,\"aaaaaaab\":0,\"aaaaaaac\":0}"};
  const int rounds = getenv("VJSON_TEST_QUICK") ? 20000 : 400000;
  long positive = 0, total = 0;
  for (size_t d = 0; d < sizeof docs / sizeof *docs; d++) {
    original = docs[d];
    length = strlen(original);
    src = guarded_end(length);
    memcpy(src, original, length);
    vjson_entry *tape = (vjson_entry *)(void *)guarded_end(length * sizeof *tape);
    uint8_t *text = guarded_end(length);
    atomic_store(&stop, 0);
    pthread_t writer;
    if (pthread_create(&writer, NULL, disturb, (void *)(uintptr_t)(d + 1))) return 2;
    for (int i = 0; i < rounds; i++) {
      /* Exercise both parsers at every capacity, always ending at the guard. */
      size_t capacity = (size_t)(i / 2) % (length + 1);
      vjson_entry *window = tape + (length - capacity);
      int32_t r = (i & 1 ? vjson_parse : vjson_parse_allow_duplicates)(window, capacity, src, length);
      if (r < 0 && vjson_error_offset(r) > length) { fprintf(stderr, "error at %zu of %zu bytes\n", vjson_error_offset(r), length); return 1; }
      if (r > (int32_t)capacity) { fprintf(stderr, "%d entries with room for %zu\n", r, capacity); return 1; }
      for (int32_t k = 0; k < r; k++)
        if (window[k].start >= length || window[k].stop < 1 || window[k].stop > length) { fprintf(stderr, "entry %d points outside\n", k); return 1; }
      int32_t u = vjson_unescape(text, src, length);
      if (u < 0 || (size_t)u > length) { fprintf(stderr, "decoded %d of %zu bytes\n", u, length); return 1; }
      positive += r > 0;
      total++;
    }
    atomic_store(&stop, 1);
    pthread_join(writer, NULL);
  }
  printf("input changed during %ld calls, %ld of which still returned a tape: all tests passed\n", total, positive);
  return 0;
}
