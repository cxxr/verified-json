/* Checks what include/vjson.h promises about vjson_unescape, both for the inside
   of a string and for text that the parser would not accept. */
#include "fuzz.h"

static uint8_t want[LONGEST], first[LONGEST], quoted[LONGEST];

/* One call with room for exactly n bytes. Returns how many it wrote to dst. */
static size_t check(int32_t (*f)(uint8_t *, const uint8_t *, size_t), size_t n, uint8_t **dst) {
  place at = (place)(rnd() % 2);
  uint8_t fill = (uint8_t)rnd();
  *dst = room(at, n, fill);
  int32_t r = f(*dst, source_at((place)(rnd() % 2), n), n);
  CHECK(r >= 0 && (size_t)r <= n, "vjson_unescape returned %d for %zu bytes", r, n);
  CHECK(margins_hold(at, *dst, n, fill), "vjson_unescape wrote outside its buffer");
  CHECK(holds(*dst + r, n - (size_t)r, fill), "vjson_unescape wrote more than the %d bytes it returned", r);
  return (size_t)r;
}

int LLVMFuzzerTestOneInput(const uint8_t *in, size_t n) {
  if (n > LONGEST - 2) return 0;
  uint8_t *dst;
  /* The parser says whether this is the inside of a string. */
  vjson_entry entry;
  memcpy(quoted + 1, in, n);
  quoted[0] = quoted[n + 1] = '"';
  int valid = ref_parse(&entry, 1, quoted, n + 2) == 1;
  load(in, n);
  size_t r = check(vjson_unescape, n, &dst);
  memcpy(first, dst, r);
  if (valid) CHECK(r == ref_unescape(want, in, n) && !memcmp(dst, want, r), "vjson_unescape gave another text");
  /* The answer depends on nothing but the input, even if it has no meaning. */
  for (int i = 0; i < 3; i++) CHECK(check(vjson_unescape, n, &dst) == r && !memcmp(dst, first, r), "vjson_unescape gave two answers");
#ifdef FUZZ_COVER
  uint64_t before = cover_steps;
  CHECK(check(cover_unescape, n, &dst) == r && !memcmp(dst, first, r), "the instrumented copy gave another answer");
  CHECK(cover_steps - before <= 99 * n + 20, "too many steps for %zu bytes", n);
#endif
  size_t long_n = VJSON_MAX_INPUT + 1 + (size_t)(rnd() % 2 ? rnd() % 4 : rnd() % (SIZE_MAX - VJSON_MAX_INPUT));
  CHECK(vjson_unescape(forbidden, forbidden, long_n) == VJSON_TOO_LARGE, "vjson_unescape took %zu bytes", long_n);
  return 0;
}

size_t LLVMFuzzerCustomMutator(uint8_t *data, size_t size, size_t max, unsigned seed) { return mutate_string(data, size, max, seed); }
