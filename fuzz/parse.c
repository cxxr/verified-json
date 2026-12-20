/* Checks what include/vjson.h promises about vjson_parse and
   vjson_parse_allow_duplicates, on one document and many tape sizes. */
#include "fuzz.h"

typedef int32_t (*parser)(vjson_entry *, size_t, const uint8_t *, size_t);

/* What the reference makes of the input: the tape, each parser's answer when
   there is room, and the smallest capacity that is room enough. */
static vjson_entry want[LONGEST];
typedef struct { const char *name; parser ref; int32_t full; size_t least; } answer;
static answer permissive = {"vjson_parse_allow_duplicates", ref_parse, 0, 0}, strict = {"vjson_parse", ref_parse_strict, 0, 0};

static void ask_reference(size_t n) {
  static vjson_entry tape[LONGEST];
  memset(want, 0xFF, n * sizeof *want);
  int32_t r = permissive.full = strict.full = ref_parse(want, n, source, n);
  if (r > 0) strict.full = ref_parse_strict(tape, n, source, n);
  size_t opened = 0;
  while (opened < n && want[opened].start != UINT32_MAX) opened++;
  permissive.least = strict.least = opened;
  /* The strict parser needs two spare entries for each key of the object with
     the most keys, of those it looks at before it finds a repeat. */
  for (int32_t j = 0, last = 0; j < r && !last; j++) {
    if (source[want[j].start] != '{') continue;
    size_t need = opened;
    for (uint32_t i = (uint32_t)j + 1; i < want[j].stop; need += 2) {
      if (strict.full < 0 && want[i].start == vjson_error_offset(strict.full)) last = 1;
      i = strchr("[{", source[want[i + 1].start]) ? want[i + 1].stop : i + 2;
    }
    if (need > strict.least) strict.least = need;
  }
  const answer *both[] = {&permissive, &strict};
  for (int i = 0; i < 2; i++) {
    size_t least = both[i]->least;
    CHECK(least <= n && both[i]->ref(tape, least, source, n) == both[i]->full, "the reference needs more than %zu entries", least);
    CHECK(!least || !both[i]->ref(tape, least - 1, source, n), "the reference needs fewer than %zu entries", least);
  }
}

/* One call with a tape of capacity entries. A tape longer than the input makes
   no difference, so no more than that is really there. */
static int32_t check(const answer *a, parser f, size_t capacity, size_t n) {
  size_t cap = capacity < n ? capacity : n, bytes = cap * sizeof *want;
  place at = (place)(rnd() % 3);
  uint8_t fill = (uint8_t)rnd();
  vjson_entry *tape = (vjson_entry *)room(at, bytes, fill);
  int32_t r = f(tape, capacity, source_at((place)(rnd() % 2), n), n), w = cap < a->least ? 0 : a->full;
  CHECK(r == w, "%s returned %d with room for %zu entries, not %d", a->name, r, capacity, w);
  CHECK(r <= 0 || !memcmp(tape, want, (size_t)r * sizeof *want), "%s left another tape with room for %zu entries", a->name, capacity);
  CHECK(r != 0 || cap < n, "%s says that %zu entries are too few for %zu bytes", a->name, capacity, n);
  CHECK(r >= 0 || vjson_error_offset(r) <= n, "%s found an error after the end", a->name);
  CHECK(margins_hold(at, (uint8_t *)tape, bytes, fill), "%s wrote outside the tape", a->name);
  if (a == &permissive && r > 0) CHECK(holds((uint8_t *)(tape + r), bytes - (size_t)r * sizeof *want, fill), "%s wrote after the last entry", a->name);
  return r;
}

static void check_both(size_t capacity, size_t n) {
  int32_t p = check(&permissive, vjson_parse_allow_duplicates, capacity, n), s = check(&strict, vjson_parse, capacity, n);
  if (p <= 0) CHECK(s == p, "the parsers disagree on an error: %d and %d", p, s);
  else CHECK(s == p || s == 0 || (s < 0 && source[vjson_error_offset(s)] == '"'), "the parsers disagree on a document: %d and %d", p, s);
}

#ifdef FUZZ_COVER
/* The header's promise about time, without a clock. The blocks are the same on
   every target, so the steps proven to be enough for x86-64 are enough to enter
   them on any. */
static void cover(size_t capacity, size_t n) {
  uint64_t before = cover_steps, log = 0;
  while (n >> (log + 1)) log++;
  check(&permissive, cover_parse_allow_duplicates, capacity, n);
  CHECK(cover_steps - before <= 70 * n + 99, "too many steps for %zu bytes", n);
  before = cover_steps;
  check(&strict, cover_parse, capacity, n);
  CHECK(cover_steps - before <= (62 * (log + 2) + 89) * n + 101, "too many steps for %zu bytes and %zu entries", n, capacity);
}
#endif

int LLVMFuzzerTestOneInput(const uint8_t *in, size_t n) {
  if (n > LONGEST) return 0;
  load(in, n);
  ask_reference(n);
  check_both(n, n);
  /* wrong if a size_t is cut to 32 bits */
  size_t most = SIZE_MAX / sizeof(vjson_entry);
  check_both(sizeof most == 4 || rnd() % 2 ? most : most - (size_t)(UINT32_MAX - rnd() % (n + 1)), n);
  check_both(permissive.least, n);
  check_both(strict.least, n);
  if (permissive.least) check_both(permissive.least - 1, n);
  if (strict.least) check_both(strict.least - 1, n);
  check_both(rnd() % (n + 1), n);
  if (n < 24) for (size_t cap = 0; cap < n; cap++) check_both(cap, n);
#ifdef FUZZ_COVER
  cover(n, n);
  cover(rnd() % (strict.least + 1), n);
#endif
  size_t long_n = VJSON_MAX_INPUT + 1 + (size_t)(rnd() % 2 ? rnd() % 4 : rnd() % (SIZE_MAX - VJSON_MAX_INPUT));
  vjson_entry *nowhere = (vjson_entry *)forbidden;
  CHECK(vjson_parse(nowhere, n, forbidden, long_n) == VJSON_TOO_LARGE, "vjson_parse took %zu bytes", long_n);
  CHECK(vjson_parse_allow_duplicates(nowhere, n, forbidden, long_n) == VJSON_TOO_LARGE, "vjson_parse_allow_duplicates took %zu bytes", long_n);
  return 0;
}

size_t LLVMFuzzerCustomMutator(uint8_t *data, size_t size, size_t max, unsigned seed) { return mutate_document(data, size, max, seed); }
