/* What the fuzz targets share: random choices, mutations, and buffers between
   inaccessible pages. A corpus file is nothing but the text to parse, so
   everything else a target needs, such as a capacity, comes from a hash of it. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "vjson.h"
#include "../tests/ref.h"

enum { LONGEST = 1 << 16 }; /* longest input in bytes */
#define SHARED __attribute__((unused)) static

static uint64_t rng;
SHARED uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }

/* Replaces data, which holds size bytes and has room for max, and returns the
   new size. The first is for documents, the second for the inside of a string. */
size_t mutate_document(uint8_t *data, size_t size, size_t max, unsigned seed);
size_t mutate_string(uint8_t *data, size_t size, size_t max, unsigned seed);

/* The entry points again, around a copy of the assembly that counts every block
   and table entry. Only a libFuzzer build has them. */
#ifdef FUZZ_COVER
int32_t cover_parse(vjson_entry *tape, size_t capacity, const uint8_t *src, size_t n);
int32_t cover_parse_allow_duplicates(vjson_entry *tape, size_t capacity, const uint8_t *src, size_t n);
int32_t cover_unescape(uint8_t *dst, const uint8_t *src, size_t n);
extern uint64_t cover_steps; /* blocks run so far */
#endif

#define CHECK(c, ...) do { if (!(c)) { fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); abort(); } } while (0)

/* The source is mapped twice, so that the code under test never has permission
   to write it, not even the byte that is already there. */
enum { GUARD = 1 << 20, SOURCE = 2 * LONGEST, OUTPUT = 2 * LONGEST * (int)sizeof(vjson_entry), MARGIN = 64 };
static uint8_t *source, *source_writable, *output, *forbidden;

SHARED uint8_t *map(void *at, size_t n, int access, int flags, int fd) {
  uint8_t *p = mmap(at, n, access, flags, fd, 0);
  CHECK(p != MAP_FAILED, "mmap failed");
  return p;
}
SHARED void load(const uint8_t *in, size_t n) {
  if (!source) {
    FILE *f = tmpfile();
    CHECK(f && !ftruncate(fileno(f), SOURCE), "no temporary file");
    forbidden = map(NULL, 3 * (size_t)GUARD + SOURCE + OUTPUT, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1);
    source = map(forbidden + GUARD, SOURCE, PROT_READ, MAP_SHARED | MAP_FIXED, fileno(f));
    source_writable = map(NULL, SOURCE, PROT_READ | PROT_WRITE, MAP_SHARED, fileno(f));
    output = map(source + SOURCE + GUARD, OUTPUT, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1);
  }
  memcpy(source_writable, in, n);
  memcpy(source_writable + SOURCE - n, in, n);
  rng = 0xCBF29CE484222325u;
  for (size_t i = 0; i < n; i++) rng = (rng ^ in[i]) * 0x100000001B3u;
  if (!rng) rng = 1;
}

/* Buffers end at a guard page or start at one. The tape can also start four
   bytes after one, because that is all the alignment its type asks for. */
typedef enum { END, START, OFF_BY_FOUR } place;
SHARED const uint8_t *source_at(place at, size_t n) { return at == END ? source + SOURCE - n : source; }

/* Room for n bytes. It and the bytes next to it hold the fill byte. */
SHARED uint8_t *room(place at, size_t n, uint8_t fill) {
  uint8_t *p = at == END ? output + OUTPUT - n : output + (at == OFF_BY_FOUR ? 4 : 0);
  if (at == END) memset(p - MARGIN, fill, n + MARGIN);
  else memset(output, fill, (size_t)(p - output) + n + MARGIN);
  return p;
}
SHARED int holds(const uint8_t *p, size_t n, uint8_t fill) { return !n || (*p == fill && !memcmp(p, p + 1, n - 1)); }
SHARED int margins_hold(place at, const uint8_t *p, size_t n, uint8_t fill) {
  return at == END ? holds(p - MARGIN, MARGIN, fill) : holds(output, (size_t)(p - output), fill) && holds(p + n, MARGIN, fill);
}
