/* Do the routines really bring back every register the calling convention
   protects? The proofs say so about the model; this asks the processor. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "vjson.h"

#if defined(__aarch64__)
#define ROUTINE(f) f##_aarch64
enum { SAVED = 19 * 8 }; /* x19-x28, d8-d15, x29 */
#elif defined(__arm__)
#define ROUTINE(f) f##_armv7
enum { SAVED = 8 * 4 + 8 * 8 }; /* r4-r11, d8-d15 */
#elif defined(__x86_64__)
#define ROUTINE(f) f##_x86_64
enum { SAVED = 6 * 8 }; /* rbx, rbp, r12-r15 */
#else
#define ROUTINE(f) f##_i686
enum { SAVED = 4 * 4 }; /* ebx, ebp, esi, edi */
#endif

/* Called directly, because the C code in between restores registers too. */
void ROUTINE(vjson_parse)(void);
void ROUTINE(vjson_parse_strict)(void);
void ROUTINE(vjson_unescape)(void);
int32_t call_with_regs(void (*fn)(void), const uintptr_t arg[4], const void *before, void *after);

static uint64_t rng = 88172645463325252ull;
static uint32_t rnd(uint32_t n) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return (uint32_t)(rng >> 32) % n; }

int main(void) {
  static const char *pieces[] = {"{", "}", "[", "]", ",", ":", "\"a\"", "\"b\"", "\"\\u0061\"", "\"\\ud83d\\ude00\"", "1", "-2.5e3", "true", " ", "\"\xc3\xa9\"", "\\n"};
  static const char *documents[] = {"{\"a\":1,\"b\":[1,2,{\"c\":null}],\"\\u0061b\":\"x\"}", "{\"k\":1,\"j\":2,\"k\":3}", "[[[[]]]]", "\"\\ud83d\\ude00\""};
  void (*const routines[])(void) = {ROUTINE(vjson_parse), ROUTINE(vjson_parse_strict), ROUTINE(vjson_unescape)};
  static uint8_t src[512];
  static vjson_entry tape[sizeof src];
  unsigned results[3] = {0, 0, 0};
  for (unsigned i = 0; i < 60000; i++) {
    size_t n = 0;
    if (i % 2) {
      const char *d = documents[rnd(4)];
      n = strlen(d);
      memcpy(src, d, n);
      if (rnd(2)) src[rnd((uint32_t)n)] = (uint8_t)rnd(256);
    } else {
      for (uint32_t k = rnd(40); k; k--) {
        const char *p = pieces[rnd(16)];
        memcpy(src + n, p, strlen(p));
        n += strlen(p);
      }
    }
    uint8_t before[SAVED], after[SAVED];
    for (size_t k = 0; k < SAVED; k++) before[k] = (uint8_t)rnd(256);
    /* the upper half of a 64-bit register holding a 32-bit argument may be anything */
    const uintptr_t junk = (uintptr_t)((uint64_t)rnd(UINT32_MAX) << 32);
    const uintptr_t arg[4] = {(uintptr_t)tape, (uintptr_t)src, junk | n, junk | rnd((uint32_t)n + 2)};
    int32_t r = call_with_regs(routines[i % 3], arg, before, after);
    results[r > 0 ? 0 : r ? 1 : 2]++;
    if (memcmp(before, after, SAVED)) {
      fprintf(stderr, "routine %u changed a register it has to preserve on:\n%.*s\n", i % 3, (int)n, (const char *)src);
      return 1;
    }
  }
  if (!results[0] || !results[1] || !results[2]) { fprintf(stderr, "a kind of result never came up\n"); return 1; }
  printf("registers preserved in 60000 calls\n");
  return 0;
}
