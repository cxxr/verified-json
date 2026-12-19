/* Public entry points (tested, not proven). Each target has one proven
   implementation, so nothing is chosen at run time. */

#if defined(__ARMEB__) || defined(__AARCH64EB__) || \
    (defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
#error "vjson requires little-endian byte order"
#endif

/* The x86-64 assembly reads its arguments from the System V registers. A
   Windows build would link, then use the wrong ones. */
#if defined(_WIN32) || defined(__CYGWIN__)
#error "vjson does not support Windows yet"
#endif

#include "vjson.h"

#if defined(__aarch64__)
#define NAME "aarch64"
#define PARSE vjson_parse_aarch64
#define UNESCAPE vjson_unescape_aarch64
#elif defined(__x86_64__)
#define NAME "x86_64"
#define PARSE vjson_parse_x86_64
#define UNESCAPE vjson_unescape_x86_64
#elif defined(__arm__)
#define NAME "armv7"
#define PARSE vjson_parse_armv7
#define UNESCAPE vjson_unescape_armv7
#elif defined(__i386__)
#define NAME "i686"
#define PARSE vjson_parse_i686
#define UNESCAPE vjson_unescape_i686
#else
#error "vjson has no implementation for this architecture"
#endif

int32_t PARSE(vjson_entry *tape, const uint8_t *src, uint32_t n, uint32_t capacity);
int32_t UNESCAPE(uint8_t *dst, const uint8_t *src, uint32_t n);

int32_t vjson_parse(vjson_entry *tape, size_t capacity, const uint8_t *src, size_t n) {
  if (n > VJSON_MAX_INPUT) return VJSON_TOO_LARGE;
  /* No tape is longer than its input, so a larger capacity changes nothing. */
  return PARSE(tape, src, (uint32_t)n, (uint32_t)(capacity < n ? capacity : n));
}

int32_t vjson_unescape(uint8_t *dst, const uint8_t *src, size_t n) {
  if (n > VJSON_MAX_INPUT) return VJSON_TOO_LARGE;
  return UNESCAPE(dst, src, (uint32_t)n);
}

const char *vjson_impl(void) { return NAME; }
