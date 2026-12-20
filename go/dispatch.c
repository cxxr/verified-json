/* Public entry points (tested, not proven). Each target has one proven
   implementation, so nothing is chosen at run time. */

#if defined(__ARMEB__) || defined(__AARCH64EB__) || \
    (defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
#error "vjson requires little-endian byte order"
#endif

#if defined(_WIN32) && !(defined(__GNUC__) && (defined(__x86_64__) || defined(__aarch64__)))
#error "vjson on Windows needs GCC or Clang and a 64-bit target"
#endif

/* The ARMv7 routines keep values in d0-d7. */
#if defined(__arm__) && !defined(__ARM_FP)
#error "vjson requires VFP registers on 32-bit Arm"
#endif

#include "vjson.h"

#if defined(__aarch64__)
#define NAME "aarch64"
#define PARSE vjson_parse_aarch64
#define PARSE_STRICT vjson_parse_strict_aarch64
#define UNESCAPE vjson_unescape_aarch64
#elif defined(__x86_64__)
#define NAME "x86_64"
#define PARSE vjson_parse_x86_64
#define PARSE_STRICT vjson_parse_strict_x86_64
#define UNESCAPE vjson_unescape_x86_64
#elif defined(__arm__)
#define NAME "armv7"
#define PARSE vjson_parse_armv7
#define PARSE_STRICT vjson_parse_strict_armv7
#define UNESCAPE vjson_unescape_armv7
#elif defined(__i386__)
#define NAME "i686"
#define PARSE vjson_parse_i686
#define PARSE_STRICT vjson_parse_strict_i686
#define UNESCAPE vjson_unescape_i686
#else
#error "vjson has no implementation for this architecture"
#endif

/* The proofs assume these calling conventions, so do not let a compiler flag
   or an unusual target change them. */
#if defined(__x86_64__)
#define ASM_ABI __attribute__((sysv_abi))
#elif defined(__i386__)
#define ASM_ABI __attribute__((regparm(0), cdecl))
#else
#define ASM_ABI
#endif

/* Internal: these need n <= VJSON_MAX_INPUT, which the functions below check. */
ASM_ABI int32_t PARSE(vjson_entry *tape, const uint8_t *src, uint32_t n, uint32_t capacity);
ASM_ABI int32_t PARSE_STRICT(vjson_entry *tape, const uint8_t *src, uint32_t n, uint32_t capacity);
ASM_ABI int32_t UNESCAPE(uint8_t *dst, const uint8_t *src, uint32_t n);

/* No tape is longer than its input (Document.length_le), and no object needs
   more spare entries than that leaves (Document.spare), so a larger capacity
   changes nothing. */
static size_t useful(size_t capacity, size_t n) { return capacity < n ? capacity : n; }

/* No buffer has room for that many entries. A caller who says so has multiplied
   and wrapped around, and the real buffer is small, however short the input. */
static int impossible(size_t entries) { return entries > SIZE_MAX / sizeof(vjson_entry); }

int32_t vjson_parse(vjson_entry *tape, size_t capacity, const uint8_t *src, size_t n) {
  size_t entries = useful(capacity, n);
  if (n > VJSON_MAX_INPUT || impossible(capacity)) return VJSON_TOO_LARGE;
  return PARSE_STRICT(tape, src, (uint32_t)n, (uint32_t)entries);
}

int32_t vjson_parse_allow_duplicates(vjson_entry *tape, size_t capacity, const uint8_t *src, size_t n) {
  size_t entries = useful(capacity, n);
  if (n > VJSON_MAX_INPUT || impossible(capacity)) return VJSON_TOO_LARGE;
  return PARSE(tape, src, (uint32_t)n, (uint32_t)entries);
}

int32_t vjson_unescape(uint8_t *dst, const uint8_t *src, size_t n) {
  if (n > VJSON_MAX_INPUT) return VJSON_TOO_LARGE;
  return UNESCAPE(dst, src, (uint32_t)n);
}

const char *vjson_impl(void) { return NAME; }
