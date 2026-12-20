#ifndef VJSON_H
#define VJSON_H
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* One tape entry per value and per object key, in document order. start is
   the byte offset where the value begins, so src[start] tells its kind:
   { [ " t f n or the start of a number. For strings, numbers and literals stop
   is the offset just past the end. For objects and arrays stop is the index
   of the first tape entry after the last descendant. An object's contents are
   a key, its value and that value's own contents, then the next key.

   A tape is of no use without its src. What stop means depends on src[start],
   so src must stay as it was for as long as the tape is read.
   Decode keys before comparing them: "\u0061" is the key a. Decoded text can
   contain NUL and has none at its end, so compare lengths too.
   Nesting is limited only by n. Do not walk a tape recursively without a limit
   of your own. */
typedef struct {
  uint32_t start;
  uint32_t stop;
} vjson_entry;

/* Longest supported input in bytes. */
#define VJSON_MAX_INPUT ((size_t)0x7ffffffe)

/* Returned by every function for a longer input, without reading it, and by the
   parsers for a capacity whose size in bytes does not fit in a size_t. */
#define VJSON_TOO_LARGE INT32_MIN

#if defined(__GNUC__)
#define VJSON_CHECK_RESULT __attribute__((warn_unused_result))
#else
#define VJSON_CHECK_RESULT
#endif

/* Parse strict RFC 8259 JSON in UTF-8 into a tape of at most capacity entries.
   A capacity of n entries is always enough. On 32-bit targets, check that
   n * sizeof(vjson_entry) does not overflow before you allocate that much.
     > 0   src is valid. The result is the number of entries on the tape. What
           follows them in the tape's memory is unspecified.
     0     the tape is too short (never returned when capacity >= n). src has
           not been accepted: it may or may not be valid. The tape's contents
           are unspecified.
     < 0   src is not valid, or VJSON_TOO_LARGE. The tape's contents are
           unspecified.
   Rejects malformed UTF-8, a byte order mark, unpaired surrogate escapes,
   anything after the value, and an object that repeats a key. Keys are the same
   if they stand for the same characters, so "a" and "\u0061" are, but "a" and
   "A" are not, nor are composed and decomposed forms of an accented letter. If
   whatever reads the data next is less exact, a repeat for it is not one here.
   Besides the entries themselves this needs two spare entries for each key of
   the object with the most keys. It takes O(n log n) time whatever src holds.
   src and tape must not overlap, and no other thread may write to tape until the
   call returns. While an array or object is open, its entry holds a link that the
   parser follows. So every entry also needs memory of its own. If tape maps the
   same memory twice, as a mirrored ring buffer does, the parser can follow a wrong
   link and read or write outside it.
   src must not change until you are done with the tape. If someone else can write
   to it, say because it is memory shared with another process, copy it first and
   use only the copy. A change makes the result meaningless and can delay it for
   minutes, even for 8 KB. But the call still returns and stays inside both
   buffers. A positive result is then at most n and its entries have start < n and
   0 < stop <= n, and an error offset is at most n. */
VJSON_CHECK_RESULT int32_t vjson_parse(vjson_entry *tape, size_t capacity, const uint8_t *src, size_t n);

/* The same, but accepts an object that repeats a key, as the RFC allows. The
   caller must then decide what a repeat means. Do not use this where another
   program reads the same input: the two may pick different values. Needs no
   spare entries, takes O(n) time, and on success what follows the last entry in
   the tape's memory is as it was. */
VJSON_CHECK_RESULT int32_t vjson_parse_allow_duplicates(vjson_entry *tape, size_t capacity, const uint8_t *src, size_t n);

/* Where the problem is, for a negative result other than VJSON_TOO_LARGE: the
   offset of the first byte that no JSON document could have there, or n when src
   ended too early. Repeated keys are looked for only once all of src has turned
   out to be JSON. Then it is where the first repeated key starts, in the first
   object that has one, and vjson_parse_allow_duplicates accepts the same input. */
static inline size_t vjson_error_offset(int32_t result) { return (size_t)(-(result + 1)); }

/* Decode the inside of a JSON string to UTF-8. For a tape entry of an accepted
   document, that is the stop - start - 2 bytes from src + start + 1. Writes at most n bytes to dst
   and returns how many. dst must have room for n bytes and not overlap src.
   Text that the parser would not accept, or that changes during the call, gives
   meaningless bytes, but stays in bounds. */
int32_t vjson_unescape(uint8_t *dst, const uint8_t *src, size_t n);

/* Name of the implementation in use. */
const char *vjson_impl(void);

#ifdef __cplusplus
}
#endif
#endif
