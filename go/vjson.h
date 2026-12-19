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
   of the first tape entry after the last descendant. In an object, keys and
   values alternate. */
typedef struct {
  uint32_t start;
  uint32_t stop;
} vjson_entry;

/* Longest supported input in bytes. */
#define VJSON_MAX_INPUT ((size_t)0x7ffffffe)

/* Returned by every function for a longer input, without reading it. */
#define VJSON_TOO_LARGE INT32_MIN

/* Parse strict RFC 8259 JSON in UTF-8 into a tape of at most capacity entries.
   A capacity of n entries is always enough.
     > 0   src is valid. The result is the number of entries on the tape. What
           follows them in the tape's memory is unspecified.
     0     the tape is too short (never returned when capacity >= n). This
           says nothing about whether the rest of src is valid.
     < 0   src is not valid, or VJSON_TOO_LARGE. The tape's contents are
           unspecified.
   Rejects malformed UTF-8, a byte order mark, unpaired surrogate escapes,
   anything after the value, and an object that repeats a key. Keys are
   compared by the text they stand for, so "a" and "\u0061" are the same key.
   Besides the entries themselves this needs two spare entries for each key of
   the object with the most keys. It takes O(n log n) time whatever src holds.
   src and tape must not overlap. No other thread may write to tape until the
   call returns: while an array or object is open, its entry holds a link that
   the parser follows. src should not change either. If it does, say because
   it is memory shared with another process, the result means nothing, but the
   call still returns, stays inside both buffers, and leaves only entries with
   start < n and 0 < stop <= n. To trust the result, copy src first and use only
   the copy. */
int32_t vjson_parse(vjson_entry *tape, size_t capacity, const uint8_t *src, size_t n);

/* The same, but accepts an object that repeats a key, as the RFC allows. The
   caller must then decide what a repeat means. Do not use this where another
   program reads the same input: the two may pick different values. Needs no
   spare entries, writes nothing after the last entry, and takes O(n) time. */
int32_t vjson_parse_allow_duplicates(vjson_entry *tape, size_t capacity, const uint8_t *src, size_t n);

/* Where the problem is, for a negative result other than VJSON_TOO_LARGE: the
   offset of the first byte that no valid document could have there, or n when
   src ended too early. If the only problem is a repeated key, it is where the
   first repeated key starts in the first object that has one. In that case
   vjson_parse_allow_duplicates accepts the same input. */
static inline size_t vjson_error_offset(int32_t result) { return (size_t)(-(result + 1)); }

/* Decode the inside of a JSON string, that is src[start + 1] up to
   src[stop - 1] of an accepted string, to UTF-8. Writes at most n bytes to dst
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
