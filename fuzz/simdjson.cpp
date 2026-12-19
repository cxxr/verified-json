/* Compares with simdjson, if it is installed: what it accepts, every value, and
   which keys repeat. The reference parser in tests/ref.h was written alongside
   this library, so the two could share a misunderstanding. This one can't. */
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <string_view>
#include <vector>
#include <simdjson.h>
#include "vjson.h"

using simdjson::dom::element;

#define CHECK(c, ...) do { if (!(c)) { fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); abort(); } } while (0)

extern "C" size_t mutate_document(uint8_t *data, size_t size, size_t max, unsigned seed);
extern "C" size_t LLVMFuzzerCustomMutator(uint8_t *data, size_t size, size_t max, unsigned seed) { return mutate_document(data, size, max, seed); }

static std::string_view src;
static std::vector<vjson_entry> tape;
static size_t repeating_object, repeat; /* the first object that repeats a key, and where */

static std::string decode(size_t i) {
  std::string s(tape[i].stop - tape[i].start - 2, '\0');
  s.resize((size_t)vjson_unescape((uint8_t *)s.data(), (const uint8_t *)src.data() + tape[i].start + 1, s.size()));
  return s;
}

/* Checks the value at tape entry i and returns the entry after it. */
static size_t compare(element e, size_t i) {
  size_t start = tape.at(i).start, next = i + 1;
  if (e.is_array()) {
    CHECK(src[start] == '[', "another kind of value at %zu", start);
    for (element child : e.get_array().value_unsafe()) next = compare(child, next);
  } else if (e.is_object()) {
    CHECK(src[start] == '{', "another kind of value at %zu", start);
    std::map<std::string, size_t> seen;
    for (auto field : e.get_object().value_unsafe()) {
      std::string key = decode(next);
      CHECK(src[tape.at(next).start] == '"' && key == field.key, "another key at %u", tape[next].start);
      if (!seen.emplace(key, next).second && i < repeating_object) { repeating_object = i; repeat = tape[next].start; }
      next = compare(field.value, next + 1);
    }
  } else {
    std::string text(src.substr(start, tape[i].stop - start));
    char *end;
    if (e.is_string()) CHECK(text[0] == '"' && decode(i) == e.get_string().value_unsafe(), "another string at %zu", start);
    else if (e.is_bool()) CHECK(text == (e.get_bool().value_unsafe() ? "true" : "false"), "another value at %zu", start);
    else if (e.is_null()) CHECK(text == "null", "another value at %zu", start);
    else CHECK(strtod(text.c_str(), &end) == e.get_double().value_unsafe() && !*end, "another number at %zu", start);
    return next;
  }
  CHECK(tape[i].stop == next, "the value at %zu ends elsewhere", start);
  return next;
}

/* simdjson also converts numbers, and refuses those that don't fit. */
static bool has_large_number() {
  for (vjson_entry t : tape) {
    std::string_view text = src.substr(t.start, t.stop - t.start);
    if (strchr("-0123456789", src[t.start]) && (text.size() > 18 || text.find_first_of("eE") != text.npos)) return true;
  }
  return false;
}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *in, size_t n) {
  static simdjson::dom::parser parser;
  src = {(const char *)in, n};
  if (src.substr(0, 3) == "\xEF\xBB\xBF") return 0; /* simdjson skips it */
  element root;
  simdjson::error_code error = parser.parse(in, n).get(root);
  tape.resize(n);
  int32_t r = vjson_parse_allow_duplicates(tape.data(), n, in, n);
  if (r <= 0) {
    CHECK(error, "only simdjson accepts this");
    return 0;
  }
  tape.resize((size_t)r);
  if (error == simdjson::DEPTH_ERROR || ((error == simdjson::NUMBER_ERROR || error == simdjson::BIGINT_ERROR) && has_large_number())) return 0;
  CHECK(!error, "simdjson rejects this: %s", simdjson::error_message(error));
  repeating_object = SIZE_MAX;
  CHECK(compare(root, 0) == (size_t)r, "entries left over");
  std::vector<vjson_entry> room(n);
  int32_t strict = vjson_parse(room.data(), n, in, n);
  if (repeating_object == SIZE_MAX) CHECK(strict == r, "vjson_parse returned %d for a document without repeats", strict);
  else CHECK(strict < 0 && vjson_error_offset(strict) == repeat, "vjson_parse returned %d, but the first repeat is at %zu", strict, repeat);
  return 0;
}
