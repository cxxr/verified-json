// bench PARSER time|probe FILE...
#define RAPIDJSON_SSE42 1
#if !defined(__SSE4_2__)
#undef RAPIDJSON_SSE42
#endif
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iterator>
#include <map>
#include <string>
#include <vector>
#include "cJSON.h"
#include "json.hpp"
#include "rapidjson/document.h"
#include "simdjson.h"
#include "vjson.h"
#include "yyjson.h"

using Text = simdjson::padded_string;
using Parse = std::function<bool(const Text &)>;

template <auto parse> static bool tape(const Text &t) {
  static std::vector<vjson_entry> entries;
  if (entries.size() < t.size()) entries.resize(t.size());
  return parse(entries.data(), entries.size(), reinterpret_cast<const uint8_t *>(t.data()), t.size()) > 0;
}

static const std::map<std::string, std::pair<const char *, Parse>> parsers = {
  {"vjson_parse", {"", tape<vjson_parse>}},
  {"vjson_parse_allow_duplicates", {"", tape<vjson_parse_allow_duplicates>}},
  {"simdjson", {SIMDJSON_VERSION, [](const Text &t) {
     static simdjson::dom::parser parser;
     simdjson::dom::element root;
     return parser.parse(t).get(root) == simdjson::SUCCESS;
   }}},
  {"yyjson", {YYJSON_VERSION_STRING, [](const Text &t) {
     yyjson_doc *doc = yyjson_read(t.data(), t.size(), 0);
     yyjson_doc_free(doc);
     return doc != nullptr;
   }}},
  {"RapidJSON", {"297637b", [](const Text &t) {
     rapidjson::Document doc;
     doc.Parse<rapidjson::kParseValidateEncodingFlag>(t.data(), t.size());
     return !doc.HasParseError();
   }}},
  {"cJSON", {"1.7.19", [](const Text &t) {
     cJSON *root = cJSON_ParseWithLength(t.data(), t.size());
     cJSON_Delete(root);
     return root != nullptr;
   }}},
  {"nlohmann/json", {"3.12.0", [](const Text &t) {
     return !nlohmann::json::parse(t.data(), t.data() + t.size(), nullptr, false).is_discarded();
   }}},
};

/// Median time of one call in nanoseconds, over batches of at least 20 ms.
static double measure(const Parse &parse, const Text &t) {
  using clock = std::chrono::steady_clock;
  auto batch = [&](long calls) {
    auto start = clock::now();
    for (long i = 0; i < calls; i++) if (!parse(t)) abort();
    return std::chrono::duration<double, std::nano>(clock::now() - start).count() / static_cast<double>(calls);
  };
  double once = 0;
  for (auto start = clock::now(); clock::now() - start < std::chrono::milliseconds(300);) once = batch(1);
  long calls = static_cast<long>(20e6 / std::min({once, batch(1), batch(1)})) + 1;
  std::vector<double> times(25);
  for (double &time : times) time = batch(calls);
  std::sort(times.begin(), times.end());
  return times[12];
}

int main(int argc, char **argv) {
  const std::string name = argv[1], mode = argv[2];
  const auto &[version, parse] = parsers.at(name);
  for (int i = 3; i < argc; i++) {
    std::ifstream file(argv[i], std::ios::binary);
    const std::string bytes((std::istreambuf_iterator<char>(file)), {});
    const Text text(bytes);
    const bool ok = parse(text);
    std::string result = ok ? "accepts" : "rejects";
    if (mode == "time") {
      if (!ok) return 1;
      result = std::to_string(measure(parse, text));
    }
    const std::string path = argv[i];
    printf("native\t%s\t%s\t%s\t%zu\t%s\n", name.c_str(), version, path.substr(path.rfind('/') + 1).c_str(), bytes.size(), result.c_str());
    fflush(stdout);
  }
}
