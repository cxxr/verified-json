# Build every C and C++ parser from its release, for the processor at hand.
mkdir -p c && cd c
get() { [ -f "$1" ] || curl -fsSL -o "$1" "https://raw.githubusercontent.com/$2"; }
get simdjson.h simdjson/simdjson/v5.5.0/singleheader/simdjson.h
get simdjson.cpp simdjson/simdjson/v5.5.0/singleheader/simdjson.cpp
get yyjson.h ibireme/yyjson/0.13.0/src/yyjson.h
get yyjson.c ibireme/yyjson/0.13.0/src/yyjson.c
get cJSON.h DaveGamble/cJSON/v1.7.19/cJSON.h
get cJSON.c DaveGamble/cJSON/v1.7.19/cJSON.c
get json.hpp nlohmann/json/v3.12.0/single_include/nlohmann/json.hpp
# The last release of RapidJSON is from 2016, so this is its main branch.
[ -d rapidjson ] || { mkdir rapidjson; curl -fsSL https://github.com/Tencent/rapidjson/archive/297637bc0a0f.tar.gz | tar -xz -C rapidjson --strip-components=1; }
sha256sum -c /repo/bench/compare/c/sources.sha256
flags="-O3 -march=native -DNDEBUG"
arch=$(uname -m)
gcc $flags -c yyjson.c cJSON.c
gcc $flags -I/repo/include -c /repo/src/dispatch.c /repo/asm/$arch.S
g++ $flags -std=c++20 -c simdjson.cpp
g++ $flags -std=c++20 -I. -I/repo/include -Irapidjson/include -o bench /repo/bench/compare/c/bench.cpp simdjson.o yyjson.o cJSON.o dispatch.o $arch.o
