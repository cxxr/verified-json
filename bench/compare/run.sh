#!/bin/sh
# Compare verified-json with other JSON parsers. Needs Docker on Linux, about 4 GB of disk
# and 50 minutes. The results end up in build/compare/results.md.
#   sh bench/compare/run.sh [ROUNDS]
# RATTLE_DIR may point to a checkout of github.com/msuiche/rattle-json-parser with a
# built dist/rattle_json. CPUS are the processors to measure on.
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
work=$root/build/compare
rounds=${1:-5}
CPUS=${CPUS:-2,3}
NODE=node:26.15.1-trixie-slim PYTHON=python:3.14-trixie GO=golang:1.27-trixie JAVA=eclipse-temurin:25 C=gcc:15-trixie RUST=rust:1-trixie
mkdir -p "$work/docs" "$work/probes"

# Otherwise the C library returns the memory of a large document to the system after
# every parse, and has to ask for it again. That halves the speed of some parsers in a
# program that only ever parses one document.
keep_memory=glibc.malloc.mmap_threshold=33554432:glibc.malloc.trim_threshold=536870912

inside() { # inside IMAGE NETWORK COMMAND...
  image=$1 network=$2; shift 2
  docker run --rm --network "$network" --cpuset-cpus "$CPUS" -e GLIBC_TUNABLES="$keep_memory" -v "$root:/repo:ro" -v "$work:/work" ${RATTLE_DIR:+-v "$RATTLE_DIR:/rattle:ro"} -w /work "$image" "$@"
}
network=${BUILD_NETWORK:-bridge}

# The documents that simdjson and others have long been measured with.
inside $GO "$network" sh -eu /repo/bench/compare/documents.sh
inside $NODE "$network" sh -euc 'mkdir -p node && cp /repo/bench/compare/node/package*.json node/ && cd node && npm ci --ignore-scripts --no-audit --no-fund'
inside $PYTHON "$network" sh -euc 'rm -rf python && mkdir python && pip install -q --root-user-action=ignore --only-binary :all: --target python/lib -r /repo/bench/compare/python/requirements.txt
  cp -r /repo/python /repo/asm /repo/src /repo/include /repo/Makefile python/ && rm -f python/python/verified_json/*.so && cd python && make -s PYTHON=python3 python/verified_json/_verified_json$(python3 -c "import sysconfig; print(sysconfig.get_config_var(\"EXT_SUFFIX\"))")'
inside $GO "$network" sh -euc 'cd /repo/bench/compare/go && GOCACHE=/work/go/cache GOMODCACHE=/work/go/mod go build -modcacherw -o /work/go/bench .'
inside $GO "$network" sh -eu /repo/bench/compare/java/fetch.sh
inside $JAVA none sh -euc 'javac -cp "java/lib/*" -d java/classes /repo/java/src/main/java/me/seancassidy/verifiedjson/*.java /repo/bench/compare/java/Bench.java'
inside $C "$network" sh -eu /repo/bench/compare/c/build.sh
inside $RUST "$network" sh -euc 'CARGO_HOME=/work/rust/home CARGO_TARGET_DIR=/work/rust/target RUSTFLAGS="-C target-cpu=native" cargo build -q --release --locked --manifest-path /repo/bench/compare/rust/Cargo.toml'

run() { # run MODE FILE: every parser of every language, each in a process of its own
  for parser in JSON.parse verified-json secure-json-parse json-bigint lossless-json jsonc-parser json5 ${RATTLE_DIR:+rattle-json-parser}; do
    inside $NODE none node /repo/bench/compare/node/bench.mjs "$parser" "$@" || echo "node	$parser		$(basename "$2")		crash"
  done
  for parser in json verified-json orjson ujson msgspec rapidjson simdjson; do
    inside $PYTHON none env PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=python/lib:python/python python3 /repo/bench/compare/python/bench.py $parser "$@" || echo "python	$parser		$(basename "$2")		crash"
  done
  for parser in encoding/json encoding/json/v2 verified-json goccy/go-json bytedance/sonic json-iterator/go; do
    inside $GO none go/bench $parser "$@" 2>/dev/null || echo "go	$parser		$(basename "$2")		crash"
  done
  for parser in verified-json Jackson Gson fastjson2 org.json json-smart; do
    inside $JAVA none java -cp "java/classes:java/lib/*" Bench $parser "$@" || echo "java	$parser		$(basename "$2")		crash"
  done
  for parser in vjson_parse vjson_parse_allow_duplicates simdjson yyjson RapidJSON cJSON nlohmann/json; do
    inside $C none c/bench $parser "$@" || echo "native	$parser		$(basename "$2")		crash"
  done
  for parser in serde_json simd-json sonic-rs; do
    inside $RUST none rust/target/release/bench $parser "$@" || echo "native	$parser		$(basename "$2")		crash"
  done
}

cd "$work"
: > probes.tsv; : > times.tsv
for probe in probes/*; do run probe "$probe" >> probes.tsv; done
for round in $(seq "$rounds"); do
  echo "round $round of $rounds" >&2
  for doc in docs/*.json; do run time "$doc" >> times.tsv; done
done
inside $PYTHON none python3 /repo/bench/compare/report.py times.tsv probes.tsv > results.md
