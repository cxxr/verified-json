# Benchmark

How fast vjson is next to other JSON parsers, and what each of them lets through.
The results are preliminary, because one parser is [still missing](#still-missing).

- **Python and Go:** faster than the standard library, by 9 to 37 percent in Python
  and 1.6 to 3.3 times in Go. The fastest parsers, orjson and go-json, are 1.3 to 4
  times as fast as vjson.
- **Node:** `JSON.parse` is 2 to 8 times as fast. vjson keeps up with the
  parsers that are written in JavaScript.
- **C:** simdjson is 1.7 to 11 times as fast as `vjson_parse`, which is faster than
  serde_json and nlohmann/json on every document.
- **Strictness:** only vjson and Go's `encoding/json/v2` refuse all of repeated keys,
  lone surrogates, invalid UTF-8, `NaN` and trailing commas. Looking for repeated keys
  costs `vjson_parse` up to half of its speed.

If speed matters most, use one of the parsers at the top of these tables. vjson is for
input that you don't trust.

## Results

In MB/s, so more is better. Each number is the median of five runs. Every parser builds the values its language works
with, except in the last table.

### Node

| MB/s | small, 2 KB | github_events, 65 KB | twitter, 632 KB | citm_catalog, 1,727 KB | canada, 2,251 KB |
| --- | ---: | ---: | ---: | ---: | ---: |
| JSON.parse v26.15.1 | 202 | 631 | 491 | 644 | 272 |
| secure-json-parse 4.1.1 | 182 | 397 | 372 | 559 | 193 |
| vjson | 45 | 79 | 63 | 92 | 117 |
| lossless-json 4.3.4 | 47 | 94 | 74 | 99 | 53 |
| jsonc-parser 3.3.1 | 39 | 95 | 74 | 70 | 52 |
| json-bigint 1.0.0 | 51 | 82 | 74 | 73 | 16 |
| json5 2.2.3 | 7.4 | 13 | 12 | 13 | 9.9 |

### Python

| MB/s | small, 2 KB | github_events, 65 KB | twitter, 632 KB | citm_catalog, 1,727 KB | canada, 2,251 KB |
| --- | ---: | ---: | ---: | ---: | ---: |
| orjson 3.13.0 | 196 | 623 | 433 | 411 | 222 |
| msgspec 0.23.0 | 200 | 599 | 378 | 346 | 201 |
| simdjson 8.0.0 | 121 | 383 | 249 | 306 | 193 |
| ujson 6.1.0 | 132 | 325 | 269 | 298 | 143 |
| vjson | 90 | 245 | 152 | 193 | 56 |
| rapidjson 1.26 | 87 | 234 | 149 | 152 | 50 |
| json 3.14.11 | 67 | 193 | 139 | 141 | 47 |

### Go

| MB/s | small, 2 KB | github_events, 65 KB | twitter, 632 KB | citm_catalog, 1,727 KB | canada, 2,251 KB |
| --- | ---: | ---: | ---: | ---: | ---: |
| goccy/go-json v0.12.0 | 99 | 388 | 325 | 361 | 208 |
| bytedance/sonic v1.16.0 | 98 | 377 | 259 | 302 | 154 |
| vjson | 73 | 189 | 158 | 226 | 155 |
| encoding/json/v2 go1.27.5 | 65 | 229 | 164 | 225 | 95 |
| json-iterator/go v1.1.12 | 69 | 207 | 160 | 211 | 55 |
| encoding/json go1.27.5 | 29 | 115 | 92 | 109 | 46 |

vjson keeps the text of each number, the others convert it to a `float64`. That helps
vjson on `canada`, which is nearly all numbers.

### C, C++ and Rust

| MB/s | small, 2 KB | github_events, 65 KB | twitter, 632 KB | citm_catalog, 1,727 KB | canada, 2,251 KB |
| --- | ---: | ---: | ---: | ---: | ---: |
| simdjson 5.5.0 | 1,432 | 4,516 | 3,972 | 3,820 | 916 |
| yyjson 0.13.0 | 1,258 | 2,495 | 2,355 | 2,258 | 821 |
| sonic-rs 0.5.12 | 811 | 2,304 | 1,577 | 1,920 | 773 |
| vjson_parse_allow_duplicates | 550 | 1,035 | 659 | 605 | 572 |
| RapidJSON 297637b | 383 | 491 | 564 | 1,241 | 642 |
| vjson_parse | 377 | 661 | 350 | 518 | 549 |
| simd-json 0.19.0 | 137 | 470 | 367 | 490 | 202 |
| serde_json 1.0.157 | 141 | 281 | 234 | 447 | 204 |
| cJSON 1.7.19 | 150 | 321 | 374 | 437 | 99 |
| nlohmann/json 3.12.0 | 87 | 132 | 130 | 184 | 70 |

These don't do the same work. `vjson_parse` checks the document and writes an index of
its values into memory that the caller provides. It doesn't convert numbers or decode
escapes. The others do, and build a tree. simd-json changes its input, so its time
includes a copy.

## What they accept

An empty cell means that the parser reports an error. The last column says whether it
can read 100,000 nested arrays.

| Parser | Repeated key | Lone surrogate | Invalid UTF-8 | Trailing comma | `NaN` | `1e400` | 100,000 levels |
| --- | --- | --- | --- | --- | --- | --- | --- |
| JSON.parse (Node) | accepts | accepts | accepts |  |  | accepts | yes |
| secure-json-parse (Node) | accepts | accepts | accepts |  |  | accepts | yes |
| vjson (Node) |  |  |  |  |  |  | yes |
| lossless-json (Node) |  | accepts | accepts |  |  | accepts | error |
| jsonc-parser (Node) | accepts | accepts | accepts |  |  | accepts | error |
| json-bigint (Node) | accepts | accepts | accepts |  |  |  | error |
| json5 (Node) | accepts | accepts | accepts | accepts | accepts | accepts | yes |
| orjson (Python) | accepts |  |  |  |  |  | error |
| msgspec (Python) | accepts |  |  |  |  |  | error |
| simdjson (Python) | accepts |  |  |  |  |  | error |
| ujson (Python) | accepts | accepts |  |  | accepts | accepts | error |
| vjson (Python) |  |  |  |  |  |  | yes |
| rapidjson (Python) | accepts |  |  |  | accepts |  | error |
| json (Python) | accepts | accepts |  |  | accepts | accepts | error |
| goccy/go-json (Go) | accepts | accepts | accepts |  |  |  | error |
| bytedance/sonic (Go) | accepts | accepts | accepts |  |  |  | error |
| vjson (Go) |  |  |  |  |  | accepts | error |
| encoding/json/v2 (Go) |  |  |  |  |  |  | error |
| json-iterator/go (Go) | accepts | accepts | accepts |  |  |  | error |
| encoding/json (Go) | accepts | accepts | accepts |  |  |  | error |
| simdjson | accepts |  |  |  |  |  | error |
| yyjson | accepts |  |  |  |  |  | yes |
| sonic-rs | accepts |  |  |  |  |  | error |
| vjson_parse_allow_duplicates | accepts |  |  |  |  | accepts | yes |
| RapidJSON | accepts |  |  |  |  |  | yes |
| vjson_parse |  |  |  |  |  | accepts | yes |
| simd-json | accepts |  |  |  |  |  | error |
| serde_json | accepts |  |  |  |  |  | error |
| cJSON | accepts |  | accepts |  |  | accepts | error |
| nlohmann/json | accepts |  |  |  |  |  | yes |

- The inputs are `{"admin":false,"admin":true}`, `"\ud800"`, a string with the byte
  `0xff`, `[1,]`, `[NaN]` and `[1e400]`. Each parser ran with its default settings, and
  some can be made stricter.
- The parsers for Node take strings, so Node has replaced invalid UTF-8 before they see
  it. vjson also takes bytes, and got them here.
- `vjson_parse` and vjson in Go leave numbers as text, so `1e400` is no error for them.
- vjson in Go stops at 10,000 levels, as `encoding/json` does.

## How it was measured

On an Intel Xeon Platinum 8375C with 8 virtual processors in the cloud, under Linux,
in December 2026. Nothing else was running. Every parser ran in a process of its own on
two processor cores, in five rounds. In each round it parsed for at least 0.3 seconds to
warm up and then 25 times for 20 milliseconds, or once if one document takes longer.
The round counts with the median of those. Between rounds a result typically varied by
4 percent, and by 25 percent at most. C, C++ and Rust were compiled for this processor
with `-O3`.

| Document | What it is |
| --- | --- |
| small | 50 small objects, which [rattle-json-parser](https://github.com/msuiche/rattle-json-parser) uses for its own benchmark |
| github_events | Events from GitHub's API, mostly strings |
| twitter | Search results from Twitter, mostly short strings, with 15 percent of its bytes in Japanese and other non-ASCII text |
| citm_catalog | A catalogue of concerts, with many small objects, numbers as keys and a lot of white space |
| canada | The borders of Canada, 111,000 numbers in nested arrays |

All but the first come from [simdjson's collection](https://github.com/simdjson/simdjson-data).

To repeat it on Linux with Docker, run `sh bench/compare/run.sh`. It takes about half
an hour. The versions of all parsers are pinned, and [report.py](bench/compare/report.py)
prints the tables above.

## Still missing

[rattle-json-parser](https://github.com/msuiche/rattle-json-parser) also replaces
`JSON.parse` in Node. It is written in [Rattle](https://github.com/anthropics/rattle),
which proves its memory safety, and starts a process for every document.
Its author measured 61 milliseconds for `small`, 6,269 times as long as `JSON.parse`,
under emulation. It has no ready-made binary, and building one takes hours, so its
results on this machine will follow.
