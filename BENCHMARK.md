# Benchmark

How fast verified-json is next to other JSON parsers, and what each of them lets through.

- **Python and Go:** faster than the standard library, by 9 to 36 percent in Python and
  1.7 to 2.8 times in Go. The fastest parsers, orjson and go-json, are 1.3 to 4 times as
  fast as verified-json.
- **Node:** `JSON.parse` is 2.4 to 8 times as fast. verified-json is in the same range
  as most parsers that are written in JavaScript, and is 1.9 to 29 times as fast as
  [rattle-json-parser](#rattle-json-parser), the other one with proofs.
- **Java:** Jackson is 1.7 to 2.7 times as fast and fastjson2 up to 3.4 times. On
  `canada`, which is nearly all numbers, verified-json is 3.5 times as fast as Jackson,
  because it doesn't convert them.
- **C:** simdjson is 1.7 to 11 times as fast as `vjson_parse`, which is faster than
  serde_json and nlohmann/json on every document.
- **Strictness:** only verified-json and Go's `encoding/json/v2` refuse all of repeated
  keys, lone surrogates, invalid UTF-8, `NaN` and trailing commas. Looking for repeated
  keys costs `vjson_parse` up to half of its speed.

If speed matters most, use one of the parsers at the top of these tables. verified-json
is for input that you don't trust.

## Results

In MB/s, so more is better. Each number is the median of five runs. Every parser builds
the values its language works with, except in the last table.

### Node

| MB/s | small, 2 KB | github_events, 65 KB | twitter, 632 KB | citm_catalog, 1,727 KB | canada, 2,251 KB |
| --- | ---: | ---: | ---: | ---: | ---: |
| JSON.parse v26.15.1 | 193 | 625 | 481 | 634 | 275 |
| secure-json-parse 4.1.1 | 177 | 389 | 368 | 547 | 193 |
| lossless-json 4.3.4 | 48 | 95 | 76 | 121 | 61 |
| verified-json | 45 | 79 | 63 | 89 | 114 |
| jsonc-parser 3.3.1 | 38 | 92 | 73 | 67 | 49 |
| json-bigint 1.0.0 | 61 | 84 | 97 | 84 | 16 |
| rattle-json-parser 39b7faf | 1.5 | 25 | 33 | 38 | 9.2 |
| json5 2.2.3 | 7.8 | 15 | 13 | 13 | 9.8 |

### Python

| MB/s | small, 2 KB | github_events, 65 KB | twitter, 632 KB | citm_catalog, 1,727 KB | canada, 2,251 KB |
| --- | ---: | ---: | ---: | ---: | ---: |
| orjson 3.13.0 | 199 | 624 | 435 | 411 | 219 |
| msgspec 0.23.0 | 202 | 596 | 378 | 342 | 199 |
| simdjson 8.0.0 | 120 | 391 | 251 | 312 | 190 |
| ujson 6.1.0 | 132 | 326 | 273 | 290 | 142 |
| verified-json | 91 | 252 | 151 | 191 | 54 |
| rapidjson 1.26 | 87 | 234 | 148 | 180 | 50 |
| json 3.14.11 | 67 | 192 | 138 | 152 | 47 |

### Go

| MB/s | small, 2 KB | github_events, 65 KB | twitter, 632 KB | citm_catalog, 1,727 KB | canada, 2,251 KB |
| --- | ---: | ---: | ---: | ---: | ---: |
| goccy/go-json v0.12.0 | 99 | 381 | 311 | 347 | 197 |
| bytedance/sonic v1.16.0 | 94 | 396 | 274 | 300 | 150 |
| verified-json | 75 | 188 | 150 | 227 | 131 |
| encoding/json/v2 go1.27.5 | 65 | 222 | 162 | 220 | 92 |
| json-iterator/go v1.1.12 | 68 | 207 | 163 | 216 | 55 |
| encoding/json go1.27.5 | 29 | 114 | 90 | 108 | 47 |

verified-json keeps the text of each number, the others convert it to a `float64`. That
helps verified-json on `canada`, which is nearly all numbers.

### Java

| MB/s | small, 2 KB | github_events, 65 KB | twitter, 632 KB | citm_catalog, 1,727 KB | canada, 2,251 KB |
| --- | ---: | ---: | ---: | ---: | ---: |
| fastjson2 2.0.66 | 298 | 759 | 527 | 655 | 254 |
| json-smart 2.6.1 | 250 | 552 | 415 | 386 | 92 |
| Jackson 2.23.1 | 217 | 591 | 421 | 580 | 62 |
| Gson 2.15.0 | 166 | 403 | 354 | 445 | 55 |
| verified-json | 124 | 222 | 183 | 249 | 220 |
| org.json 20261213 | 38 | 41 | 47 | 43 | 36 |

verified-json keeps the text of each number here too. The others convert it, fastjson2 and
org.json to a `BigDecimal` if it has a fraction, Jackson and Gson to a `double`.

### C, C++ and Rust

| MB/s | small, 2 KB | github_events, 65 KB | twitter, 632 KB | citm_catalog, 1,727 KB | canada, 2,251 KB |
| --- | ---: | ---: | ---: | ---: | ---: |
| simdjson 5.5.0 | 1,456 | 4,435 | 3,956 | 3,878 | 906 |
| yyjson 0.13.0 | 1,317 | 2,496 | 2,355 | 2,259 | 822 |
| sonic-rs 0.5.12 | 839 | 2,252 | 1,581 | 1,915 | 770 |
| vjson_parse_allow_duplicates | 550 | 1,032 | 658 | 605 | 571 |
| RapidJSON 297637b | 375 | 490 | 565 | 1,241 | 584 |
| vjson_parse | 376 | 662 | 350 | 518 | 550 |
| simd-json 0.19.0 | 146 | 512 | 369 | 493 | 278 |
| serde_json 1.0.157 | 133 | 276 | 232 | 443 | 286 |
| cJSON 1.7.19 | 150 | 322 | 376 | 433 | 96 |
| nlohmann/json 3.12.0 | 89 | 132 | 130 | 184 | 69 |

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
| lossless-json (Node) |  | accepts | accepts |  |  | accepts | error |
| verified-json (Node) |  |  |  |  |  |  | yes |
| jsonc-parser (Node) | accepts | accepts | accepts |  |  | accepts | error |
| json-bigint (Node) | accepts | accepts | accepts |  |  |  | error |
| rattle-json-parser (Node) | accepts | accepts | accepts |  |  | accepts | yes |
| json5 (Node) | accepts | accepts | accepts | accepts | accepts | accepts | yes |
| orjson (Python) | accepts |  |  |  |  |  | error |
| msgspec (Python) | accepts |  |  |  |  |  | error |
| simdjson (Python) | accepts |  |  |  |  |  | error |
| ujson (Python) | accepts | accepts |  |  | accepts | accepts | error |
| verified-json (Python) |  |  |  |  |  |  | yes |
| rapidjson (Python) | accepts |  |  |  | accepts |  | error |
| json (Python) | accepts | accepts |  |  | accepts | accepts | error |
| goccy/go-json (Go) | accepts | accepts | accepts |  |  |  | error |
| bytedance/sonic (Go) | accepts | accepts | accepts |  |  |  | error |
| verified-json (Go) |  |  |  |  |  | accepts | error |
| encoding/json/v2 (Go) |  |  |  |  |  |  | error |
| json-iterator/go (Go) | accepts | accepts | accepts |  |  |  | error |
| encoding/json (Go) | accepts | accepts | accepts |  |  |  | error |
| fastjson2 (Java) | accepts | accepts |  | accepts | accepts | accepts | error |
| json-smart (Java) | accepts | accepts | accepts | accepts | accepts | accepts | error |
| Jackson (Java) | accepts | accepts |  |  |  | accepts | error |
| Gson (Java) | accepts | accepts | accepts | accepts | accepts | accepts | error |
| verified-json (Java) |  |  |  |  |  | accepts | yes |
| org.json (Java) |  | accepts | accepts | accepts | accepts | accepts | error |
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
  it. verified-json also takes bytes, and got them here. In Java, Gson, org.json and
  json-smart got strings and the others bytes.
- `vjson_parse` and verified-json in Go and Java leave numbers as text, so `1e400` is no
  error for them.
- verified-json in Go stops at 10,000 levels, as `encoding/json` does.

## rattle-json-parser

[rattle-json-parser](https://github.com/msuiche/rattle-json-parser) answers the same bug
in V8 as verified-json does. It is written in
[Rattle](https://github.com/anthropics/rattle), which proves that the parser's machine
code is memory safe. It doesn't prove which documents the parser accepts. It aims to
behave as `JSON.parse` does, so it also accepts repeated keys. Its author calls it a
research proof of concept, not a replacement for high throughput.

It starts a new process for every document. That is on purpose, so that nothing that
goes wrong in the parser can reach the memory of Node. It also decides the speed:

- **Small documents:** `small` takes 1.0 ms, against 0.035 ms with verified-json and
  0.008 ms with `JSON.parse`. Nearly all of that is the start of the process. The start
  takes longer the more memory Node is using: 1 ms with 50 MB in use, 17 ms with 450 MB
  and 65 ms with 1.6 GB.
- **Large documents:** the parser itself is quick. For `canada`, the process and its
  pipes take about 20 of the 245 ms. The rest is the JavaScript around it, which builds
  the values and keeps a record of each one.

There is no ready-made binary. Building the compiler and the parser took about four
hours on this machine, and gave byte for byte the binary that its author measured.

## How it was measured

On an Intel Xeon Platinum 8375C with 8 virtual processors in the cloud, under Linux, in
December 2026. Nothing else was running. Every parser read every document in a process
of its own on two processor cores, in five rounds. In each round it parsed for at least
0.3 seconds to warm up, or 3 seconds in Java, and then 25 times for 20 milliseconds, or
once if one document takes longer. The round counts with the median of those. Between
rounds a result typically varied by 4 percent, and by 42 percent at most. C, C++ and
Rust were compiled for this processor with `-O3`. Java is version 25 with its default
settings.

The C library was told to keep freed memory, as it does by itself in a program that has
been running for a while. Without that, yyjson and some others ran at half their speed
on large documents.

| Document | What it is |
| --- | --- |
| small | 50 small objects, which [rattle-json-parser](https://github.com/msuiche/rattle-json-parser) uses for its own benchmark |
| github_events | Events from GitHub's API, mostly strings |
| twitter | Search results from Twitter, mostly short strings, with 15 percent of its bytes in Japanese and other non-ASCII text |
| citm_catalog | A catalogue of concerts, with many small objects, numbers as keys and a lot of white space |
| canada | The borders of Canada, 111,000 numbers in nested arrays |

All but the first come from [simdjson's collection](https://github.com/simdjson/simdjson-data).

To repeat it on Linux with Docker, run `sh bench/compare/run.sh`. It takes about 50
minutes. The versions of all parsers are pinned, and [report.py](bench/compare/report.py)
prints the tables above. rattle-json-parser is only included if `RATTLE_DIR` names a
directory in which you have built it.
