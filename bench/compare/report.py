"""report.py TIMES PROBES: the tables of BENCHMARK.md, from what the benchmarks printed."""
import collections
import statistics
import sys

DOCS = ["small", "github_events", "twitter", "citm_catalog", "canada"]
ACCEPTED = {"repeated-key": "Repeated key", "lone-surrogate": "Lone surrogate", "invalid-utf8": "Invalid UTF-8",
            "trailing-comma": "Trailing comma", "nan": "`NaN`", "too-large": "`1e400`"}
LANGUAGES = {"node": "Node", "python": "Python", "go": "Go", "java": "Java", "native": "C, C++ and Rust"}


def read(path):
    with open(path, encoding="utf-8") as f:
        return [line.rstrip("\n").split("\t") for line in f]


def table(head, rows, align="---:"):
    print("| " + " | ".join(head) + " |\n| --- |" + f" {align} |" * (len(head) - 1))
    for row in rows:
        print("| " + " | ".join(row) + " |")
    print()


times, sizes, versions, spread = collections.defaultdict(list), {}, {}, []
for language, parser, version, doc, size, ns in read(sys.argv[1]):
    if ns == "crash":
        raise SystemExit(f"{parser} failed")
    doc = doc.removesuffix(".json")
    times[language, parser, doc].append(float(ns))
    sizes[doc], versions[language, parser] = int(size), version
for values in times.values():
    spread.append((max(values) - min(values)) / statistics.median(values))
answers = {(language, parser, probe): answer for language, parser, _, probe, _, answer in read(sys.argv[2])}


def speed(language, parser, doc):
    rate = 1000 * sizes[doc] / statistics.median(times[language, parser, doc])
    return f"{rate:,.0f}" if rate >= 10 else f"{rate:.2g}"


strict = []
for language, title in LANGUAGES.items():
    parsers = list(dict.fromkeys(parser for l, parser in versions if l == language))
    parsers.sort(key=lambda p: statistics.geometric_mean(statistics.median(times[language, p, d]) / sizes[d] for d in DOCS))
    print(f"### {title}\n")
    table(["MB/s"] + [f"{d}, {sizes[d] / 1000:,.0f} KB" for d in DOCS],
          [[f"{p} {versions[language, p]}".strip()] + [speed(language, p, d) for d in DOCS] for p in parsers])
    for p in parsers:
        strict.append([f"{p} ({title})" if language != "native" else p]
                      + ["accepts" if answers[language, p, probe] == "accepts" else "" for probe in ACCEPTED]
                      + [{"accepts": "yes", "rejects": "error"}.get(answers[language, p, "deep"], "crash")])
print("### What they accept\n")
table(["Parser", *ACCEPTED.values(), "100,000 levels"], strict, "---")
print(f"Spread between runs, (max - min) / median: {statistics.median(spread):.1%} in the middle, {max(spread):.1%} at most")
