"""bench.py PARSER time|probe FILE..."""
import importlib
import importlib.metadata
import json
import os
import platform
import statistics
import sys
import time

parser, mode, *files = sys.argv[1:]
PACKAGE = {"rapidjson": "python-rapidjson", "simdjson": "pysimdjson"}
MODULE = {"msgspec": "msgspec.json", "verified-json": "verified_json"}
module = importlib.import_module(MODULE.get(parser, parser))
parse = module.decode if parser == "msgspec" else module.loads
version = platform.python_version() if parser == "json" else "" if parser == "verified-json" else importlib.metadata.version(PACKAGE.get(parser, parser))


def measure(data):
    """Median time of one call in nanoseconds, over batches of at least 20 ms."""
    def batch(calls):
        start = time.perf_counter_ns()
        for _ in range(calls):
            parse(data)
        return (time.perf_counter_ns() - start) / calls

    end = time.monotonic() + 0.3
    while time.monotonic() < end:
        once = batch(1)
    calls = max(1, int(20e6 / min(once, batch(1), batch(1))) + 1)
    return statistics.median(batch(calls) for _ in range(25))


for file in files:
    with open(file, "rb") as f:
        data = f.read()
    if mode == "time":
        assert parse(data) == json.loads(data), (parser, file)
        result = measure(data)
    else:
        try:
            parse(data)
            result = "accepts"
        except (ValueError, RecursionError):
            result = "rejects"
    print("python", parser, version, os.path.basename(file), len(data), result, sep="\t", flush=True)
