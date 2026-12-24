"""Feeds the same documents to all packages and compares what they make of them. `make fuzz-compare` runs it.

Each package has a small command, called canon, that reads documents, each after its length in four bytes. For each it prints a line
with four fields: the value from bytes and from a string, then both again with numbers converted. A field that does not apply is -.

    n t f       null, true, false
    #1.50       a number as written, or converted to an int
    =3ff8...    a number converted to a double, as its bits
    "6162       a string, in hexadecimal UTF-8
    [t,n,]      an array
    {61:t,}     an object, in order of its keys' bytes
    !3 ...      an error at offset 3, and its message
"""

import argparse
import math
import os
import random
import re
import struct
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from documents import document, minimize

ROOT = Path(__file__).parents[2]
PACKAGES = {"Go": [], "Java": [], "Python": [sys.executable, ROOT / "python/tests/canon.py"], "TypeScript": ["node", ROOT / "typescript/test/canon.ts"]}
NUMBER = re.compile(rb'"(?:[^"\\]|\\.)*"|(-?\d[-+.\deE]*)', re.S)
BRACKET = re.compile(rb'"(?:[^"\\]|\\.)*"|([\[{])|([\]}])', re.S)
DEPTH = 10000  # MaxDepth in the Go package. The others have no limit.
STUCK = 60  # Seconds for one batch. Normal ones take less than one.
pool = ThreadPoolExecutor()


def ask(command, documents, wait):
    """The fields for each document. One that ends the process, or that it never answers, has a single field about that."""
    with tempfile.TemporaryFile() as batch:
        for data in documents:
            batch.write(len(data).to_bytes(4, "little") + data)
        batch.seek(0)
        try:
            done = subprocess.run(command, stdin=batch, capture_output=True, timeout=wait)
            lines, end = done.stdout.decode().splitlines(), f"exit code {done.returncode}: {done.stderr.decode(errors='replace')[-1500:]}"
            if done.returncode == 0 and len(lines) == len(documents):
                return [line.split("\t") for line in lines]
        except subprocess.TimeoutExpired as error:
            lines, end = (error.stdout or b"").decode().splitlines(), "no answer"
    if len(documents) == 1:
        return [[end]]
    # The culprit is the first without an answer. Nobody looks at what follows it.
    at = min(len(lines), len(documents) - 1)
    lines = (ask(command, documents[:at], wait) if at else []) + ask(command, documents[at:at + 1], wait)
    if all(len(line) == 4 for line in lines):
        lines[at] = [end]  # It takes the documents before it as well.
    return lines + [["not reached"]] * (len(documents) - at - 1)


def normal(field, text=None):
    """Errors with the same wording and byte offsets in all packages. text is the input if the offset counts its UTF-16 units."""
    if not field.startswith("!"):
        return field
    offset, message = field[1:].split(" ", 1)
    message, _, at = message.lower().removeprefix("verifiedjson: ").replace(" at byte ", " at ").replace(" at index ", " at ").rpartition(" at ")
    if at != offset:
        return f"{field} contradicts itself"
    if text is not None:
        offset = len(text.encode("utf-16-le")[:2 * int(offset)].decode("utf-16-le", "replace").encode())
    return f"!{offset} {message}"


def converted(field, data, language):
    """What a package should give with numbers converted, from what it gives with their text."""
    if field.startswith("!"):
        return field
    for m in NUMBER.finditer(data):
        if m[1] and language == "Python" and not re.search(rb"[.eE]", m[1]):
            if len(m[1].lstrip(b"-")) > sys.get_int_max_str_digits():
                return f"!{m.start()} integer has too many digits"
        elif m[1] and math.isinf(float(m[1])):
            return f"!{m.start()} number is out of range"

    def convert(m):
        if language == "Python" and not re.search("[.eE]", m[1]):
            return f"#{int(m[1])}"
        return "=" + struct.pack(">d", float(m[1])).hex()

    return re.sub(r"#([-+.\deE]+)", convert, field)


def too_deep(data):
    """Where a valid document first goes deeper than the Go package allows, or None."""
    depth = 0
    if data.count(b"[") + data.count(b"{") > DEPTH:
        for m in BRACKET.finditer(data):
            depth += (m[1] is not None) - (m[2] is not None)
            if depth > DEPTH:
                return m.start()
    return None


def difference(data, answers):
    """How the packages differ, or None. answers has each package's fields."""
    for name, fields in answers.items():
        if len(fields) != 4:
            return f"{name}: {fields[0]}"
    go = normal(answers["Go"][0])
    seen = {"Go from a string": (normal(answers["Go"][1]), go)}
    limit = f"!{too_deep(data)} nested too deeply"
    if go == limit:
        go = normal(answers["Python"][0])  # The others still have to agree.
    elif "nested" in go or (go[0] != "!" and "None" not in limit):
        return f"Go gives\n    {go[:1500]}\n  and the first bracket past its limit is at {too_deep(data)}"
    try:
        text = data.decode()
    except UnicodeDecodeError:
        text = None
    seen["Java"] = normal(answers["Java"][0]), go
    seen["Java from a string"] = normal(answers["Java"][1], text), "-" if text is None else go
    for name in ["Python", "TypeScript"]:
        units, numbers = text if name == "TypeScript" else None, converted(go, data, name)
        seen[name] = normal(answers[name][0]), go
        seen[f"{name} from a string"] = normal(answers[name][1], units), "-" if text is None else go
        seen[f"{name} with numbers converted"] = normal(answers[name][2]), numbers
        seen[f"{name} from a string with numbers converted"] = normal(answers[name][3], units), "-" if text is None else numbers
    for name, (got, want) in seen.items():
        if got != want:
            return f"{name} gives\n    {got[:1500]}\n  but by the Go package it should be\n    {want[:1500]}"
    return None


def differences(documents, wait=STUCK):
    answers = dict(zip(PACKAGES, pool.map(lambda command: ask(command, documents, wait), PACKAGES.values())))
    return [difference(data, {name: lines[i] for name, lines in answers.items()}) for i, data in enumerate(documents)]


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("go", help="the Go package's canon command")
    parser.add_argument("java", help="the directory with the classes of the Java package and its canon command")
    parser.add_argument("--seed", type=int, default=random.SystemRandom().randrange(1 << 32))
    parser.add_argument("--count", type=int, help="number of documents, instead of --seconds")
    parser.add_argument("--seconds", type=float, default=60)
    args = parser.parse_args()
    PACKAGES["Go"] = [os.path.abspath(args.go)]
    PACKAGES["Java"] = ["java", "-cp", os.path.abspath(args.java), "me.seancassidy.verifiedjson.Canon"]
    end = time.monotonic() + args.seconds
    done = 0
    while done < args.count if args.count is not None else time.monotonic() < end:
        size = min(1000, args.count - done) if args.count is not None else 1000
        batch = [document(random.Random(args.seed + done + i)) for i in range(size)]
        for i, found in enumerate(differences(batch)):
            if found is not None:
                seed = args.seed + done + i
                wait, tries = (5, 1000) if "no answer" in found else (STUCK, 20000)
                small = minimize(batch[i], lambda candidates: [d is not None for d in differences(candidates, wait)], 32, tries)
                again = differences([small], wait)[0]  # Not if it takes the documents before it.
                print(f"\nseed {seed}: {again or found}\n  smallest input: {small[:1000]!r} ({len(small)} bytes)\n  repeat with: make fuzz-compare "
                      f"FUZZ_ARGS='--seed {seed if again else args.seed + done} --count {1 if again else i + 1}'", file=sys.stderr)
                sys.exit(1)
        done += size
    print(f"{done} documents from seed {args.seed}")


if __name__ == "__main__":
    main()
