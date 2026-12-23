"""Fuzzes the extension against the json module. `make fuzz-py` runs it.

Each document comes from a seed of its own, so `--seed N --count 1` repeats one case. It is parsed from every type of input, with and
without callbacks. Besides values and errors this checks reference counts, and that a call leaves nothing allocated.
"""

import argparse
import concurrent.futures
import json
import math
import multiprocessing
import os
import random
import re
import signal
import subprocess
import sys
import time
import tracemalloc

import verified_json
from documents import document, minimize

STUCK = 60  # Seconds for one document. Normal ones take milliseconds.
TOKEN = re.compile(rb'"(?:[^"\\]|\\.)*"|[{}\[\]:,]|[^\s{}\[\]:,"]+', re.S)
PAIRED = re.compile(rb"(?:[^\\]|\\[^u]|\\u[^dD]|\\u[dD][0-7]|\\u[dD][89abAB]..\\u[dD][c-fC-F])*", re.S)


class Integer(str):
    pass


class Fraction(str):
    pass


class Bytes(bytes):
    pass


class Stop(Exception):
    pass


def refuse(name):
    raise ValueError(name)


def tokens(data):
    return [(m[0], m.start()) for m in TOKEN.finditer(data)]


def first_repeat(data):
    """Where the first repeated key starts, in the first object that has one."""
    found = tokens(data)
    objects, stack = [], []
    for (token, at), (after, _) in zip(found, found[1:]):
        if token in (b"{", b"["):
            stack.append((set(), []))
            objects.append(stack[-1])
        elif token in (b"}", b"]"):
            stack.pop()
        elif after == b":":
            key, (keys, repeats) = json.loads(token), stack[-1]
            if key in keys:
                repeats.append(at)
            keys.add(key)
    return next((repeats[0] for _, repeats in objects if repeats), None)


def first_unusable(data):
    """The error for the first number that Python cannot hold, and where it starts."""
    for token, at in tokens(data):
        if token[0] in b"-0123456789":
            if re.search(rb"[.eE]", token):
                if math.isinf(float(token)):
                    return "number is out of range", at
            elif len(token.lstrip(b"-")) > sys.get_int_max_str_digits():
                return "integer has too many digits", at
    return None


def oracle(data):
    """What json makes of data, keeping the text of numbers, and what is wrong with it. This corrects for what json lets by.
    The position in malformed input is None here. compare.py checks it against Go, where the tests know it."""
    try:
        value = json.loads(data.decode(), parse_constant=refuse, parse_int=Integer, parse_float=Fraction)
    except ValueError:
        return None, ("malformed", None)
    if b"\\u" in data and not PAIRED.fullmatch(data):
        return None, ("invalid JSON", None)
    repeat = first_repeat(data)
    return value, None if repeat is None else ("duplicate object key", repeat)


def loads(data, **hooks):
    """The value and None, or None and the error's message and offset."""
    try:
        return verified_json.loads(data, **hooks), None
    except verified_json.Error as error:
        message, _, at = str(error).partition(" at byte ")
        assert at == str(error.offset), error
        return None, (message, error.offset)


def caught(kind, data, **hooks):
    try:
        verified_json.loads(data, **hooks)
    except kind as error:
        return error
    return None


def references(objects):
    return [sys.getrefcount(o) for o in objects]


KEY_REFERENCES = references(json.loads('{"some key": 0}'))[0]


def same(a, b):
    """Equal in type, sign of zero, order of keys and number of references. Does not recurse."""
    todo = [(a, b)]
    while todo:
        a, b = todo.pop()
        assert type(a) is type(b), f"{a!r:.200} is not {b!r:.200}"
        assert a is b or sys.getrefcount(a) == sys.getrefcount(b), f"{a!r:.200} has {sys.getrefcount(a)} references, not {sys.getrefcount(b)}"
        if type(a) is list:
            assert len(a) == len(b), f"{len(a)} items, not {len(b)}"
            todo += zip(a, b)
        elif type(a) is dict:
            assert list(a) == list(b), f"keys {list(a)}, not {list(b)}"
            # CPython shares strings of up to one character.
            assert all(n == KEY_REFERENCES or len(k) < 2 for k, n in zip(a, references(a))), f"keys {list(a)} have {references(a)} references"
            todo += zip(a.values(), b.values())
        else:
            assert a == b and (a or str(a) == str(b)), f"{a!r:.200} is not {b!r:.200}"


def stop_at(n):
    def hook(text):
        nonlocal n
        n -= 1
        if n == 0:
            raise Stop(text)
        return text

    return hook


def exercise(data, text):
    """Every way through the extension, for what it leaves behind."""
    for given in [data, text] if text is not None else [data]:
        loads(given)
        loads(given, parse_int=Integer, parse_float=Fraction)
        for n in [1, 5]:
            hook = stop_at(n)
            caught((Stop, verified_json.Error), given, parse_int=hook, parse_float=hook)


def check_leaks(data, text):
    """A leak adds something every time, a cache that fills up does not."""
    watched = [data, text, verified_json.Error, Integer, Fraction]
    tracemalloc.start()
    try:
        exercise(data, text)
        for _ in range(50):
            counts, size = references(watched), tracemalloc.get_traced_memory()[0]
            exercise(data, text)
            grown, after = tracemalloc.get_traced_memory()[0] - size, references(watched)
            if grown <= 0 and counts == after:
                return
        raise AssertionError(f"each round leaves {grown} bytes and changes references from {counts} to {after}")
    finally:
        tracemalloc.stop()


def check(data):
    try:
        text = data.decode()
    except UnicodeDecodeError:
        text = None
    got, error = loads(data)
    exact, exact_error = loads(data, parse_int=Integer, parse_float=Fraction)
    try:
        want, problem = oracle(data)
    except RecursionError:
        pass  # Too deep for json. The other checks still apply.
    else:
        if problem is None:
            assert exact_error is None, f"got {exact_error} for a valid document"
            same(exact, want)
            unusable = first_unusable(data)
            assert error == unusable, f"got {error}, not {unusable}"
            if unusable is None:
                plain = json.loads(text)  # Held by a variable, like got, so that the counts agree.
                same(got, plain)
        elif problem[0] == "malformed":
            assert error == exact_error and error is not None, f"got {error} and {exact_error} for malformed input"
            assert error[0] == ("invalid JSON" if error[1] < len(data) else "unexpected end of JSON"), f"got {error} for {len(data)} bytes"
        else:
            assert error == exact_error and error[0] == problem[0] and problem[1] in (None, error[1]), f"got {error}, not {problem}"

    for given in [bytearray(data), memoryview(b"[" + data + b"]")[1:-1], Bytes(data), text]:
        if given is not None:
            other, other_error = loads(given)
            assert other_error == error, f"got {other_error} from {type(given).__name__}, {error} from bytes"
            same(other, got)

    if text is not None:
        for at in [0, len(text) // 2, len(text)]:
            broken = caught(verified_json.Error, text[:at] + "\ud800" + text[at:])
            assert broken is not None and broken.offset is None, f"got {broken} for an unpaired surrogate"

    # A callback may call loads again, overwrite the input, or raise.
    buffer, calls = bytearray(data), 0

    def meddle(number, kind):
        nonlocal calls
        calls += 1
        buffer[:] = b"\xff" * len(data)
        assert verified_json.loads(b'{"a":["\\n",%d]}' % calls) == {"a": ["\n", calls]}, "a callback got a wrong value from loads"
        return kind(number)

    changed, changed_error = loads(buffer, parse_int=lambda n: meddle(n, Integer), parse_float=lambda n: meddle(n, Fraction))
    assert changed_error == exact_error, f"got {changed_error} with a callback that changes the input, not {exact_error}"
    same(changed, exact)
    if calls:
        hook = stop_at(1 + calls // 2)
        assert caught(Stop, data, parse_int=hook, parse_float=hook) is not None, "ignored an exception from a callback"


def problem(data, leaks):
    """What is wrong with how verified_json handles data, or None."""
    try:
        check(data)
        if leaks:
            check_leaks(data, data.decode("utf-8", "replace"))
    except Exception as error:
        return f"{type(error).__name__}: {error}"[:2000]
    return None


def report(seed, found, data, first=None):
    first = seed if first is None else first
    print(f"\nseed {seed}: {found}\n  smallest input: {data[:1000]!r} ({len(data)} bytes)\n"
          f"  repeat with: make fuzz-py FUZZ_ARGS='--seed {first} --count {seed - first + 1}'", file=sys.stderr, flush=True)


def run(seed, count, seconds=math.inf, progress=None):
    """Check documents until one of the limits. False after reporting a failure.
    progress tells another process how many are done, and that this one is alive."""
    end, first, progress = time.monotonic() + seconds, seed, [0, 0] if progress is None else progress

    def fails(data):
        progress[1] += 1
        return problem(data, leaks)

    while progress[0] < count and time.monotonic() < end:
        seed, leaks = first + progress[0], progress[0] % 8 == 0  # Leaks take most of the time.
        data = document(random.Random(seed))
        found = fails(data)
        if found is not None:
            if fails(data) is None:  # It takes the documents before it as well.
                report(seed, found, data, first)
            else:
                data = minimize(data, lambda tries: (fails(t) is not None for t in tries))
                report(seed, fails(data) or found, data)
            return False
        progress[0] += 1
    return True


def work(*args):
    sys.exit(not run(*args))


def dies(data, wait):
    try:
        return subprocess.run([sys.executable, __file__, "--stdin"], input=data, capture_output=True, timeout=wait).returncode != 0
    except subprocess.TimeoutExpired:
        return True


def supervise(seed, count, seconds, jobs):
    """Run in other processes, to survive a crash and say which document caused it."""
    context = multiprocessing.get_context("fork")
    workers = []
    for first in range(seed, seed + (jobs << 32), 1 << 32):
        progress = context.RawArray("Q", 2)
        workers.append((context.Process(target=work, args=(first, count, seconds, progress), daemon=True), first, progress))
        workers[-1][0].start()
    seen, checked = {}, time.monotonic()
    while any(process.is_alive() for process, _, _ in workers) and not any(process.exitcode for process, _, _ in workers):
        time.sleep(0.1)
        if time.monotonic() - checked > STUCK:
            for process, first, progress in workers:
                if process.is_alive() and seen.get(first) == progress[1]:
                    process.kill()
                seen[first] = progress[1]
            checked = time.monotonic()
    print(f"{sum(progress[0] for _, _, progress in workers)} documents from seed {seed} in {jobs} processes")
    failed = [(process.exitcode, first, progress[0]) for process, first, progress in workers if process.exitcode]
    if failed and max(failed)[0] < 0:  # None of them could report anything itself.
        code, first, done = failed[0]
        data, last = document(random.Random(first + done)), first + done
        hung = code == -signal.SIGKILL  # Or it ran out of memory.
        wait = 5 if hung else STUCK
        if dies(data, wait):
            with concurrent.futures.ThreadPoolExecutor() as pool:
                data = minimize(data, lambda tries: list(pool.map(dies, tries, [wait] * len(tries))), batch=8, tries=200 if hung else 1000)
            first = last
        report(last, "no answer, or out of memory" if hung else f"died of signal {-code}", data, first)
    return not failed


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--seed", type=int, default=random.SystemRandom().randrange(1 << 32))
    parser.add_argument("--count", type=int, help="number of documents, instead of --seconds")
    parser.add_argument("--seconds", type=float, default=60)
    parser.add_argument("--jobs", type=int, default=os.cpu_count())
    parser.add_argument("--stdin", action="store_true", help="check the document on standard input")
    args = parser.parse_args()
    if args.stdin:
        sys.exit(problem(sys.stdin.buffer.read(), leaks=True))
    limits = (math.inf, args.seconds, args.jobs) if args.count is None else (args.count, math.inf, 1)
    sys.exit(not supervise(args.seed, *limits))


if __name__ == "__main__":
    main()
