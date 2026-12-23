import gc
import json
import random
import subprocess
import sys
import textwrap
import threading
import tracemalloc
import unittest

import fuzz
import verified_json

try:
    import _testcapi
except ImportError:
    _testcapi = None

REJECTED = [
    b"", b" ", b"nul", b"NaN", b"Infinity", b"-Infinity", b"01", b"1.", b".5", b"+1", b"[1,]", b"[,1]", b'{"a":1,}', b"{a:1}",
    b"{'a':1}", b"[1 2]", b"[1}", b'{"a":1]', b'"\n"', b'"\\x"', b'"\\u12"', b'"\\ud800"', b'"\\udc00"', b'"\\ud800\\u0041"',
    b'"\xc0\x80"', b'"\xed\xa0\x80"', b'"\xf4\x90\x80\x80"', b'"\xff"', b"\xef\xbb\xbf{}", b"1 2", b"[1]//", b"1\0",
]


def random_value(rng, depth):
    kind = rng.randrange(8 if depth else 5)
    if kind == 0:
        return rng.choice([None, True, False])
    if kind == 1:
        return rng.randrange(-(10**rng.randrange(1, 40)), 10**20)
    if kind == 2:
        return rng.uniform(-1e6, 1e6) * 10.0 ** rng.randrange(-200, 200)
    if kind < 5:
        return "".join(rng.choice(["a", '"', "\\", "/", "\n", "\x00", "é", "€", "😀", "\ufeff", "\x7f"]) for _ in range(rng.randrange(8)))
    if kind < 7:
        return [random_value(rng, depth - 1) for _ in range(rng.randrange(5))]
    return {str(random_value(rng, 0)): random_value(rng, depth - 1) for _ in range(rng.randrange(5))}


class LoadsTest(unittest.TestCase):
    def test_values(self):
        self.assertEqual(verified_json.loads('[1, -0, 2.5, 1e2, "a", null, true, false, {}, []]'), [1, 0, 2.5, 100.0, "a", None, True, False, {}, []])
        self.assertIs(type(verified_json.loads("1")), int)
        self.assertIs(type(verified_json.loads("1e0")), float)
        self.assertEqual(verified_json.loads(b'{"a": {"b": [1]}, "\\u0063": "\\ud83d\\ude00"}'), {"a": {"b": [1]}, "c": "😀"})
        self.assertEqual(list(verified_json.loads('{"b":1,"a":2}')), ["b", "a"])

    def test_rejects(self):
        for text in REJECTED:
            with self.subTest(text=text), self.assertRaises(verified_json.Error):
                verified_json.loads(text)

    def test_error(self):
        self.assertTrue(issubclass(verified_json.Error, ValueError))
        self.assertIsNone(verified_json.Error.offset)
        for text, offset, message in [("[1,]", 3, "invalid"), ("[1", 2, "unexpected end"), ('["é",]', 6, "invalid")]:
            with self.subTest(text=text), self.assertRaisesRegex(verified_json.Error, message) as caught:
                verified_json.loads(text)
            self.assertEqual(caught.exception.offset, offset)

    def test_duplicate_keys(self):
        for text, offset in [('{"a":1,"a":2}', 7), ('{"a":1,"\\u0061":2}', 7), ('[{"x":{"k":1,"j":2,"k":[]}}]', 19), ('{"":0,"":0}', 6)]:
            with self.subTest(text=text), self.assertRaisesRegex(verified_json.Error, "duplicate") as caught:
                verified_json.loads(text)
            self.assertEqual(caught.exception.offset, offset)
        self.assertEqual(verified_json.loads('[{"a":1},{"a":2}]'), [{"a": 1}, {"a": 2}])

    def test_numbers(self):
        self.assertEqual(verified_json.loads("123456789012345678901234567890"), 123456789012345678901234567890)
        self.assertEqual(verified_json.loads("1e-999"), 0.0)
        self.assertEqual(verified_json.loads("-1.0"), -1.0)  # also what CPython's converter returns for an error
        for text in ["1e999", "-1e999", "[1, 1e400]"]:
            with self.subTest(text=text), self.assertRaisesRegex(verified_json.Error, "out of range"):
                verified_json.loads(text)
        with self.assertRaisesRegex(verified_json.Error, "too many digits"):
            verified_json.loads("9" * (sys.get_int_max_str_digits() + 1))
        seen = []
        verified_json.loads("[1, 2.50, -3e4]", parse_int=lambda s: seen.append(("int", s)), parse_float=lambda s: seen.append(("float", s)))
        self.assertEqual(seen, [("int", "1"), ("float", "2.50"), ("float", "-3e4")])

    def test_input_types(self):
        for data in ["[1]", b"[1]", bytearray(b"[1]"), memoryview(b"[1]"), memoryview(b"x[1]x")[1:4]]:
            self.assertEqual(verified_json.loads(data), [1])
        for data in [None, 1, ["[1]"]]:
            with self.assertRaises(TypeError):
                verified_json.loads(data)
        with self.assertRaises(TypeError):
            verified_json.loads()
        with self.assertRaisesRegex(verified_json.Error, "surrogate"):
            verified_json.loads('"\ud800"')

    # The debug allocator writes to all of what it frees.
    @unittest.skipIf(sys.maxsize < 2**32 or hasattr(sys, "gettotalrefcount") or sys.flags.dev_mode, "needs 2 GB of memory")
    def test_longest_input(self):
        with self.assertRaisesRegex(verified_json.Error, "^input is too large$"):
            verified_json.loads(bytes(2**31 - 1))  # never touched

    def test_releases_the_gil(self):
        data = b'"' + b"\\n" * 5_000_000 + b'"'

        def other_thread_runs():
            ready, go, ran = threading.Event(), threading.Lock(), []
            go.acquire()

            def other():
                ready.set()
                go.acquire()
                ran.append(True)

            thread = threading.Thread(target=other)
            thread.start()
            ready.wait()
            go.release()
            verified_json.loads(data)
            seen = bool(ran)
            thread.join()
            return seen

        # No thread is asked to give way, so the other one only runs if loads lets it.
        interval = sys.getswitchinterval()
        sys.setswitchinterval(1000)
        try:
            self.assertTrue(any(other_thread_runs() for _ in range(100)))
        finally:
            sys.setswitchinterval(interval)

    def test_hook_cannot_change_input(self):
        data = bytearray(b'[1, "abc", "def"]')

        def hook(text):
            data[:] = b"\xff" * len(data)
            return int(text)

        self.assertEqual(verified_json.loads(data, parse_int=hook), [1, "abc", "def"])

    def test_hook_errors_propagate(self):
        def hook(text):
            raise KeyError(text)

        with self.assertRaises(KeyError):
            verified_json.loads('{"a":[{"b":[1]}]}', parse_int=hook)

    def test_matches_json(self):
        rng = random.Random(1)
        for _ in range(3000):
            value = random_value(rng, 5)
            for text in [json.dumps(value), json.dumps(value, ensure_ascii=False), json.dumps(value, indent=1).encode()]:
                self.assertEqual(verified_json.loads(text), json.loads(text))

    def test_nesting(self):
        # About as deep as CPython can free without trouble on every version.
        depth = 100_000
        value = verified_json.loads("[" * depth + "]" * depth)
        for _ in range(depth - 1):
            value = value[0]
        self.assertEqual(value, [])
        for text in ["[" * depth, "[" * depth + "]" * (depth - 1) + "}", '{"a":' * depth + "1" + "}" * (depth - 1) + "]"]:
            with self.assertRaises(verified_json.Error):
                verified_json.loads(text)

    def test_no_leaks(self):
        def work():
            verified_json.loads('[{"a":[1,2.5,"\\n",{}]}]')
            for text in ['[{"a":[1,{"b":2,"b":3}]}]', '[[["x",1e999]]]', "[[[", '"\ud800"']:
                try:
                    verified_json.loads(text)
                except verified_json.Error:
                    pass

        work()
        gc.collect()
        tracemalloc.start()
        before = tracemalloc.get_traced_memory()[0]
        for _ in range(2000):
            work()
        gc.collect()
        grown = tracemalloc.get_traced_memory()[0] - before
        tracemalloc.stop()
        self.assertLess(grown, 20_000)

    def test_fuzz(self):
        # The same documents every time. make fuzz-py goes on from other seeds.
        self.assertTrue(fuzz.run(seed=1, count=2000))

    def test_impl(self):
        self.assertIn(verified_json.impl(), {"aarch64", "x86_64", "armv7", "i686"})


def run(code):
    """Run in a child, because a mistake here would end the process."""
    child = subprocess.run([sys.executable, "-c", textwrap.dedent(code)], capture_output=True, text=True)
    return child.returncode, child.stdout.strip(), child.stderr[-500:]


class LifetimeTest(unittest.TestCase):
    @unittest.skipIf(_testcapi is None, "needs CPython's own test module")
    def test_out_of_memory(self):
        code, out, err = run('''
            import _testcapi, gc, sys, verified_json
            docs = [b"[" * 40 + b"]" * 40, b'{"a":' * 40 + b"1" + b"}" * 40, b'[1,-2.5,"x\\\\n",{"b":[null]}]', b"[1,]", b"1e999",
                    b"9" * 100, bytearray(b"[1]")]
            def attempt(data, first, last):
                """Allocations from the first up to the last fail, or all from the first if that is 0."""
                _testcapi.set_nomemory(first, last)
                try: result = verified_json.loads(data)
                except verified_json.Error as error: result = error
                except MemoryError: return "no memory"
                finally: _testcapi.remove_mem_hooks()
                return repr(result)
            def sweep():
                for data in docs:
                    k, right = 0, attempt(data, 1 << 30, 0)
                    while (result := attempt(data, k, 0)) != right:
                        assert result == "no memory", (data, k, result)
                        # Only this one fails, which a mistake in reporting it does not survive.
                        assert attempt(data, k, k + 1) in (right, "no memory"), (data, k)
                        k += 1
                    assert k > 1
            sweep(); gc.collect(); before = sys.getallocatedblocks()
            for _ in range(20): sweep()
            gc.collect(); assert sys.getallocatedblocks() - before < 20
            print("done")
        ''')
        self.assertEqual((code, out), (0, "done"), err)

    def test_module_is_freed(self):
        code, out, err = run('''
            import gc, sys
            for i in range(6):
                import verified_json
                if i % 2: verified_json.Error.cycle = verified_json  # through the state of the C module
                del verified_json, sys.modules["verified_json"], sys.modules["verified_json._verified_json"]
                gc.collect()
            print(sum(type(o) is type and o.__module__ == "verified_json" for o in gc.get_objects()))
        ''')
        self.assertEqual((code, out), (0, "0"), err)

    def test_hook_outlives_its_dict(self):
        code, out, err = run('''
            import _thread, verified_json
            finished = _thread.allocate_lock(); finished.acquire()
            class Hook:
                def __call__(self, text): kwargs.clear(); return int(text)
            class Text(str):
                def __del__(self): finished.release()
            kwargs = {"parse_int": Hook()}
            _thread.start_new_thread(verified_json.loads, (Text("[" + "1," * 1000 + "1]"),), kwargs)
            assert finished.acquire(timeout=60)
            print("done")
        ''')
        self.assertEqual((code, out), (0, "done"), err)


if __name__ == "__main__":
    unittest.main()
