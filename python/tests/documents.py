"""Random documents for the fuzzers: valid ones, damaged ones, and smaller versions of one that failed."""

KEYS = ["", "a", "b", "aa", "ab", "__proto__", "constructor", "toString", "valueOf", "hasOwnProperty", "__defineSetter__", "length",
        "0", "1", "01", "-1", "4294967294", "4294967295", "é", "e\u0301", "€", "😀", "\n", "\0", '"', "\\", "/", "\x7f", "\ufeff",
        "\u2028", "\uffff", "\U0010ffff"]
CHARACTERS = 'az09 "\\/\0\x1f\b\f\n\r\t\x7f\x80éÿ߿ࠀ€\ud7ff\ue000\ufeff\ufffd\uffff😀\U00010000\U0010ffff\u2028'
SHORT = {'"': '\\"', "\\": "\\\\", "/": "\\/", "\b": "\\b", "\f": "\\f", "\n": "\\n", "\r": "\\r", "\t": "\\t"}
NUMBERS = ["0", "-0", "-0.0", "0e0", "-0E-0", "1", "-1", "10", "0.1", "1e5", "1E+0005", "1.50e-3", "9007199254740993", "-9223372036854775809",
           "1.7976931348623157e308", "1.7976931348623158e308", "1e-999", "5e-324", "2.4703282292062327e-324", "2.4703282292062328e-324",
           "2.2250738585072011e-308", "0.1000000000000000055511151231257827", "1" + "0" * 308]
TOO_LARGE = ["1.7976931348623159e308", "1e309", "-1e999", "1" + "0" * 309, "8" * 4300, "8" * 4301]
LAYERS = [("[", "]"), ('{"a":', "}"), ('[0,{"é":0,"b":', '},""]'), ('[{},[],"\\n",', "]")]
DAMAGE = [b"[", b"]", b"{", b"}", b",", b":", b'"', b"\\", b"0", b"-", b".", b"e", b"+", b"x", b" ", b"\n", b"\0", b"\x1f", b"\x7f",
          b"\x80", b"\xc3", b"\xe2\x82", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\xc0\xaf", b"\xf0\x9f\x98", b"\xff", b"\xef\xbb\xbf", b"\xc2\xa0",
          b"\\ud800", b"\\udc00", b"\\ud83d\\u0041", b"\\u12", b"\\x", b"NaN", b"Infinity", b"nul", b"True", b"//", b"'", b'"":', b"01", b"1.", b"1e999",
          b"9" * 4301, b'{"a":1,"\\u0061":2}', b'{"k":{"x":1,"x":2},"k":3}']


class Writer:
    """Writes one document. How it spells things is the same throughout, so that some documents are plain and some are not."""

    def __init__(self, rng):
        self.rng = rng
        self.escapes = rng.choice([0, 0, 0.1, 0.5, 1])
        self.spaces = rng.choice([0, 0, 0, 0.1, 0.5])
        self.repeats = rng.choice([0, 0, 0.02, 0.2])
        self.too_large = rng.choice([0, 0, 0, 0, 0.02, 0.3])
        self.left = rng.choice([3, 10, 40, 200])

    def space(self):
        return "".join(self.rng.choices(" \t\r\n", k=self.rng.randrange(1, 4))) if self.rng.random() < self.spaces else ""

    def spell(self, text):
        out = []
        for c in text:
            if c >= " " and c not in '"\\' and self.rng.random() >= self.escapes:
                out.append(c)
            elif c in SHORT and self.rng.random() < 0.7:
                out.append(SHORT[c])
            else:
                units = c.encode("utf-16-be").hex()
                out += ["\\u" + self.rng.choice([units[i:i + 4], units[i:i + 4].upper()]) for i in range(0, len(units), 4)]
        return '"' + "".join(out) + '"'

    def string(self):
        n = self.rng.choice([0, 1, 1, 3, 8, 30])
        return self.spell(self.rng.choices(CHARACTERS, k=n) if self.rng.random() < 0.7 else "x" * n)

    def number(self):
        rng = self.rng
        if rng.random() < self.too_large:
            return rng.choice(TOO_LARGE)
        if rng.random() < 0.4:
            return rng.choice(NUMBERS)
        text = rng.choice(["", "-"]) + str(rng.randrange(10 ** rng.choice([1, 2, 10, 17, 20, 40])))
        if rng.random() < 0.4:
            text += "." + str(rng.randrange(10 ** rng.choice([1, 3, 17, 25]))).zfill(rng.randrange(1, 9))
        if rng.random() < 0.3:
            text += rng.choice(["e", "E"]) + rng.choice(["", "+", "-"]) + str(rng.randrange(rng.choice([10, 330])))
        return text

    def value(self, depth):
        rng = self.rng
        self.left -= 1
        kind = rng.randrange(4, 14) if depth and self.left > 0 else rng.randrange(7)
        if kind < 5:
            text = self.string() if kind % 2 else self.number()
        elif kind < 7:
            text = rng.choice(["null", "true", "false", "[]", "{}"])
        elif kind < 10:
            text = self.many("[]", [self.value(depth - 1) for _ in range(rng.randrange(6))])
        else:
            keys = []
            for _ in range(rng.randrange(7)):
                key = rng.choice(KEYS) if rng.random() < 0.8 else "".join(rng.choices(CHARACTERS, k=2))
                if keys and rng.random() < self.repeats:
                    keys.append(rng.choice(keys))
                elif key not in keys:
                    keys.append(key)
            text = self.many("{}", [self.space() + self.spell(k) + self.space() + ":" + self.value(depth - 1) for k in keys])
        return self.space() + text + self.space()

    def many(self, brackets, items):
        return brackets[0] + (",".join(items) or self.space()) + brackets[1]

    def large(self):
        """The same thing many times over: deep, wide, long, or with more tape entries than the first tape holds."""
        rng = self.rng
        n = rng.choice([20, 100, 300, 1000, 5000, 20000])
        kind = rng.randrange(7)
        if kind < 2:
            layers = rng.choices(LAYERS, k=rng.randrange(1, 4))
            n = min(n, 5000)
            return "".join(a for a, _ in layers) * n + self.value(2) + "".join(b for _, b in reversed(layers)) * n
        if kind == 2:
            return self.many("[]", [rng.choice(["1", "[]", '""', "{}", "[[0]]"])] * n + [self.value(3)])
        if kind == 3:
            return self.many("{}", [f"{self.spell(str(i))}:{i}" for i in range(n)] + [self.spell(rng.choice(["x", "7"])) + ":" + self.value(3)])
        if kind == 4:
            return self.spell("".join(rng.choices(CHARACTERS, k=20)) * (n // 4))
        if kind == 5:
            return self.many("[]", [self.value(2) for _ in range(min(n, 2000))])
        return self.many("[]", ['"' + "x" * (4 * n) + '"', self.spell("é"), self.value(3)])


def document(rng):
    w = Writer(rng)
    data = (w.large() if rng.random() < 0.02 else w.value(rng.randrange(1, 7))).encode()
    return damage(rng, data) if rng.random() < 0.5 else data


def damage(rng, data):
    for _ in range(rng.choice([1, 1, 1, 2, 4])):
        at = rng.randrange(len(data) + 1)
        end = min(len(data), at + rng.choice([1, 1, 2, 8, 100]))
        kind = rng.randrange(8)
        if kind < 2:
            data = data[:at] + rng.choice(DAMAGE) + data[at:]
        elif kind < 4:
            data = data[:at] + rng.choice(DAMAGE) + data[at + 1:]
        elif kind == 4:
            data = data[:at] + data[end:]
        elif kind == 5:
            data = data[:at] + data[at:end] * 2 + data[end:]
        elif kind == 6:
            data = data[:at]
        else:
            other = rng.randrange(len(data) + 1)
            data = data[:other] + data[at:end] + data[other:]
    return data


def minimize(data, fails, batch=1, tries=20000):
    """Cut pieces out of data until nothing more can go. fails takes a list of candidates and says which of them still fail."""
    before = None
    while before != len(data) and tries > 0:
        before = len(data)
        size = max(1, len(data) // 2)
        while size > 0:
            at, step = 0, size if len(data) > 1000 else 1
            while at < len(data) and tries > 0:
                starts = range(at, len(data), step)[:batch]
                candidates = [data[:i] + data[i + size:] for i in starts]
                tries -= len(candidates)
                hit = next((i for i, failed in enumerate(fails(candidates)) if failed), None)
                if hit is None:
                    at = starts[-1] + step
                else:
                    at, data = starts[hit], candidates[hit]
            size = max(8, size // 2) if size > 8 else size - 1
    return data
