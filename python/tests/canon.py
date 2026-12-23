"""Prints what this package makes of each document on standard input, in the form compare.py describes."""

import struct
import sys

import verified_json


class Exact(str):
    pass


def canon(data, **hooks):
    try:
        value = verified_json.loads(data, **hooks)
    except verified_json.Error as error:
        return f"!{error.offset} {error}"
    out, todo = [], [value]
    while todo:
        value = todo.pop()
        kind = type(value)
        if kind is bytes:  # Punctuation. loads returns no bytes.
            out.append(value.decode())
        elif kind is list:
            todo.append(b"]")
            for item in reversed(value):
                todo += [b",", item]
            out.append("[")
        elif kind is dict:
            todo.append(b"}")
            for key, item in sorted(((k.encode().hex(), v) for k, v in value.items()), key=lambda pair: pair[0], reverse=True):
                todo += [b",", item, f"{key}:".encode()]
            out.append("{")
        elif kind is str:
            out.append('"' + value.encode().hex())
        elif kind is Exact or kind is int:
            out.append(f"#{value}")
        elif kind is float:
            out.append("=" + struct.pack(">d", value).hex())
        else:
            out.append({None: "n", True: "t", False: "f"}[value])
    return "".join(out)


while header := sys.stdin.buffer.read(4):
    data = sys.stdin.buffer.read(int.from_bytes(header, "little"))
    exact = {"parse_int": Exact, "parse_float": Exact}
    try:
        text = data.decode()
        strings = canon(text, **exact), canon(text)
    except UnicodeDecodeError:
        strings = "-", "-"
    print(canon(data, **exact), strings[0], canon(data), strings[1], sep="\t", flush=True)
