# verified-json for Python

Strict JSON for CPython, with a parser in assembly that is proven correct in Lean.

```sh
pip install verified-json
```

Import it as `verified_json`. The package called `vjson` on PyPI is a different one.

```python
import decimal
import verified_json

verified_json.loads('[1, 2.5, "a", null, {"b": true}]')     # [1, 2.5, 'a', None, {'b': True}]
verified_json.loads(b'"\xc3\xa9"')                          # bytes must be UTF-8
verified_json.loads('[1.10]', parse_float=decimal.Decimal)  # exact numbers
verified_json.loads('[1,]')                                 # raises verified_json.Error
verified_json.impl()                                        # 'aarch64'
```

`loads` takes a `str` or any bytes-like object. It raises `verified_json.Error`, a
subclass of `ValueError`, on

- anything RFC 8259 does not allow, including `NaN` and `Infinity`, which the
  standard `json` module accepts
- malformed UTF-8, a byte order mark and unpaired surrogates
- duplicate keys in an object
- numbers too large for a `float`, and integers with more digits than
  [CPython converts](https://docs.python.org/3/library/stdtypes.html#int-max-str-digits)
- more than 2,147,483,646 bytes of UTF-8

The error's `offset` attribute is a byte offset into the UTF-8 input. It is
`None` for input that is too large and for a `str` with a surrogate in it, which
has no UTF-8 form.
`parse_int` and `parse_float` receive the exact text of each number. An error they
raise reaches you as it is.

Nesting has no limit. Comparing, printing or serializing a value nested thousands
of levels deep raises `RecursionError`, or crashes Python in a thread with a small
stack, such as the default one on Alpine with Python 3.12 and 3.13.

A call can need about 80 bytes of memory for each byte of input, for example for
deeply nested lists. Limit the size of input you don't trust.

At 64 KiB and above the extension releases the GIL while it validates.
Building objects needs it. Inputs that could change during the call, such as
`bytearray`, are copied first. The extension requires the GIL.

It needs CPython 3.10 or later. There are wheels for Linux and macOS on x86-64 and
ARM64, and for Windows on x86-64. Elsewhere, pip needs a C compiler. From the root of
[the repository](https://github.com/cxxr/verified-json), install with `pip install .`
or build in place and run the tests with `make py-test`.
