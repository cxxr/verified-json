# vjson for Python

Python bindings for the verified JSON parser in this repository.

```python
import decimal
import vjson

vjson.loads('[1, 2.5, "a", null, {"b": true}]')  # [1, 2.5, 'a', None, {'b': True}]
vjson.loads(b'"\xc3\xa9"')                       # bytes must be UTF-8
vjson.loads('[1.10]', parse_float=decimal.Decimal)  # exact numbers
vjson.loads('[1,]')                              # raises vjson.Error
vjson.impl()                                     # 'aarch64'
```

`loads` takes a `str` or any bytes-like object. It raises `vjson.Error`, a
subclass of `ValueError`, on

- anything RFC 8259 does not allow, including `NaN` and `Infinity`, which the
  standard `json` module accepts
- malformed UTF-8, a byte order mark and unpaired surrogates
- duplicate keys in an object
- numbers too large for a `float`, and integers with more digits than
  [CPython converts](https://docs.python.org/3/library/stdtypes.html#int-max-str-digits)

The error's `offset` attribute is a byte offset into the UTF-8 input. It is
`None` for a `str` with an unpaired surrogate, which has no UTF-8 form.
`parse_int` and `parse_float` receive the exact text of each number. An error they
raise reaches you as it is.

At 64 KiB and above the extension releases the GIL while it validates.
Building objects needs it. Inputs that could change during the call, such as
`bytearray`, are copied first. The extension requires the GIL.

From the repository root, install with `pip install .` or build in place and
run the tests with `make py-test`.
