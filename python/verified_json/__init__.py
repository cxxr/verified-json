"""Strict RFC 8259 JSON backed by a parser verified in Lean.

The proofs cover the instruction models that validate the input and record where
each value is. This extension builds Python objects from that record, and only
after the whole input has been accepted.
"""

from ._verified_json import Error, impl, loads

__all__ = ["Error", "impl", "loads"]
