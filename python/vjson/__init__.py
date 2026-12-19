"""Strict RFC 8259 JSON backed by a parser verified in Lean.

The proofs cover the machine code that validates the input and records where
each value is. This extension builds Python objects from that record, and only
after the whole input has been accepted.
"""

from ._vjson import Error, impl, loads

__all__ = ["Error", "impl", "loads"]
