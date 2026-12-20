"""Planted wrong rule: f flipped on perfect squares, so errors below X are exactly floor(sqrt(X - 1)) and the
fitted exponent is about 1/2.  Checks that the error counter has teeth."""

from __future__ import annotations

from math import isqrt
from typing import Any

NAME = "planted_squares"


def table(ctx: Any) -> bytearray:
    t = bytearray(ctx.oracle())
    for i in range(1, isqrt(ctx.N - 1) + 1):
        t[i * i] ^= 1
    return t
