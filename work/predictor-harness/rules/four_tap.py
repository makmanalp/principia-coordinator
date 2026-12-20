"""erichou's moving four-tap recurrence (n-06a325f652) as a table rule: with forward shift S and
A = 1 + S^(8m) + S^(16m), q = S + A, the residual-free sequence satisfies q p = c, i.e.
p(t + 16m) = c + p(t) + p(t + 1) + p(t + 8m)  (mod 2).
Params: m (default 1), c (default 0), seed = ones | oracle (the first 16m values), edits = comma list of x
to flip afterwards (Eric's E).  One fixed m for the whole table; a per-octave m is a small change."""

from __future__ import annotations

from typing import Any

NAME = "four_tap"


def table(ctx: Any) -> bytearray:
    m = int(ctx.params.get("m", "1"))
    c = int(ctx.params.get("c", "0"))
    w = 16 * m
    p = bytearray(ctx.N)
    p[:w] = (
        ctx.oracle()[:w] if ctx.params.get("seed", "ones") == "oracle" else b"\x01" * w
    )
    for t in range(ctx.N - w):
        p[t + w] = c ^ p[t] ^ p[t + 1] ^ p[t + 8 * m]
    for e in filter(None, ctx.params.get("edits", "").split(",")):
        p[int(e)] ^= 1
    return p
