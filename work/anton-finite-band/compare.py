"""Cross-check: brute force from the definition (brute.py) against the source decomposition (band.py).

For base point p, depth i, cap L and total depth cap H, compare the sets of trials (a, k, c) that have a witness with
i < h <= H.  The decomposition enumerates sources y with |y| <= YMAX (YMAX chosen generously, see README).
Also reports brute witnesses with h <= i (the decomposition does not see those; at p = 1 there must be none).

usage: python3 compare.py P IMIN IMAX L H YMAX [U] [JSHIFT]
"""

from __future__ import annotations

import sys

from band import odd_steps, trials_at
from brute import member


def decomp_set(p: int, i: int, L: int, H: int, ymax: int, u: int = 1) -> set[tuple[int, int, int]]:
    out: set[tuple[int, int, int]] = set()
    for y in range(-ymax, ymax + 1):
        if y % 2 == 0:
            continue
        for h in trials_at(i, y, L, H - i, p=p, u=u):
            d = h.a << h.k
            out.add((h.a, h.k, h.V0 - d * p))
    return out


def main() -> None:
    p, imin, imax, L, H, ymax = (int(t) for t in sys.argv[1:7])
    u = int(sys.argv[7]) if len(sys.argv) > 7 else 1
    jshift = int(sys.argv[8]) if len(sys.argv) > 8 else 0  # control: decomp depth cap H - i + jshift
    for i in range(imin, imax + 1):
        bs = {(a, k, c) for a, k, c, _ in member(p, i, L, H, i + 1, u)}
        low = member(p, i, L, i, 1, u) if i >= 1 else []
        ds = decomp_set(p, i, L, H + jshift, ymax, u)
        status = "AGREE" if bs == ds else "MISMATCH"
        print(
            f"p={p} u={u} i={i} L={L} H={H}: brute(h>i)={len(bs)} decomp={len(ds)} {status}"
            f" only_brute={sorted(bs - ds)[:4]} only_decomp={sorted(ds - bs)[:4]} brute(h<=i)={len(low)}",
            flush=True,
        )
    _ = odd_steps


if __name__ == "__main__":
    main()
