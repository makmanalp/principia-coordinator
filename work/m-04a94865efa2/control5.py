"""5x+1 control for the cheaper-partner test (orbit of 7), and a 3x+1 reference on a random escaping-looking orbit.

Model: take the actual orbit y_0 = start, y_{t+1} = (q y_t + 1)/2^{d_t} for T odd steps, and posit (as a forward-only
model would) that y_t is the least unit of its phase, prices measured against its own digits d_t.  Search the
inverse tree of y_T with price cap Hcap for units of negative price (undetected cheaper partners), and classify
the step at the last negative date: a price-p point y' at phase t+1 whose least admissible preimage exponent
e_min(y') satisfies p + e_min - d_t < 0 (the generic mechanism; for q=3 it is svenullrich's mod-9 parent test).
Also reports log2(y_t / n_t) with n_t the least unit found at phase t (an upper bound on the true minimum),
and the phases certified exact in the tree of y_T (suffix excess of the orbit <= Hcap + 1 relative to e >= 1).

Usage: python3 -I control5.py <q> <start> <T> <Hcap>
"""

from __future__ import annotations

import math
import sys
from collections import Counter


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def preimages(y: int, q: int, emax: int) -> list[tuple[int, int]]:
    out = []
    for e in range(1, emax + 1):
        a = (y << e) - 1
        if a % q == 0:
            out.append((e, a // q))
    return out


def main() -> None:
    q, start, T, Hcap = (int(a) for a in sys.argv[1:5])
    ys, ds = [start], []
    for _ in range(T):
        a = q * ys[-1] + 1
        e = v2(a)
        ds.append(e)
        ys.append(a >> e)
    level = {ys[T]: 0}
    best: dict[int, tuple[int, int]] = {}
    cheap = []
    mech: Counter[str] = Counter()
    sizes = []
    for t in range(T - 1, -1, -1):
        nxt: dict[int, int] = {}
        for y, p in level.items():
            if y % q == 0:
                continue
            for e, x in preimages(y, q, Hcap + ds[t] - p):
                pp = p + e - ds[t]
                if pp <= Hcap:
                    nxt[x] = pp
                    if pp < 0 <= p and x % q:
                        emin = min(ee for ee, _ in preimages(y, q, 8))
                        mech[f"p(y')={p} d={ds[t]} e={e} e_min={emin}"] += 1
        assert nxt.get(ys[t]) == 0
        units = [(p, x) for x, p in nxt.items() if x % q]
        pm = min(p for p, _ in units)
        xm = min(x for p, x in units if p == pm)
        best[t] = (pm, xm)
        cheap += [(t, p) for p, x in units if p < 0]
        sizes.append(len(nxt))
        level = nxt
    E = [0] * (T + 1)
    for t in range(T - 1, -1, -1):
        E[t] = E[t + 1] + ds[t] - 1
    cert = [t for t in range(T) if E[t] <= Hcap + 1]
    print(f"q={q} start={start} T={T} Hcap={Hcap}: digit density {sum(ds) / T:.3f} (log2 q = {math.log2(q):.3f}); "
          f"nodes max/phase {max(sizes)}")
    print(f"  certified exact phases in tree of y_T: {min(cert) if cert else '-'}..{T - 1}")
    print(f"  cheaper units: {len(cheap)}; phases with one: {len({t for t, _ in cheap})} of {T}; "
          f"latest {sorted({t for t, _ in cheap})[::-1][:8]}")
    print("  step into negative price (all such steps):")
    for k, c in mech.most_common(8):
        print(f"    {c:6d}  {k}")
    print("  t: price of least found unit, log2(y_t/n_t)  (every 10th phase)")
    print("   " + "; ".join(f"{t}: {best[t][0]}, {math.log2(ys[t] / best[t][1]):.2f}" for t in range(0, T, max(1, T // 10))))


if __name__ == "__main__":
    main()
