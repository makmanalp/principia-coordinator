"""Controls for p288 (Pandoro288): genuine cycles of 3x+5 (minima 187, 347) and 3x-1 (17).
Stdlib only.  For each: word, S, K, D, bit-stuck?, reachable chain (explore), slack of (8),
and the exact one-pair test min_{w~XY^n} |c*Delta(X,Y)|' versus |D| (world form D | c*Delta*N,
singleton N = unit), plus the broken variant without c."""
from __future__ import annotations
import math
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from census import explore, returns, p6, RkD

def cycle_word(x: int, q: int) -> str:
    w, y = [], x
    while True:
        if y % 2:
            w.append("1"); y = (3 * y + q) // 2
        else:
            w.append("0"); y //= 2
        if y == x:
            return "".join(w)

def delta(X: str, Y: str, c: int) -> int:
    # world 3x+c: R_{UV} = 3^{k_V} R_U + 2^{s_U} R_V with R_1 = c; Delta scales by c.
    Rx, sx, kx = RkD(X); Ry, sy, ky = RkD(Y)
    return c * (Rx * (2**sy - 3**ky) - Ry * (2**sx - 3**kx))

def min_pair(w: str, c: int) -> int:
    n, best = len(w), None
    for rot in range(n):
        v = w[rot:] + w[:rot]
        for ly in range(1, n):
            Y = v[n - ly:]
            m = 1
            while (m + 1) * ly < n and v[n - (m + 1) * ly: n - m * ly] == Y:
                m += 1
            for nn in range(1, m + 1):
                val = p6(delta(v[: n - nn * ly], Y, c))
                if val and (best is None or val < best):
                    best = val
    return best or 0

for x, q in ((187, 5), (347, 5), (17, -1), (19, 5), (23, 5), (1, 1)):
    w = cycle_word(x, q)
    S, K = len(w), w.count("1"); D = 2**S - 3**K
    red, P, sr = explore(w)
    stuck = all(len(set(returns(w, A))) >= 3 for A in "01")
    slack = (K - S / 2 - 3 * math.log2(S) - 2 * math.log2(2**S / abs(D))) if D > 0 else float("nan")
    m1 = min_pair(w, abs(q)); m0 = min_pair(w, 1)
    print(f"3x{q:+d} min {x}: S={S} K={K} D={D} reducible={red} bitstuck={stuck} P={P:.2f} "
          f"slack(8)={slack:.2f} | min|c*Delta'|={m1} >= |D|: {m1 >= abs(D)} | broken (c dropped) "
          f"min|Delta'|={m0} < |D|: {m0 < abs(D)} (ratio |D|/min={abs(D)/m0:.3f})")
