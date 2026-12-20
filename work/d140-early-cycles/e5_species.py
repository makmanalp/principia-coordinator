"""Scaled species test (Dingus140).  stdlib, exact integers.
World d = 2^L - 3^q, random narrow cycles; constants scaled: B_d(p) = 2^b p - 5d, threshold 2^a p.
Class K is EARLY at (a,b) iff some member x = B_d(p) has 2^a p <= M_K, i.e. x = -5d mod 2^b and
x + 5d <= 2^(b-a) M_K.  Members are enumerated exactly below 2^6 m_C (paths capped there).
Output per (a,b): fraction of classes early, and the prediction mean(1 - exp(-R_odd/2^(b-1))),
R_odd = number of odd members in [M_K, 2^(b-a) M_K).
usage: e5_species.py L q W nsamples
"""
import sys, math, random
from typing import List, Tuple
from e4_conv import word, cycle_of

def members(d: int, cyc: List[int], cap_log: int = 6) -> Tuple[List[Tuple[float, int]], float]:
    mC = min(cyc); cs = set(cyc); cap = mC << cap_log
    sh = max(mC.bit_length() - 60, 0); mCf = mC >> sh
    out: List[Tuple[float, int]] = [(math.log2((c >> sh) / mCf), c & 0xFFFF) for c in cyc]
    stack = []
    for c in cyc:
        a = 2 * c
        if a not in cs and a <= cap: stack.append(a)
        t = 2 * c - d
        if t > 0 and t % 3 == 0 and (t // 3) not in cs: stack.append(t // 3)
    while stack:
        x = stack.pop(); out.append((math.log2((x >> sh) / mCf), x & 0xFFFF))
        y = 2 * x
        if y <= cap: stack.append(y)
        t = 2 * x - d
        if t > 0 and t % 3 == 0: stack.append(t // 3)
    return out, min(v for v, _ in out)

def main() -> None:
    L, q, W, ns = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    pairs = [(a, b) for b in range(4, 15) for a in range(max(1, b - 5), b) if b - 2 * a in (-4, -3, -2, -1, 0, 1)]
    early = {p: 0 for p in pairs}; pred = {p: 0.0 for p in pairs}; lows = []
    for s in range(ns):
        d, cyc = cycle_of(L, q, word(L, q, W, random.Random(5000 + s)))
        mem, lo = members(d, cyc); lows.append(-lo); t5 = (-5 * d) & 0xFFFF
        odd = [(v - lo, r) for v, r in mem if r & 1]
        for (a, b) in pairs:
            w = b - a; mask = (1 << b) - 1
            win = [r for v, r in odd if v < w - 1e-9]
            early[(a, b)] += any((r & mask) == (t5 & mask) for r in win)
            pred[(a, b)] += 1 - math.exp(-len(win) / 2 ** (b - 1))
    lows.sort()
    print("L=%d q=%d W=%.0f classes=%d  median log2(m_C/M_K)=%.2f" % (L, q, W, ns, lows[ns // 2]))
    for (a, b) in pairs:
        print("  a=%2d b=%2d b-2a=%2d  early %.3f   predicted from R_odd %.3f" % (a, b, b - 2 * a, early[(a, b)] / ns, pred[(a, b)] / ns))

if __name__ == "__main__":
    main()
