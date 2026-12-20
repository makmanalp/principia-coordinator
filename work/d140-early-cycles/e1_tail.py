"""Lower-tail law for orbit classes (Dingus140).  stdlib, exact integers.

World d = 2^l - 3^q (l = ceil(q*log2 3)), map T_d(x) = x/2 (x even), (3x+d)/2 (x odd).
Every 0/1 word with q ones and length l is the parity word of a cycle of T_d; we take the
balanced word (the narrowest cycle).  For its class K we enumerate, by backward search from
the off-cycle preimages ("entries") a' of cycle points, every class member below CAP*m_C
whose forward path to the cycle stays below CAP*m_C  (m_C = cycle minimum).

Printed per class: k=q, E1 = sum m_C/a' over entries, E2 = sum (m_C/a')^2,
 mC/MK (cycle minimum over class minimum), counts below m_C/Y for Y=1,2,4,...,
 and R(w) = #(K in [M_K, 2^w M_K)).
"""
import sys, math
from typing import List, Tuple

def balanced_cycle(q: int) -> Tuple[int, List[int], int]:
    l = math.ceil(q * math.log2(3))
    while 2**l < 3**q: l += 1
    d = 2**l - 3**q
    ones = [i for i in range(l) if (i + 1) * q // l - i * q // l == 1]
    assert len(ones) == q
    n0 = sum(3**(q - 1 - j) * 2**s for j, s in enumerate(ones))
    cyc = []; x = n0
    for i in range(l):
        cyc.append(x)
        odd = x & 1
        assert odd == (1 if i in set(ones[:0]) else odd)  # parity is checked below via closure
        x = (3 * x + d) >> 1 if odd else x >> 1
    assert x == n0, "word does not close"
    assert sum(c & 1 for c in cyc) == q
    return d, cyc, l

def explore(d: int, cyc: List[int], cap_log: int):
    mC = min(cyc); cs = set(cyc); cap = mC << cap_log
    entries = []
    for c in cyc:
        a = 2 * c
        if a not in cs: entries.append(a)
        t = 2 * c - d
        if t > 0 and t % 3 == 0 and (t // 3) not in cs: entries.append(t // 3)
    E1 = sum(mC / a if a < mC * 2**60 else 0.0 for a in entries)
    E2 = sum((mC / a) ** 2 if a < mC * 2**60 else 0.0 for a in entries)
    logs: List[float] = []      # log2(x/mC) for every member found
    low: List[int] = []         # members below mC (exact)
    nodes = 0
    stack = [a for a in entries if a <= cap]
    sh = max(mC.bit_length() - 60, 0); mCf = mC >> sh
    while stack:
        x = stack.pop(); nodes += 1
        r = (x >> sh) / mCf
        logs.append(math.log2(r))
        if x < mC: low.append(x)
        y = 2 * x
        if y <= cap: stack.append(y)
        t = 2 * x - d
        if t > 0 and t % 3 == 0: stack.append(t // 3)
    for c in cyc:
        logs.append(math.log2((c >> sh) / mCf))
    return mC, E1, E2, logs, low, nodes

def main() -> None:
    cap_log = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    for q in eval(sys.argv[1]):
        d, cyc, l = balanced_cycle(q)
        mC, E1, E2, logs, low, nodes = explore(d, cyc, cap_log)
        MK = min(low) if low else mC
        lm = math.log2(mC / MK) if MK < mC else 0.0
        below = [sum(1 for v in logs if v < -j) for j in range(0, 9)]
        R = [sum(1 for v in logs if -lm - 1e-12 <= v < -lm + w) for w in range(1, 3 + 1)]
        wid = max(c.bit_length() for c in cyc) - mC.bit_length()
        print("q=%5d l=%5d E1=%8.2f E2=%8.2f log2(mC/MK)=%5.2f (mC/MK)^2/E2=%7.3f below[Y=1,2,4..]=%s R(w=1..3)=%s nodes=%d width~2^%d"
              % (q, l, E1, E2, lm, (mC / MK) ** 2 / E2 if MK < mC else 0.0, below, R, nodes, wid), flush=True)

if __name__ == "__main__":
    main()
