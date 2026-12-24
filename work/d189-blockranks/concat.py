"""Fiber histogram of a concatenated block (older clock word c1, then newer
c2) without listing its words: a fiber of the long block is a pair (r, s),
r = fiber of the newer part mod 3^l2 and s = (older fiber + carry) mod 3^l1,
and  m(r, s) = sum over newer words w with residue r of cnt1[s - kappa(w)].
Stdlib, exact integers; same file under CPython and PyPy.
usage: pypy3 -I concat.py 5,7 [beta gamma]     (validation: concat.py check)
"""
from __future__ import annotations

import sys
import time

sys.path.insert(0, __file__.rsplit("/", 1)[0] if "/" in __file__ else ".")
import fib4  # noqa: E402


def concat_hist(c1: tuple[int, ...], c2: tuple[int, ...], beta: int, gamma: int) -> list[int]:
    l1, l2 = len(c1), len(c2)
    M1, M2 = 3**l1, 3**l2
    M = M1 * M2
    cnt1, _, _ = fib4.fibers(l1, beta % M1, gamma % M1, want_mass=False, clocks=c1)
    rows2 = [cnt1[p * M1:(p + 1) * M1] * 2 for p in range(M1)]
    h1 = [0] * (max(cnt1) + 1)
    for v in cnt1:
        h1[v] += 1
    tw = 2 ** sum(c1)
    us = fib4.units(l2, clocks=c2)
    half = []
    for grp in (us[: len(us) // 2], us[len(us) // 2:]):
        acc = [(0, 0)]
        for u in grp:
            ul = [(tw * (t[1] - beta * t[0]) % M, tw * (t[2] - gamma * t[0]) % M) for t, _ in u]
            acc = [((p + p2) % M, (q + q2) % M) for p, q in acc for p2, q2 in ul]
        half.append(acc)
    packed = []
    S1 = M1 * M1
    for p, q in half[0]:
        for p2, q2 in half[1]:
            pp = (p + p2) % M
            qq = (q + q2) % M
            packed.append((((pp % M2) * M2 + qq % M2) * S1) + (pp // M2) * M1 + qq // M2)
    packed.sort()
    hist = [0] * 4096
    nsingle = 0
    i = 0
    n = len(packed)
    acc2 = [[0] * M1 for _ in range(M1)]
    while i < n:
        r = packed[i] // S1
        j = i + 1
        while j < n and packed[j] // S1 == r:
            j += 1
        if j == i + 1:
            nsingle += 1
        else:
            for t in range(i, j):
                k = packed[t] % S1
                kp, kq = k // M1, k % M1
                off = M1 - kq
                if t == i:
                    for sp in range(M1):
                        acc2[sp] = rows2[(sp - kp) % M1][off:off + M1]
                else:
                    for sp in range(M1):
                        src = rows2[(sp - kp) % M1]
                        dst = acc2[sp]
                        for sq in range(M1):
                            dst[sq] += src[sq + off]
            for sp in range(M1):
                for v in acc2[sp]:
                    hist[v] += 1
        i = j
    for v, c in enumerate(h1):
        hist[v] += nsingle * c
    top = max(v for v in range(4096) if hist[v])
    return hist[1:top + 1]


def main() -> None:
    if sys.argv[1] == "check":
        for c1, c2, l in (((1, 2), (1, 2, 2), 5), ((1, 2), (1, 2, 1, 2, 2), 7), ((1, 2, 1, 2), (1, 2, 2), 7)):
            for b, g in ((3, 7), (1219, 1560), (2, 5)):
                direct = fib4.hist(fib4.fibers(l, b % 3**l, g % 3**l, want_mass=False)[0])
                got = concat_hist(c1, c2, b, g)
                print(f"split {c1}+{c2} offsets (1,{b},{g}): concat == direct: {got == direct}")
        return
    l1, l2 = (int(x) for x in sys.argv[1].split(","))
    b, g = (int(x) for x in sys.argv[2:4]) if len(sys.argv) > 3 else (3, 7)
    t0 = time.time()
    hs = concat_hist(fib4.CLOCKS[l1], fib4.CLOCKS[l2], b, g)
    print(f"blocks {l1}+{l2} offsets (1,{b},{g}): words={sum(s * c for s, c in enumerate(hs, 1))} fibers={sum(hs)}")
    print(f"N_s = {hs}")
    for al in (0.375, 0.4, 0.42):
        print(f"  alpha={al}: alpha*log3 Z = {al * fib4.log3Z(hs, al):.6f}")
    print(f"  [{time.time() - t0:.0f}s]", flush=True)


if __name__ == "__main__":
    main()
