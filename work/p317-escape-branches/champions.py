"""Exhaustive first-contact census of all y <= Y against the orbit of m (3x+1, stdlib only).

Every y <= Y (y not on the orbit) is labelled with its first contact (d, i): T^d y = X_i, T^{d-1} y
off the orbit.  Since m's orbit reaches 1 (checked), every y gets a label (verified y <= Y).
Champion of a pair = the visitor with the largest M_d(y) = 3^{J_d(y)}/2^d (ties: smallest y).
Gain g = M_d(y)/M_i(m).  Prints per stretch: pairs hit, champions, fresh champions (not of the form
2^e q_i), and N(eps); checks N(eps) <= #{y <= K_i(m)/eps} with K_i(m) = X_i/M_i(m) (exact bound).
Run: python3 -I champions.py <m> <log2 Y> <B>
"""

from __future__ import annotations

import math
import sys
from fractions import Fraction


def main() -> None:
    m, ly, B = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    Y = 2**ly
    xs = [m]
    while xs[-1] != 1:
        x = xs[-1]
        xs.append(x // 2 if x % 2 == 0 else (3 * x + 1) // 2)
    n = len(xs) - 1
    pos = {x: i for i, x in enumerate(xs)}
    J = [0]
    for x in xs[:-1]:
        J.append(J[-1] + x % 2)
    # memo: value -> (i, d, j) first contact index, clock, odd count
    memo: dict[int, tuple[int, int, int]] = {}
    best: dict[tuple[int, int], tuple[Fraction, int]] = {}
    for y in range(1, Y + 1):
        if y in pos:
            continue
        path = []
        x = y
        while x not in pos and x not in memo:
            path.append(x)
            x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
        if x in pos:
            i, d, j = pos[x], 0, 0
        else:
            i, d, j = memo[x]
        for z in reversed(path):
            d += 1
            j += z % 2
            memo[z] = (i, d, j)
        i, d, j = memo[y]
        if i == 0:
            continue  # y in P(m): before the ray, not a pair
        md = Fraction(3**j, 2**d)
        key = (d, i)
        if key not in best or md > best[key][0]:
            best[key] = (md, y)
    lgM = [J[i] * math.log(3) - i * math.log(2) for i in range(n + 1)]
    q = {}
    for i in range(1, n + 1):
        if xs[i - 1] % 2:
            q[i] = 2 * xs[i]
        elif (2 * xs[i] - 1) % 3 == 0:
            q[i] = (2 * xs[i] - 1) // 3
    print(f"m={m} orbit length {n}, Y=2^{ly}, pairs hit {len(best)}, labelled {len(memo)}")
    print("stretch  log2X range   |I|  pairs  fresh  N(1e-1) N(1e-2) N(1e-3)  max log10 g")
    tot = {e: 0 for e in (1, 2, 3)}
    for s in range(1, n + 1, B):
        idx = set(range(s, min(s + B, n + 1)))
        ps = [(k, v) for k, v in best.items() if k[1] in idx]
        fresh = 0
        cnt = {1: 0, 2: 0, 3: 0}
        mg = -1e9
        for (d, i), (md, y) in ps:
            qi = q.get(i)
            if qi is None or not (y % qi == 0 and (y // qi) & (y // qi - 1) == 0):
                fresh += 1
            lg = math.log(md) - lgM[i]
            mg = max(mg, lg / math.log(10))
            for e in cnt:
                if lg >= -e * math.log(10):
                    cnt[e] += 1
        for e in cnt:
            tot[e] += cnt[e]
        lx = [math.log2(xs[i]) for i in idx]
        print(
            f"{s:4d}-{max(idx):<4d} {min(lx):5.1f}-{max(lx):5.1f}  {len(idx & set(q)):3d}  {len(ps):5d}  {fresh:5d}  "
            f"{cnt[1]:6d}  {cnt[2]:6d}  {cnt[3]:6d}   {mg:8.2f}"
        )
    Kmax = max(Fraction(xs[i]) / Fraction(3 ** J[i], 2**i) for i in range(n + 1))
    for e in tot:
        print(
            f"N(1e-{e}) = {tot[e]}  <=  K(m)/eps = {float(Kmax) * 10**e:.4g}  (bound needs Y >= that: {float(Kmax) * 10**e <= Y})"
        )


if __name__ == "__main__":
    main()
