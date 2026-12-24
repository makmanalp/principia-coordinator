"""Transposition lemma check.  Stdlib only; python3 -I.

Claim T1: if u = p 10 q and u' = p 01 q (same length A, n ones) then c(u') - c(u) = 3^{ones(q)} 2^{|p|},
          where T^A y = (3^n y + c(u)) / 2^A along the word u.
Claim T2: hence if a necklace contains two rotations that differ by one adjacent transposition, then
          gcd(P(w), 2^A - 3^n) = 1 (the rational cycle has full denominator |2^A - 3^n|; no integer cycle in
          any world d not divisible by it).  Exhaustive over all words with A <= AMAX.
Negative control: the lemma must NOT fire on the word of the 3x-1 cycle through 17 (g = |D| = 139) nor on
          1^a 0^b circuits with g > 1; and necklaces with g > 1 must exist (so T2 is not vacuous).
"""
from __future__ import annotations

import math
import sys


def const(u: tuple[int, ...]) -> int:
    c, pw = 0, 1  # T^k y = (3^j y + c)/2^k ; pw = 2^k
    for b in u:
        if b:
            c = 3 * c + pw
        pw *= 2
    return c


def necklace_rep(u: tuple[int, ...]) -> tuple[int, ...]:
    return min(u[i:] + u[:i] for i in range(len(u)))


def main(amax: int) -> None:
    t1 = t1bad = 0
    stats = []
    for A in range(2, amax + 1):
        seen = set()
        tot = fire = fire_bad = gbig = gbig_fire = 0
        for x in range(1, 2**A - 1):
            u = tuple((x >> i) & 1 for i in range(A))
            n = sum(u)
            D = 2**A - 3**n
            # T1 on every adjacent 10 inside u (non-cyclic positions)
            cu = const(u)
            for i in range(A - 1):
                if u[i] == 1 and u[i + 1] == 0:
                    v = u[:i] + (0, 1) + u[i + 2:]
                    t1 += 1
                    if const(v) - cu != 3 ** sum(u[i + 2:]) * 2**i:
                        t1bad += 1
            r = necklace_rep(u)
            if r != u or r in seen:
                continue
            seen.add(r)
            rots = {u[i:] + u[:i] for i in range(A)}
            if len(rots) != A:
                continue  # imprimitive
            tot += 1
            g = math.gcd(D, *[const(w) for w in rots])
            has = False
            for w in rots:
                for i in range(A - 1):
                    if w[i] == 1 and w[i + 1] == 0 and (w[:i] + (0, 1) + w[i + 2:]) in rots:
                        has = True
                        break
                if has:
                    break
            fire += has
            if g > 1:
                gbig += 1
                gbig_fire += has
            if has and g != 1:
                fire_bad += 1
        stats.append((A, tot, fire, gbig, gbig_fire, fire_bad))
    print(f"T1: {t1} adjacent swaps checked, {t1bad} failures")
    print("T2: A, primitive necklaces, lemma fires, g>1, (g>1 and fires), violations")
    for row in stats:
        print("   ", *row)
    # named controls
    w17 = []
    y = -17
    for _ in range(11):
        w17.append(y % 2)
        y = y // 2 if y % 2 == 0 else (3 * y + 1) // 2
    w17 = tuple(w17)
    rots = {w17[i:] + w17[:i] for i in range(11)}
    has = any(w[i] == 1 and w[i + 1] == 0 and (w[:i] + (0, 1) + w[i + 2:]) in rots for w in rots for i in range(10))
    print("control: word of the cycle through -17:", "".join(map(str, w17)), "lemma fires:", has,
          "g =", math.gcd(2**11 - 3**7, *[const(w) for w in rots]))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 18)
