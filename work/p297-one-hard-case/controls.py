"""Cheap controls for the one-hard-case catalogue (Pandoro297, 22 Dec 2026). Stdlib only.

C1  cycle core: for every primitive necklace w (both letters, S <= SMAX), the least d >= 1 with w a cycle
    word of 3x+d is d_min = |D|/gcd(D, R_w), D = 2^S - 3^K (Lagarias 1990). Count words with d_min = 1
    split by sign of D: integrality alone leaves the negative 3x+1 cycles; positivity (D > 0) is a second key.
C2  pair-step core: in worlds 3x+d (d = 1, -1, 5), count callers b = 1 mod 9, b <= N, where
    reach1(b) != reach1(9b - d) (the world-d image of Q(P,b) with P = reaches 1). Nonzero in d = -1, +5 means
    any argument that transfers verbatim to those worlds cannot prove Q.
C3  divergence core: planted map T'' = T except 3^j -> 3^(j+1) for j >= J (CONTROLS row 4). Its divergent
    set D'' (orbits hitting 3^J, 3^(J+1), ...) is {2^a 3^j}, density 0, so "late exceedance has density 0"
    holds while a divergent orbit exists: the equivalence Late-density-0 <=> noDivergentOrbit needs a
    divergent point prime to 3 (Mazur's positive predecessor density), which 3x+1 supplies and T'' does not.
Broken input: C1 with d mutated to 5 must make the 3x+5 cycle words 187, 347 integral (d_min | 5).
"""

from __future__ import annotations

import sys
from math import gcd


def necklaces(s: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []
    for m in range(1, 2**s - 1):
        w = tuple((m >> i) & 1 for i in range(s))
        rots = [w[i:] + w[:i] for i in range(s)]
        if w == min(rots) and len(set(rots)) == s:
            out.append(w)
    return out


def r_of(w: tuple[int, ...]) -> int:
    """x after reading w from x: (3^K x + d R)/2^S. Returns R (reading letters left to right)."""
    r = 0
    for i, c in enumerate(w):
        if c:
            ones_after = sum(w[i + 1 :])
            r += 3**ones_after * 2**i
    return r


def c1(smax: int) -> None:
    pos1 = neg1 = total = 0
    small: list[str] = []
    for s in range(2, smax + 1):
        for w in necklaces(s):
            k = sum(w)
            d = 2**s - 3**k
            total += 1
            best = None
            for i in range(s):
                rw = w[i:] + w[:i]
                dm = abs(d) // gcd(d, r_of(rw))
                best = dm if best is None else min(best, dm)
            if best == 1:
                if d > 0:
                    pos1 += 1
                else:
                    neg1 += 1
                if len(small) < 8:
                    small.append("".join(map(str, w)) + f"(D={d})")
    print(
        f"C1 words={total} S<={smax}: d_min=1 with D>0: {pos1}, with D<0: {neg1}; examples {small}"
    )


def reach1(n: int, d: int, cap: int = 4000) -> bool | None:
    """True if the orbit hits 1, False if it closes a cycle avoiding 1 (or leaves the positives), None at cap."""
    seen: set[int] = set()
    while n != 1 and len(seen) < cap:
        if n in seen or n <= 0:
            return False
        seen.add(n)
        n = n // 2 if n % 2 == 0 else (3 * n + d) // 2
    return True if n == 1 else None


def c2(nmax: int) -> None:
    for d in (1, -1, 5):
        bad = tot = unk = 0
        first: list[int] = []
        for b in range(1, nmax + 1, 9):
            if d == 5 and b % 5 == 0:
                continue
            p, q = reach1(b, d), reach1(9 * b - d, d)
            if p is None or q is None:
                unk += 1
                continue
            tot += 1
            if p != q:
                bad += 1
                if len(first) < 4:
                    first.append(b)
        print(
            f"C2 world 3x{d:+d}: callers {tot}, Q fails at {bad} ({bad / tot:.4f}), undecided {unk}, first {first}"
        )


def c3(nmax: int, j0: int = 4) -> None:
    targets = {3**j for j in range(j0, 60)}
    hit = []
    for n in range(1, nmax + 1):
        x, steps = n, 0
        while x != 1 and steps < 3000:
            if x in targets:
                hit.append(n)
                break
            x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
            steps += 1
    pure = all(
        m // (m & -m) in targets or (m // (m & -m)) in {3**j for j in range(j0, 60)}
        for m in hit
    )
    print(
        f"C3 planted J={j0}, n<={nmax}: starts entering the planted ray {len(hit)} (density {len(hit) / nmax:.2e}); "
        f"all of form 2^a*3^j: {pure}; first {hit[:6]}"
    )


def broken() -> None:
    for x0 in (187, 347):
        w, x = [], x0
        while True:
            w.append(x % 2)
            x = x // 2 if x % 2 == 0 else (3 * x + 5) // 2
            if x == x0:
                break
        t = tuple(w)
        s, k = len(t), sum(t)
        d = 2**s - 3**k
        rr = r_of(t)
        dm = abs(d) // gcd(d, rr)
        ok = (5 * rr) % d == 0 and 5 * rr // d == x0
        print(
            f"broken input (d=5): cycle {x0}: S={s} K={k} d_min={dm}, x*=5R/D={5 * rr // d if ok else 'n/a'} -> integral {ok}"
        )


if __name__ == "__main__":
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    c1(smax)
    c2(int(sys.argv[2]) if len(sys.argv) > 2 else 200000)
    c3(int(sys.argv[3]) if len(sys.argv) > 3 else 200000)
    broken()
