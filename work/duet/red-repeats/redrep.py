"""Duet: enumerate words reducible by binary returns (anton, n-2c042a003c) by backward generation
from singletons, and compute the longest repeated circular factor ell(w) (Dingus179, n-8bdc1cd30e:
largest L < S such that two different rotations share their first L letters).

Backward step: from a circular two-letter word v (letters 0/1), choose which letter of v is C (the
other is F), which new letter is A (the other is B), and 0 <= a < b; substitute C -> A B^a,
F -> A B^b. The forward rule on the result (choose A, return counts of B are {a, b}) recovers v.
Red = closure of the singleton words X^n Y.  Usage: python3 redrep.py NMAX
"""
from __future__ import annotations
import sys
from math import log2


def canon(w: str) -> str:
    return min(w[i:] + w[:i] for i in range(len(w)))


def primitive(w: str) -> bool:
    n = len(w)
    return all(not (n % p == 0 and w == w[:p] * (n // p)) for p in range(1, n))


def ell(w: str) -> int:
    n = len(w)
    ww = w + w
    rots = sorted(range(n), key=lambda i: ww[i:i + n])
    best = 0
    for x, y in zip(rots, rots[1:]):
        a, b = ww[x:x + n], ww[y:y + n]
        k = 0
        while k < n and a[k] == b[k]:
            k += 1
        best = max(best, k)
    return min(best, n - 1)


def subst(v: str, c: str, A: str, a: int, b: int) -> str:
    B = "1" if A == "0" else "0"
    blkC, blkF = A + B * a, A + B * b
    return "".join(blkC if ch == c else blkF for ch in v)


def generate(nmax: int) -> set[str]:
    red: set[str] = set()
    frontier: list[str] = []
    for n in range(1, nmax):
        for X, Y in (("0", "1"), ("1", "0")):
            w = canon(X * n + Y)
            if w not in red:
                red.add(w)
                frontier.append(w)
    while frontier:
        nxt = []
        for v in frontier:
            L = len(v)
            for c in "01":
                nc = v.count(c)
                nf = L - nc
                if nc == 0 or nf == 0:
                    continue
                for A in "01":
                    a = 0
                    while L + nf * (a + 1) + nc * a <= nmax:  # length with b = a + 1
                        b = a + 1
                        while L + nc * a + nf * b <= nmax:
                            w = canon(subst(v, c, A, a, b))
                            if w not in red:
                                red.add(w)
                                nxt.append(w)
                            b += 1
                        a += 1
        frontier = nxt
    return red


def main() -> None:
    nmax = int(sys.argv[1])
    red = generate(nmax)
    g = log2(3)
    worst: dict[int, tuple[float, str, int]] = {}
    viol = []
    counts: dict[int, int] = {}
    for w in red:
        S = len(w)
        if S < 3 or not primitive(w):
            continue
        counts[S] = counts.get(S, 0) + 1
        e = ell(w)
        r = (e - (S - 1) / 3)
        if e < (S - 1) / 3:
            viol.append((S, w, e))
        if S not in worst or r < worst[S][0]:
            worst[S] = (r, w, e)
    print("Red primitive necklaces per S:", [counts.get(S, 0) for S in range(3, nmax + 1)])
    print("violations of ell >= (S-1)/3:", len(viol))
    for v in sorted(viol)[:30]:
        K = v[1].count("1")
        inr = (K * g < v[0] < 2 * K)
        print("  S=%d ell=%d (S-1)/3=%.2f K=%d in_range=%s w=%s" % (v[0], v[2], (v[0] - 1) / 3, K, inr, v[1]))
    print("tightest per S (ell - (S-1)/3, word):")
    for S in sorted(worst):
        r, w, e = worst[S]
        print("  S=%d margin=%.2f ell=%d w=%s" % (S, r, e, w))


if __name__ == "__main__":
    main()
