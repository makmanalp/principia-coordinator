"""Size of the family excluded by n-2c042a003c (binary-return reducible cycle words).  Pandoro268, 21 Dec 2026.

Stdlib only, exact integers.  Written from the statement of section 1 of n-2c042a003c (the reduction process),
not from anton's verifier.

Definitions (n-2c042a003c section 1).  A circular word over two letters *reduces* if some sequence of steps
reaches a word in which one letter occurs exactly once.  A step: choose a letter A (B = the other); the numbers
of B's strictly between successive A's (circularly, zeros included) must take exactly two values a < b; then
AB^a, AB^b become the two new letters.

Two independent computations of the reducible primitive necklaces of length S, compared for S <= FWD_MAX:
  forward   FKM enumeration of all binary Lyndon words (Duval/FKM), forward reduction test (all choices);
  backward  generation: reducible = singleton words  U  images sigma(u) of reducible u (both letters present)
            under  u0 -> A B^a,  u1 -> A B^b  (a != b >= 0, A in {0,1}); canonical rotation dedupes.
The backward generator is what makes S <= 40 cheap: the family is tiny, so the necklace total comes from
the Lyndon-count formula  L(n, k) = (1/n) sum_{d | gcd(n,k)} mu(d) C(n/d, k/d).

Also: the all-d=1 sub-family (every step with b = a + 1), compared with Christoffel classes (one per coprime
(S, K)), and the odd-gap {1,2} family (binary words with no two adjacent 0's, circularly).

Run:  python3 -I reduce.py [SMAX] [FWD_MAX]      (defaults 40, 22); writes out_counts.txt next to this file.
"""

from __future__ import annotations

import os
import sys
from math import comb, gcd


def canon(w: str) -> str:
    """Least rotation."""
    return min(w[i:] + w[:i] for i in range(len(w)))


def is_primitive(w: str) -> bool:
    return (w + w).find(w, 1) == len(w)


def returns(w: str, A: str) -> list[int]:
    n = len(w)
    pos = [i for i, c in enumerate(w) if c == A]
    return [(pos[(j + 1) % len(pos)] - p - 1) % n for j, p in enumerate(pos)]


def step(w: str, A: str) -> str | None:
    """One reduction step choosing letter A; None if the return counts do not take exactly two values.
    The new word is over '0' (= A B^a, shorter) and '1' (= A B^b)."""
    r = returns(w, A)
    vals = sorted(set(r))
    if len(vals) != 2:
        return None
    a = vals[0]
    return "".join("0" if x == a else "1" for x in r)


def reduces(w: str, memo: dict[str, bool]) -> bool:
    """Forward test: some choice sequence reaches a singleton.  w primitive, both letters present."""
    c = canon(w)
    if c in memo:
        return memo[c]
    n1 = w.count("1")
    n0 = len(w) - n1
    if n0 == 1 or n1 == 1:
        memo[c] = True
        return True
    ok = False
    for A in "01":
        u = step(w, A)
        if u is not None and reduces(u, memo):
            ok = True
            break
    memo[c] = ok
    return ok


def lyndon_words(n: int):
    """FKM algorithm: all binary Lyndon words of length n."""
    a = [0] * (n + 1)
    t = 1
    p = 1
    # iterative FKM (Ruskey): generate prenecklaces, keep those with p == n
    a = [0] * (n + 1)
    while True:
        if n % p == 0 and p == n:
            yield "".join(map(str, a[1 : n + 1]))
        # next prenecklace
        t = n
        while t > 0 and a[t] == 1:
            t -= 1
        if t == 0:
            return
        a[t] += 1
        for i in range(t + 1, n + 1):
            a[i] = a[i - t]
        p = t


def mobius(n: int) -> int:
    res, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            res = -res
        p += 1
    return -res if m > 1 else res


def lyndon_count(n: int, k: int) -> int:
    g = gcd(n, k)
    tot = sum(mobius(d) * comb(n // d, k // d) for d in range(1, g + 1) if g % d == 0)
    assert tot % n == 0
    return tot // n


def in_range(S: int, K: int) -> bool:
    """3^K < 2^S < 4^K (necessary for an extra positive 3x+1 cycle)."""
    return 3**K < 2**S < 4**K


def generate(smax: int, consecutive_only: bool = False) -> dict[int, set[str]]:
    """Backward generation of reducible primitive necklaces (canonical forms) of each length <= smax.
    consecutive_only: every step has b = a + 1 (the all-d=1 sub-family)."""
    R: dict[int, set[str]] = {n: set() for n in range(2, smax + 1)}
    for n in range(2, smax + 1):
        R[n].add(canon("0" + "1" * (n - 1)))
        R[n].add(canon("1" + "0" * (n - 1)))
    for m in range(2, smax + 1):
        for u in list(R[m]):
            n1 = u.count("1")
            n0 = m - n1
            for A, B in (("0", "1"), ("1", "0")):
                for a in range(0, smax):
                    if n0 * (1 + a) + n1 > smax:
                        break
                    for b in range(0, smax):
                        if b == a:
                            continue
                        if consecutive_only and abs(b - a) != 1:
                            continue
                        L = n0 * (1 + a) + n1 * (1 + b)
                        if L > smax:
                            break
                        w = "".join(A + B * (a if ch == "0" else b) for ch in u)
                        R[L].add(canon(w))
    return R


FAM_MAX = 26  # the {1,2} family is enumerated by FKM over all words: 2^S/S words


def no_adjacent_zeros(w: str) -> bool:
    return "00" not in (w + w[0]) and "1" in w


def main() -> None:
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    fwd_max = int(sys.argv[2]) if len(sys.argv) > 2 else 22
    out: list[str] = []
    R = generate(smax)
    R1 = generate(smax, consecutive_only=True)
    memo: dict[str, bool] = {}

    out.append(
        "== A. cross-check backward generation vs forward FKM test (all primitive necklaces, any K)"
    )
    for n in range(2, fwd_max + 1):
        fwd = {w for w in lyndon_words(n) if "0" in w and "1" in w and reduces(w, memo)}
        bwd = {w for w in R[n]}
        assert all(is_primitive(w) for w in bwd)
        out.append(
            f"  S={n:2d}: forward {len(fwd):6d}  backward {len(bwd):6d}  equal={fwd == bwd}"
        )
        assert fwd == bwd, n

    out.append(
        "== B. counts in the range 3^K < 2^S < 4^K: primitive necklaces (Lyndon), reducible, all-d=1, fraction"
    )
    out.append(
        "   S  K-range   Lyndon_total     reducible  all-d=1  frac_reducible   words(=S*necklaces) reducible"
    )
    cum_tot = cum_red = 0
    for S in range(2, smax + 1):
        Ks = [K for K in range(1, S) if in_range(S, K)]
        if not Ks:
            continue
        tot = sum(lyndon_count(S, K) for K in Ks)
        red = sum(1 for w in R[S] if w.count("1") in Ks)
        red1 = sum(1 for w in R1[S] if w.count("1") in Ks)
        chris = sum(1 for K in Ks if gcd(S, K) == 1)
        assert red1 == chris, (S, red1, chris)  # all-d=1 = Christoffel classes
        cum_tot += tot
        cum_red += red
        out.append(
            f"  {S:2d}  {Ks[0]:2d}-{Ks[-1]:2d}  {tot:14d}  {red:12d}  {red1:7d}  {red / tot:.3e}   {S * red}"
        )
    out.append(
        f"  total S<={smax}: necklaces {cum_tot}, reducible {cum_red}, fraction {cum_red / cum_tot:.3e}"
    )
    out.append(
        "  all-d=1 column equals the number of coprime (S,K) in range (one Christoffel class each): asserted"
    )

    out.append(
        "== C. odd gaps in {1,2} (no two adjacent 0's): in range, Lyndon words, reducible, smallest non-reducible"
    )
    first_bad: dict[int, str] = {}
    for S in range(2, min(smax, FAM_MAX) + 1):
        Ks = [K for K in range(1, S) if in_range(S, K)]
        if not Ks:
            continue
        fam = [
            w
            for w in lyndon_words(S)
            if no_adjacent_zeros(w) and w.count("1") in Ks and "0" in w
        ]
        red = [w for w in fam if w in R[S]]
        bad = [w for w in fam if w not in R[S]]
        if bad:
            first_bad[S] = bad[0]
        out.append(
            f"  S={S:2d}: family {len(fam):6d}  reducible {len(red):5d}  non-reducible {len(bad):6d}"
            + (f"  e.g. {bad[0]}" if bad else "")
        )
    if first_bad:
        S0 = min(first_bad)
        w = first_bad[S0]
        out.append(
            f"  smallest non-reducible {{1,2}}-gap word in range: S={S0} K={w.count('1')} word {w}"
        )
        for A in "01":
            out.append(f"    choose A={A}: return counts {sorted(set(returns(w, A)))}")
        u = step(w, "1")
        if u is not None:
            out.append(
                f"    after A=1 (letters 0:=1, 1:=10): {u}; returns after 0: {sorted(set(returns(u, '0')))}, after 1: {sorted(set(returns(u, '1')))}"
            )

    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out_counts.txt")
    with open(path, "w") as f:
        f.write("\n".join(out) + "\n")
    print("\n".join(out[-60:]))


if __name__ == "__main__":
    main()
