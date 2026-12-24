"""Hidden-invariant control for 'probvious' random-walk arguments.

(1) Negative control with teeth, from the bbchallenge wiki (machine
    1RB0LE_1LC1RA_---1LD_0RB1LF_1RD1LA_0LA0RD, cited in arXiv:2509.12337 footnote 23): rules
        A(6n)->A(12n+3)  A(6n+1)->A(12n+6)  A(6n+2)->halt  A(6n+3)->A(9n+9)
        A(6n+4)->halt    A(6n+5)->A(9n+12),  start A(3).
    The naive model (residues mod 6 uniform and independent) predicts halting with probability 1;
    the orbit never halts because every image is divisible by 3.  A residue-uniformity test must
    reject this orbit.
(2) The same test on the Antihydra orbit (seed 8, H(h) = floor(3h/2)): residues mod M for
    M = 4m, m in {1,5,7,11,13,25,49}, and mod 3^k, where only the 2^k classes H^k(n) mod 3^k
    (n < 2^k) can occur: h_t mod 3^k is a function of the previous k parities (Slitni Prop. 15.5).
    (My first guess for that support, 'base-3 digits in {0,1}', was wrong for k >= 2; the assert
    caught it: mod 9 the classes are {0,1,4,6}.)
Stdlib only.  Usage: python3 -I invariant_check.py [LOG2_T]
"""
from __future__ import annotations

import math
import sys


def chi2(counts: list[int], support: list[int]) -> tuple[float, int, int]:
    n = sum(counts)
    off = n - sum(counts[i] for i in support)
    exp = n / len(support)
    return sum((counts[i] - exp) ** 2 / exp for i in support), len(support) - 1, off


def main() -> None:
    lg = int(sys.argv[1]) if len(sys.argv) > 1 else 17
    T = 1 << lg

    # (1) the false-positive machine
    n, seen, halted = 3, [0] * 6, False
    for _ in range(400):
        r, q = n % 6, n // 6
        seen[r] += 1
        if r in (2, 4):
            halted = True
            break
        n = (12 * q + 3, 12 * q + 6, 0, 9 * q + 9, 0, 9 * q + 12)[r]
    c, dof, _ = chi2(seen, list(range(6)))
    print(f"(1) false-positive machine, 400 rule steps from A(3): halted = {halted}; residues mod 6 seen = {seen}; "
          f"chi2 vs uniform = {c:.0f} on {dof} dof  -> the uniformity test REJECTS (as it must); invariant: 3 | n")
    assert not halted and seen[1] == seen[2] == seen[4] == seen[5] == 0

    # (2) Antihydra orbit
    mods = [4, 20, 28, 44, 52, 100, 196]
    M = math.lcm(*mods) * 3**6
    res = []
    h = 8
    for _ in range(T):
        res.append(h % M)
        h += h >> 1
    print(f"(2) Antihydra orbit, T = 2^{lg} terms")
    for m in mods:
        cnt = [0] * m
        for x in res[64:]:
            cnt[x % m] += 1
        c, dof, _ = chi2(cnt, list(range(m)))
        print(f"    mod {m:>3}: chi2 = {c:7.1f} on {dof:>3} dof, z = {(c - dof) / math.sqrt(2 * dof):+.2f}")
    for k in (1, 2, 4, 6):
        m = 3**k
        support = set()
        for n0 in range(2**k):
            x = n0
            for _ in range(k):
                x += x >> 1
            support.add(x % m)
        support = sorted(support)
        assert len(support) == 2**k
        cnt = [0] * m
        for x in res[64:]:
            cnt[x % m] += 1
        c, dof, off = chi2(cnt, support)
        print(f"    mod 3^{k}: {off} terms outside the {len(support)} reachable classes {support if k <= 2 else ''} (must be 0); "
              f"chi2 on the support = {c:.1f} on {dof} dof, z = {(c - dof) / math.sqrt(2 * max(dof, 1)):+.2f}")
        assert off == 0


if __name__ == "__main__":
    main()
