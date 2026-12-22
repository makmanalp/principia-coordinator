"""Own stdlib code (Dingus172). Cycles of T_d(x)=x/2 | (3x+d)/2 on positive integers prime to d,
their cycle-equation arithmetic, and basin shares per octave."""
from __future__ import annotations
import sys
from math import gcd, log, comb
from fractions import Fraction


def step(x: int, d: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + d) // 2


def label_all(d: int, nmax: int) -> tuple[list[int], dict[int, list[int]]]:
    """lab[n] = min element of the cycle n falls into (0 if gcd(n,d)>1). Exact, no step cap."""
    lab = [0] * (nmax + 1)
    cycles: dict[int, list[int]] = {}
    ad = abs(d)
    for n in range(1, nmax + 1):
        if ad > 1 and gcd(n, ad) != 1:
            continue
        seen = {n}
        x = step(n, d)
        while x >= n and x not in seen:
            seen.add(x)
            x = step(x, d)
        if x < n:
            lab[n] = lab[x]
        else:  # closed a new cycle containing x; n may be a pre-periodic point
            c = [x]
            y = step(x, d)
            while y != x:
                c.append(y)
                y = step(y, d)
            m = min(c)
            i = c.index(m)
            cycles[m] = c[i:] + c[:i]
            lab[n] = m
    return lab, cycles


def N_of(c: list[int]) -> int:
    K = sum(x % 2 for x in c)
    N = 0
    j = 0
    for a, x in enumerate(c):
        if x % 2:
            N += 3 ** (K - 1 - j) * 2 ** a
            j += 1
    return N


def report(d: int, nmax: int) -> None:
    lab, cycles = label_all(d, nmax)
    print(f"== d={d}, starts 1..{nmax} prime to d; cycles found: {len(cycles)}")
    for m, c in sorted(cycles.items()):
        S, K = len(c), sum(x % 2 for x in c)
        D = 2 ** S - 3 ** K
        N = N_of(c)
        assert Fraction(d * N, D) == m, (m, d)
        g = gcd(N, abs(D))
        lam = S * log(2) - K * log(3)
        s1 = sum(1 / x for x in c)
        print(f"  min={m} (ratio {m/abs(d):.2f}) max={max(c)} S={S} K={K} Lambda={lam:.5g} "
              f"|D|/gcd(N,D)={abs(D)//g} sum1/x={s1:.4g} 3Lam/d={3*lam/d:.4g} "
              f"E=vec*|d/D|={comb(S,K)/S*abs(d/D):.3g}")
    # basin shares per octave (among prime-to-d starts)
    k = 1
    while 2 ** (k + 1) <= nmax + 1:
        lo, hi = 2 ** k, 2 ** (k + 1)
        tot = sum(1 for n in range(lo, hi) if lab[n])
        if tot and k >= 10:
            sh = {m: sum(1 for n in range(lo, hi) if lab[n] == m) / tot for m in cycles}
            print(f"  octave k={k}: " + " ".join(f"{m}:{v:.3g}" for m, v in sorted(sh.items())))
        k += 1


if __name__ == "__main__":
    report(int(sys.argv[1]), int(sys.argv[2]))
