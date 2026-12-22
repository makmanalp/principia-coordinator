"""Controls for the ATG-for-Collatz memo (stdlib, exact integers).

For each cycle of the shortcut map T_d(n) = n/2 or (3n+d)/2 we print
k (length), m (odd steps), D = 2^k - 3^m, the Bohm-Sontacchi numerator
S(a) = sum_i 3^(m-1-i) 2^(a_i) (a_i = positions of odd steps), check
n*D == d*S, the product-formula slack log2(n) of the orbit identity
2^k n = 3^m n + d*S ... and the linear form Lambda = k log2 - m log3.
"""
from fractions import Fraction
from math import log, comb


def cycle_from(n: int, d: int) -> list[int]:
    seen: list[int] = []
    x = n
    while x not in seen:
        seen.append(x)
        x = x // 2 if x % 2 == 0 else (3 * x + d) // 2
    i = seen.index(x)
    return seen[i:]


def data(cyc: list[int], d: int) -> dict[str, object]:
    n0 = min(cyc)
    i0 = cyc.index(n0)
    cyc = cyc[i0:] + cyc[:i0]
    k = len(cyc)
    a = [i for i, x in enumerate(cyc) if x % 2 == 1]
    m = len(a)
    D = 2**k - 3**m
    S = sum(3 ** (m - 1 - i) * 2**ai for i, ai in enumerate(a))
    lam = k * log(2) - m * log(3)
    harm = sum(log(1 + Fraction(d, 3 * x)) for x in cyc if x % 2 == 1)
    return dict(min=n0, k=k, m=m, D=D, S=S, check=n0 * D == d * S,
                Lambda=lam, sum_log=float(harm), patterns=comb(k, m),
                patterns_over_D=comb(k, m) / D if D > 0 else None)


if __name__ == "__main__":
    for d in (1, 5):
        cycles: dict[int, list[int]] = {}
        for n in range(1, 2000):
            if n % 2 == 0 or n % 3 == 0:
                continue
            c = cycle_from(n, d)
            cycles.setdefault(min(c), c)
        for mn in sorted(cycles):
            print("d=", d, data(cycles[mn], d))
    # broken input: mutate one parity bit of the 187 cycle -> rational, not integral
    c = cycle_from(187, 5)
    dd = data(c, 5)
    k, m, D, S = dd["k"], dd["m"], dd["D"], dd["S"]
    print("mutation test: 3x+1 rational lap x = S/D =", Fraction(S, D),
          "(integer?", S % D == 0, ")")
