"""Replay of the S < 10^12 cutoff in ReturnIncidenceReducibleCutoff.lean (stdlib only).

F(S) = 3 log2 S + 2 * C * ln3 * (1 + ln S), C = 1.4 * 30^5 * 2^4.5 (Matveev, BMS Thm 9.4 real case,
n = 2, D = 1). Line (8) + Matveev give S/10 < F(S). We print the largest S with S/10 < F(S)
(the true cutoff of this argument), check S = 10^12 violates it, and show that a mutated cutoff
S0 = 10^11 is NOT implied (negative control). Sanity: for 2 <= S <= 2000, the exact
min_K -ln|3^K/2^S - 1| stays far below Matveev's bound (hLF is far from tight).
"""
from fractions import Fraction
import math

C = 1.4 * 30**5 * 2**4.5


def F(S: float) -> float:
    return 3 * math.log2(S) + 2 * C * math.log(3) * (1 + math.log(S))


def main() -> None:
    lo, hi = 10.0, 1e13
    for _ in range(200):
        mid = (lo + hi) / 2
        if mid / 10 < F(mid):
            lo = mid
        else:
            hi = mid
    print(f"C = {C:.6e}; argument allows S up to ~{lo:.4e}")
    assert 1e12 / 10 >= F(1e12), "S0 = 10^12 not excluded"
    print(f"S=1e12: S/10={1e11:.3e} > F={F(1e12):.3e}  (excluded)")
    print(f"negative control S=1e11: S/10={1e10:.3e} < F={F(1e11):.3e}  (NOT excluded; S0=1e11 would be wrong)")
    assert 1e11 / 10 < F(1e11)
    worst = 0.0
    for S in range(2, 2001):
        K = int(S * math.log(2) / math.log(3))
        for k in (K, K + 1):
            if k > S:
                continue
            d = abs(Fraction(3**k, 2**S) - 1)
            v = -math.log(d.numerator) + math.log(d.denominator)
            bound = C * (1 + math.log(S)) * math.log(2) * math.log(3)
            worst = max(worst, v / bound)
    print(f"max over 2<=S<=2000 of (-ln|Lambda|)/MatveevBound = {worst:.3e}  (< 1: hLF holds there)")


if __name__ == "__main__":
    main()
