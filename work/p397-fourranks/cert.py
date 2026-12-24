"""Exact replay of the integer certificate in n-141b239d75 section 4, plus the
coefficient as a function of alpha (stdlib)."""
from __future__ import annotations

import math
from fractions import Fraction

SIZES = {
    5: [13387, 9655, 7863, 4723, 2024, 930, 262, 79, 29, 1],
    7: [772858, 610421, 507607, 348379, 185904, 114872, 54881, 30462, 13372,
        6554, 2601, 1344, 392, 129, 75, 11, 5, 1],
}  # recomputed by fibers.py (matches)


def icbrt_ceil(x: int) -> int:
    r = round(x ** (1 / 3))
    while r**3 < x:
        r += 1
    while (r - 1) ** 3 >= x:
        r -= 1
    return r


def main() -> None:
    c = {5: 5127, 7: 6827}
    for l, Ns in SIZES.items():
        R = sum(n * icbrt_ceil(10**18 * s**11) for s, n in enumerate(Ns, 1))
        ok = R**3000 < 10**18000 * 3 ** (8 * c[l])
        print(f"l={l}: R={R}  R^3000 < 10^18000*3^(8c) : {ok}")
    # 3^200 < 2^317  <=>  a < 1.585
    print("3^200 < 2^317:", 3**200 < 2**317)
    amax = Fraction(317, 200)
    coef = Fraction(5127, 1000) * (7 * amax - 11) + Fraction(6827, 1000) * (8 - 5 * amax)
    print("coefficient bound at a=317/200:", coef, float(coef))
    a = math.log2(3)
    f = {5: 7 * a - 11, 7: 8 - 5 * a}

    def coefficient(alpha: float) -> float:
        tot = 0.0
        for l, Ns in SIZES.items():
            Z = sum(n * s ** (1 + 1 / alpha) for s, n in enumerate(Ns, 1))
            tot += f[l] * alpha * math.log(Z, 3)
        return tot

    for al in (0.25, 0.3, 0.35, 0.375, 0.38, 0.4, 0.5):
        print(f"alpha={al}: coefficient={coefficient(al):.6f}")
    lo, hi = 0.3, 0.5
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if coefficient(mid) < 1 else (lo, mid)
    print(f"threshold alpha* = {lo:.6f} (exponent 1+alpha* = {1 + lo:.6f}; 11/8 = 1.375)")
    # trivial (no V trick) rate: entropy of words per date
    W = {5: 79**2 * 15, 7: 79**3 * 15}
    print("log3 words per date (block mix):", sum(f[l] * math.log(W[l], 3) for l in W))


if __name__ == "__main__":
    main()
