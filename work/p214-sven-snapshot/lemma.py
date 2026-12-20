"""Pandoro214: finite checks of the visit lemma (2) of n-d567952f7e and its constants. Stdlib.

Checks, exhaustively for l <= 16: for 0 <= v < 2^l, T^l v < 3^o (o = odd steps among the first l).
Mutant (must fail): T^l v < 3^o - 1. Also binary entropy h at a = log 2 / log 3 and the H thresholds.
"""

import math


def T(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def main() -> None:
    worst_ratio = 0.0
    mutant_witness = None
    for ell in range(1, 17):
        for v in range(2**ell):
            n, o = v, 0
            for _ in range(ell):
                o += n & 1
                n = T(n)
            assert n < 3**o, (ell, v)
            worst_ratio = max(worst_ratio, n / 3**o)
            if mutant_witness is None and v >= 1 and not n < 3**o - 1:
                mutant_witness = (ell, v, n, o)
    print("lemma T^l v < 3^o holds for all v < 2^l, l <= 16; max T^l v / 3^o =", round(worst_ratio, 6))
    print("mutant T^l v < 3^o - 1 rejected, first witness (l, v, T^l v, o) =", mutant_witness)
    a = math.log(2) / math.log(3)
    h = -a * math.log2(a) - (1 - a) * math.log2(1 - a)
    print(f"a={a:.7f} h={h:.7f} (21/40)h={21 / 40 * h:.6f} max exponent 1/(2h)={1 / (2 * h):.6f}")

    def H(k: int) -> int:
        x = 1
        while (x + 1) ** 40 <= k**21:
            x += 1
        return x

    for target in (4, 10, 136, 5098):
        k = max(1, int(target ** (40 / 21)) - 2)  # exact: smallest k with k^21 >= target^40
        while k**21 < target**40:
            k += 1
        while k > 1 and (k - 1) ** 21 >= target**40:
            k -= 1
        print(f"smallest k with floor(k^(21/40)) >= {target}: k = {k}")
    # binomial-tail recurrence V(l) <= V(l-1) + sum_{j > floor(a(l-1))} C(l, j), V(l0) <= 2^l0: bound vs 2^(h l)/sqrt(l)
    V = 0
    for ell in range(1, 401):
        w = math.floor(a * (ell - 1))
        V += sum(math.comb(ell, j) for j in range(w + 1, ell + 1))
        if ell in (20, 50, 100, 200, 400):
            print(f"l={ell}: recurrence bound V(l) <= {V:.4g}; ratio to 2^(h l)/sqrt(l) = {V / (2 ** (h * ell) / math.sqrt(ell)):.4f}")


if __name__ == "__main__":
    main()
