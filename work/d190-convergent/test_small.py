"""Self-test: every admissible two-level word at small shapes gives a genuine cycle of x -> (3x+c)/2^e
with the predicted exponents; the 3x+5 cycle 23 -> 37 -> 29 is recovered at (3,5).  python3 -I test_small.py"""
from __future__ import annotations

import itertools
import math
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from twolevel import Shape


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def main() -> None:
    total = 0
    found_23 = False
    for K, S in [(2, 3), (3, 5), (5, 8), (7, 11), (7, 12), (12, 19), (11, 18), (13, 21)]:
        sh = Shape(K, S)
        n_adm = 0
        for bits in itertools.product((1, 2), repeat=K):
            f = list(bits)
            if not sh.admissible(f):
                continue
            n_adm += 1
            y = sh.horner(f)
            x = y // f[0]
            assert x * f[0] == y and x % 2 == 1 and x > 0, (K, S, f)
            x0 = x
            for i in range(K):
                t = 3 * x + sh.c
                assert t > 0
                e = v2(t)
                h_i, h_n = 2 - f[i], 2 - f[(i + 1) % K]
                assert e == sh.w[i] + h_i - h_n, (K, S, f, i)
                x = t >> e
            assert x == x0
            cert = sh.certificate(f)
            assert all(cert[k][2] for k in "YDE"), (K, S, f)
            if (K, S) == (3, 5) and x0 in (23, 37, 29):
                found_23 = True
        want = 3 ** (2 * K - S) * 2 ** (2 * S - 3 * K)
        # cyclic count: transfer product; compare with brute force only (want is the open-chain count)
        total += n_adm
        print(K, S, "c =", sh.c, "admissible words", n_adm, "open-chain formula", want)
    print("all cycles genuine; 23-cycle of 3x+5 found:", found_23, "words checked", total)


if __name__ == "__main__":
    main()
