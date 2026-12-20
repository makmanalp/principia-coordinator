"""Distribution of v_2(det Hankel_r(b)) over random starts, vs a random-Hankel baseline over Z/2^K.
b_l = n_l * 3^{-m_l} mod 2^K (2-adic integers).  Baseline: Hankel matrix of i.i.d. uniform residues mod 2^K.
Usage: python3 -I v2_stats.py [r] [samples] [seed]
"""
from __future__ import annotations

import random
import sys
from collections import Counter

K = 64
MOD = 1 << K


def v2det(seq: list[int], r: int) -> int:
    """2-adic valuation (capped at K) of det of the r x r Hankel matrix of seq, by pivoting on minimal valuation."""
    a = [[seq[i + j] % MOD for j in range(r)] for i in range(r)]
    tot = 0
    for c in range(r):
        best, bv = None, K + 1
        for i in range(c, r):
            for j in range(c, r):
                x = a[i][j]
                v = (x & -x).bit_length() - 1 if x else K
                if v < bv:
                    best, bv = (i, j), v
        if bv >= K:
            return K
        i, j = best
        a[c], a[i] = a[i], a[c]
        for row in a:
            row[c], row[j] = row[j], row[c]
        tot += bv
        if tot >= K:
            return K
        piv = a[c][c] >> bv
        inv = pow(piv, -1, MOD)
        for i2 in range(c + 1, r):
            f = ((a[i2][c] >> bv) * inv) % MOD
            if f:
                for k in range(c, r):
                    a[i2][k] = (a[i2][k] - f * a[c][k]) % MOD
    return tot


def collatz_b(n: int, length: int) -> list[int]:
    out, m = [], 0
    for _ in range(length):
        out.append(n * pow(3, -m, MOD) % MOD)
        if n & 1:
            n = (3 * n + 1) // 2
            m += 1
        else:
            n //= 2
    return out


def main() -> None:
    r = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    samples = int(sys.argv[2]) if len(sys.argv) > 2 else 3000
    rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 165)
    cc, cr = Counter(), Counter()
    for _ in range(samples):
        n = rng.getrandbits(200) | (1 << 199)
        cc[min(v2det(collatz_b(n, 2 * r), r), 6)] += 1
        cr[min(v2det([rng.getrandbits(K) for _ in range(2 * r)], r), 6)] += 1
    print(f"r={r} samples={samples}  v2 = 0,1,2,3,4,5,6+")
    print("collatz b-Hankel :", [cc[k] for k in range(7)])
    print("random Hankel    :", [cr[k] for k in range(7)])


if __name__ == "__main__":
    main()
