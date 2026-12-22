"""Near-cycle census (stdlib, exact integers).  Dingus170, 21 Dec 2026.

A near-cycle of defect d is (v, S) with T^S(v) = v + d, where T is the shortcut
map and the segment v, T v, ..., T^(S-1) v avoids 1.  d = 0 is a genuine cycle.
Each near-cycle is the cycle of the one-point surgery T'(u) := v, u = T^(S-1)(v)
(T' differs from T at u only, by -d).  Identity checked for every hit:
    R(w) = D*v + 2^S*d,   D = 2^S - 3^K,   R(w) = sum_j 3^(K-1-j) 2^(a_j)
so "integer states, closing residue 2^S d mod D" (d = 0 iff cycle).

Keys reported per hit:  sign  3^K < 2^S ;  band  2^S*3^K <= 10^K (slope gap) ;
sandwich  0 < S ln2 - K ln3 <= K/(3 min) (needs the exact +1 at every odd point).
Usage: python3 -I nearcycles.py [log2 bound, default 20] [max |d|, default 3]
"""
import sys
from math import log

def T(n: int) -> int:
    return n >> 1 if n % 2 == 0 else (3 * n + 1) >> 1

def census(bound: int, dmax: int) -> list[tuple[int, int, int, int, int]]:
    out = []
    for v in range(3, bound):
        y, s, k, mn = v, 0, 0, v
        a: list[int] = []
        while y != 1 and s < 4000:
            if y & 1:
                k += 1
                a.append(s)
            if y < mn:
                mn = y
            y = T(y)
            s += 1
            d = y - v
            if -dmax <= d <= dmax:
                # exact identity R = D v + 2^S d
                R = sum(3 ** (k - 1 - j) * 2 ** aj for j, aj in enumerate(a))
                D = 2 ** s - 3 ** k
                assert R == D * v + 2 ** s * d, (v, s, d)
                out.append((v, s, k, d, mn))
    return out

def main() -> None:
    lg = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    dmax = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    hits = census(2 ** lg, dmax)
    print(f"near-cycles T^S(v) = v + d, 3 <= v < 2^{lg}, |d| <= {dmax}, segment avoids 1: {len(hits)} hits")
    print("v S K d min sign band sandwich D R_mod_D")
    per_d: dict[int, int] = {}
    maxv: dict[int, int] = {}
    for v, s, k, d, mn in hits:
        per_d[d] = per_d.get(d, 0) + 1
        maxv[d] = max(maxv.get(d, 0), v)
        sign = 3 ** k < 2 ** s
        band = 2 ** s * 3 ** k <= 10 ** k
        lam = s * log(2) - k * log(3)
        sand = 0 < lam <= k / (3 * mn) if k else False
        D = 2 ** s - 3 ** k
        res = (2 ** s * d) % D if D > 1 else 0
        print(v, s, k, d, mn, int(sign), int(band), int(sand), D, res)
    print("count per defect:", dict(sorted(per_d.items())))
    print("largest v per defect:", dict(sorted(maxv.items())))
    print("genuine cycles found (d = 0):", per_d.get(0, 0))

if __name__ == "__main__":
    main()
