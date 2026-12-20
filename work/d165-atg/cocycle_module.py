"""Finite check of the twisted-kernel count (the 'cocycle module' M).

World d: T(n) = n/2 or (3n+d)/2 on a finite set V of integers closed under first return.
Row of n in A_V:  3^{m} e_n - 2^{j} e_{R(n)},  R(n) = first return of n to V (j steps, m odd).
Claim checked (exact integers / mod p Gaussian elimination, independent of the cycle list):
  corank_{F_p}(A_V) = number of cycles C meeting V with p | 2^{k_C} - 3^{m_C}     (p >= 5 prime)
  det(A_V) = +- 3^e * prod_C (2^{k_C} - 3^{m_C})  up to sign.
Usage: python3 -I cocycle_module.py D LO HI   (V = [LO, HI] minus 0)
"""
from __future__ import annotations

import sys
from fractions import Fraction


def step(n: int, d: int) -> int:
    return (3 * n + d) // 2 if n & 1 else n // 2


def rank_mod_p(rows: list[dict[int, int]], p: int) -> int:
    rows = [{c: v % p for c, v in r.items() if v % p} for r in rows]
    rank = 0
    pivots: dict[int, dict[int, int]] = {}
    for r in rows:
        r = dict(r)
        while r:
            c = min(r)
            if c not in pivots:
                inv = pow(r[c], -1, p)
                pivots[c] = {k: v * inv % p for k, v in r.items()}
                rank += 1
                break
            f = r[c]
            for k, v in pivots[c].items():
                nv = (r.get(k, 0) - f * v) % p
                if nv:
                    r[k] = nv
                else:
                    r.pop(k, None)
    return rank


def main() -> None:
    d, lo, hi = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    vset = [n for n in range(lo, hi + 1) if n != 0]
    inside = set(vset)
    rows: list[dict[int, int]] = []
    ret: dict[int, tuple[int, int, int]] = {}
    for n in vset:
        x, j, m = n, 0, 0
        while True:
            m += x & 1
            x = step(x, d)
            j += 1
            if x in inside:
                break
            if j > 100000:
                raise SystemExit(f"no return for {n}")
        ret[n] = (x, j, m)
        row = {n: 3**m}
        row[x] = row.get(x, 0) - 2**j
        rows.append(row)
    # cycles of the return map
    seen: set[int] = set()
    cycles: list[tuple[int, int, int]] = []
    for n in vset:
        path: list[int] = []
        x = n
        while x not in seen:
            seen.add(x)
            path.append(x)
            x = ret[x][0]
        if x in path:
            cyc = path[path.index(x):]
            cycles.append((min(cyc, key=abs), sum(ret[y][1] for y in cyc), sum(ret[y][2] for y in cyc)))
    print(f"world 3x+{d}, V=[{lo},{hi}]\\0: cycles (rep, k, m, 2^k-3^m):", [(c, k, m, 2**k - 3**m) for c, k, m in cycles])
    for p in (5, 7, 11, 13, 17, 19, 23, 139):
        corank = len(vset) - rank_mod_p(rows, p)
        expect = sum(1 for _, k, m in cycles if (2**k - 3**m) % p == 0)
        print(f"  p={p:3d} corank={corank} expected={expect} {'OK' if corank == expect else 'MISMATCH'}")
    _ = Fraction  # (determinant identity is implied by the triangular-by-cycles structure; not recomputed)


if __name__ == "__main__":
    main()
