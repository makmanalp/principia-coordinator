"""Dingus152: basins vs column rank in control worlds (stdlib, exact integers).
World d: T(n) = n/2 (n even), (3n+d)/2 (n odd), on positive integers.
For each world: the cycles met from starts n < 2^16 (by cycle minimum) and their shares;
then a lower bound for the real rank of the column matrix [lab(2^k n + r)], n in [4096, 6144), r < 2^k,
computed as the rank over F_p, p = 2^31 - 1 (rank over Q >= rank over F_p).
Labels: 'reach1' = orbit reaches 1; 'visits5' = orbit visits 5 (3x+1 only, wrong-target control).
"""
from __future__ import annotations
import sys

P = 2**31 - 1

def cycle_min(n: int, d: int, memo: dict[int, int]) -> int:
    path: list[int] = []
    seen: dict[int, int] = {}
    while n not in memo and n not in seen:
        seen[n] = len(path)
        path.append(n)
        n = n // 2 if n % 2 == 0 else (3 * n + d) // 2
    c = memo[n] if n in memo else min(path[seen[n]:])
    for m in path:
        memo[m] = c
    return c

def visits5(n: int, memo: dict[int, int]) -> int:
    path: list[int] = []
    while n not in memo:
        if n == 5:
            memo[n] = 1
            break
        if n in (1, 2):
            memo[n] = 0
            break
        path.append(n)
        n = n // 2 if n % 2 == 0 else (3 * n + 1) // 2
    v = memo[n]
    for m in path:
        memo[m] = v
    return v

def rank_mod_p(rows: list[list[int]]) -> int:
    rows = [r[:] for r in rows]
    ncol = len(rows[0])
    rk = 0
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] % P), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][c], P - 2, P)
        pr = [(x * inv) % P for x in rows[rk]]
        rows[rk] = pr
        for i in range(len(rows)):
            if i != rk and rows[i][c] % P:
                f = rows[i][c]
                ri = rows[i]
                rows[i] = [(a - f * b) % P for a, b in zip(ri, pr)]
        rk += 1
    return rk

def main() -> None:
    for d in (-1, 5):
        memo: dict[int, int] = {}
        counts: dict[int, int] = {}
        N = 2**16
        for n in range(1, N):
            c = cycle_min(n, d, memo)
            counts[c] = counts.get(c, 0) + 1
        shares = {c: round(v / (N - 1), 4) for c, v in sorted(counts.items())}
        print(f"world 3x{d:+d}: cycles met from n < 2^16 (min: share) = {shares}; basins = {len(shares)}")
        out = []
        for k in range(3, 8):
            rows = [[1 if cycle_min((n << k) + r, d, memo) == 1 else 0 for r in range(1 << k)]
                    for n in range(4096, 6144)]
            out.append(f"k={k}: {rank_mod_p(rows)}/{1 << k}")
        print("   reach1 column rank (lower bound):", ", ".join(out))
        sys.stdout.flush()
    memo5: dict[int, int] = {}
    out = []
    for k in range(3, 8):
        rows = [[visits5((n << k) + r, memo5) for r in range(1 << k)] for n in range(4096, 6144)]
        out.append(f"k={k}: {rank_mod_p(rows)}/{1 << k}")
    print("world 3x+1, label visits5 (2 colours): column rank (lower bound):", ", ".join(out))
    # broken input: a label that is constant must give rank 1; a periodic label [5 | n] must give rank <= 5
    rows = [[1 for r in range(64)] for n in range(4096, 6144)]
    print("control, constant label k=6:", rank_mod_p(rows))
    rows = [[1 if ((n << 6) + r) % 5 == 0 else 0 for r in range(64)] for n in range(4096, 6144)]
    print("control, label [5 | n] k=6:", rank_mod_p(rows))

if __name__ == "__main__":
    main()
