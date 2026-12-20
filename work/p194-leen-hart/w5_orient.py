"""3x+5 control: for binary columns 2^k n + r with distinct Lean-normalized forms,
count both orientations of disagreement of f5 = [orbit of T5 reaches the cycle of 1]
on n in [X, 2X). Also count the "one-way" pairs (an orientation count of zero).

Usage: python3 -I w5_orient.py KMAX LOG2X
"""

import sys
from itertools import combinations

D = 5


def t5(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + D) // 2


def make_label(limit: int) -> bytearray:
    """lab[n] = 1 if the T5-orbit of n enters the cycle {1, 4, 2}; n < limit."""
    lab = bytearray(limit)
    state = bytearray(limit)  # 0 unknown, 1 done
    lab[1] = lab[2] = lab[4] = 1
    for n in (1, 2, 4):
        state[n] = 1
    state[0] = 1  # 0 -> 0, label 0
    for n in range(1, limit):
        if state[n]:
            continue
        path: list[int] = []
        seen: set[int] = set()
        x = n
        val = 0
        while True:
            if x < limit and state[x]:
                val = lab[x]
                break
            if x in seen:  # new cycle closed (not the 1-cycle)
                val = 0
                break
            seen.add(x)
            path.append(x)
            x = t5(x)
        for y in path:
            if y < limit:
                state[y] = 1
                lab[y] = val
    return lab


def lean_norm(a: int, b: int) -> tuple[int, int]:
    while a % 2 == 0:
        if b % 2 == 0:
            a, b = a // 2, b // 2
        else:
            a, b = 3 * (a // 2), (3 * b + D) // 2
    return a, b


def main() -> None:
    kmax = int(sys.argv[1])
    lx = int(sys.argv[2])
    x0 = 2**lx
    lab = make_label(2 ** (kmax + 1) * x0 + 2**kmax + 1)
    print(f"# 3x+5, f5 density on [1,2^{kmax+1+lx}): {sum(lab) / len(lab):.4f}")
    control(x0, lab)
    for k in range(1, kmax + 1):
        cols = list(range(2**k))
        norms = {r: lean_norm(2**k, r) for r in cols}
        bits = {r: int("".join("1" if lab[2**k * n + r] else "0" for n in range(x0, 2 * x0)), 2) for r in cols}
        oneway = 0
        minfrac = 1.0
        worst = None
        npairs = 0
        for r, s in combinations(cols, 2):
            if norms[r] == norms[s]:
                continue
            npairs += 1
            a = (bits[r] & ~bits[s]).bit_count()
            b = (bits[s] & ~bits[r]).bit_count()
            m = min(a, b) / x0
            if min(a, b) == 0:
                oneway += 1
            if m < minfrac:
                minfrac, worst = m, (r, s, a, b)
        print(f"k={k}: pairs with distinct norms={npairs}, one-way pairs={oneway}, "
              f"min orientation share={minfrac:.4f} at (r,s,#10,#01)={worst}")


def control(x0: int, lab: bytearray) -> None:
    """Negative control: general affine pairs that are one-way in 3x+5 (CONTROLS row 14)."""
    for (a1, b1), (a2, b2) in (((5, 5), (7, 15)), ((5, 0), (5, 1))):
        c10 = sum(1 for n in range(x0, 2 * x0) if lab[a1 * n + b1] and not lab[a2 * n + b2])
        c01 = sum(1 for n in range(x0, 2 * x0) if lab[a2 * n + b2] and not lab[a1 * n + b1])
        print(f"control ({a1}n+{b1}, {a2}n+{b2}) norms {lean_norm(a1, b1)} {lean_norm(a2, b2)}: #10={c10} #01={c01}")


if __name__ == "__main__":
    main()
