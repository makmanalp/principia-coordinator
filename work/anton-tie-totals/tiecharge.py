"""svenullrich's backward Chain and charge table (n-54e86f81fc), and his test: does a repeated +14 / -6 charge with
an unresolved visitor come with a mixed spike (cost > 7 at i or i+1)?

Backward choice (from the note): on the row's last phase take the least unit minimum; given y = X_{i+1}:
  d=1: z = (2y-1)/3;  d=2: z = (4y-1)/3 if y = 1,4,7 mod 9, z = (4y+1)/3 if y = 5 mod 9;  d=3: z = (8y+1)/3.
  x = z if z is a unit minimum obeying the trit rule (x = 2 mod 3 whenever d_{i-1} = 1), else the least unit
  minimum obeying it ('none' is recorded if there is none: a mixed tie at a digit 1 in the tree).
Charge 3x + 1 - 2^d y.  cost(i,k) = sum_{j<k} U_i / (3 U_{i+j})  (HLPhaseBudget.cost; tiecost.py).
The tree row ends at the root, so sup_k cost(i,k) is truncated and dominated by phases near the root; we report
the finite horizon cost(i, m+1), m = odd steps of x, z to their merger (svenullrich n-5db86a55b3), and the
truncated sup.  Computed, stdlib; trees are illustrations only (n-3398c59837).

Usage: python3 -I tiecharge.py ../replay-anton-minphase/out_q3_*.json
"""

from __future__ import annotations

import sys
from fractions import Fraction

from tietotal import Row, load, syr, tsteps_to_root


def merge_steps(x: int, z: int, cap: int = 5000) -> int:
    for m in range(cap):
        if x == z:
            return m
        x, z = syr(3, x)[0], syr(3, z)[0]
    raise RuntimeError("no merge")


def backward(row: Row) -> tuple[list[int | None], list[int | None]]:
    L = len(row.offs) - 1
    X: list[int | None] = [None] * (L + 1)
    Z: list[int | None] = [None] * L
    X[L] = row.mins[row.offs[L]][0]
    for i in range(L - 1, -1, -1):
        y = X[i + 1]
        if y is None:
            break
        d = row.d(i)
        if d == 1:
            z = (2 * y - 1) // 3 if (2 * y - 1) % 3 == 0 else None
        elif d == 2:
            z = (
                (4 * y - 1) // 3
                if y % 9 in (1, 4, 7)
                else ((4 * y + 1) // 3 if y % 9 == 5 else None)
            )
        else:
            z = (8 * y + 1) // 3 if y % 9 == 7 else None
        Z[i] = z
        mins = row.mins[row.offs[i]]
        need2 = i > 0 and row.d(i - 1) == 1
        ok = [m for m in mins if not need2 or m % 3 == 2]
        X[i] = z if (z is not None and z in ok) else (ok[0] if ok else None)
    return X, Z


def analyse(row: Row) -> None:
    L = len(row.offs) - 1
    X, Z = backward(row)
    best = row.best

    def cost(i: int, k: int) -> Fraction:
        return sum(
            (
                Fraction(2 ** (best[row.offs[i]] - best[row.offs[i + j]]), 3 ** (j + 1))
                for j in range(min(k, L - i + 1))
            ),
            Fraction(0),
        )

    print(f"\n## {row.name}: {L} phases")
    lo = next(
        (
            i
            for i in range(L + 1)
            if X[i] is not None and all(X[j] is not None for j in range(i, L + 1))
        ),
        L,
    )
    print(
        f"  backward chain defined on phases {lo}..{L} (break: no admissible minimum at phase {lo - 1})"
    )
    hist: dict[tuple[int, int, int, int | str], int] = {}
    events: list[tuple[int, int, int]] = []  # (i, charge, merge m)
    bad_z = 0
    for i in range(lo, L):
        x, y, z = X[i], X[i + 1], Z[i]
        assert x is not None and y is not None
        d = row.d(i)
        ch = 3 * x + 1 - (y << d)
        if z is not None and row.root is not None:
            t, kk = tsteps_to_root(row.root, z)
            if not (kk == -row.offs[i] and t == best[row.offs[i]]):
                bad_z += 1
        dz: int | str = (z - x) if z is not None else "none"
        key = (d, y % 9, ch, dz)
        hist[key] = hist.get(key, 0) + 1
        if z is not None and z != x:
            events.append((i, ch, merge_steps(x, z)))
    print(f"  z not at price U_i (formula outside its hypotheses): {bad_z}")
    print("  (d, y mod 9, charge, z-x): count")
    for k, v in sorted(
        hist.items(), key=lambda kv: (kv[0][0], kv[0][1], kv[0][2], str(kv[0][3]))
    ):
        print(f"    {k}: {v}")
    live = [(i, c, m) for i, c, m in events]
    print(
        f"  live pairs x != z: {len(live)}; charges {sorted({c for _, c, _ in live})}"
    )
    rep = 0
    for i, c, m in live:
        if c not in (14, -6):
            continue
        later = [(i2, c2) for i2, c2, _ in live if i < i2 < i + m and c2 in (14, -6)]
        spike_fin = max(cost(i, m + 1), cost(i + 1, m + 1))
        spike_tr = max(cost(i, L - i + 1), cost(i + 1, L - i))
        tag = "REPEATED" if later else "single"
        if later:
            rep += 1
        print(
            f"    i={i} off={row.offs[i]} charge {c:+d} merge m={m} {tag} {later[:4]}"
            f" | max cost(i|i+1, m+1) = {float(spike_fin):.3f} | truncated sup = {float(spike_tr):.3g}"
        )
    print(f"  repeated +14/-6 with the first pair unresolved: {rep}")


if __name__ == "__main__":
    for p in sys.argv[1:]:
        analyse(load(p))
