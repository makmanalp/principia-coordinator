"""Computed control cells for the BSD transfer table of n-1df3c44df1 (Dingus150): T2, T3, T5.

Stdlib only.  Written from the statements in work/d150-bsd/NOTE.md; reuses the pair chain of
work/d149-pair-transfer/pairchain.py (rel_of, column_form, rel_children, surv_rel).
World d: T_d(x) = x/2 (x even), (3x + d)/2 (x odd), on positive integers.

Labels
  f1    = [orbit reaches 1] in 3x+1 (constant 1 on the range, verified range)
  g5    = [orbit never visits 5] in 3x+1 ("avoid-5", CONTROLS row 13); invariant except at x = 5
  f5    = [orbit reaches the cycle of 1] in 3x+5 (exactly invariant, both colours positive)
  div5  = [5 | x] in 3x+5 (exactly invariant, periodic: CONTROLS rows 14, 27)
  rnd   = seeded random bits, density 0.3 (broken input: not invariant)
  atyp  = 1 on columns x mod 2^K5 whose parity vector is typical, 0 on atypical (broken input for T5)

T3 cell  (unconditional mean over pairs vs a lower bound from a counterexample)
  For all 120 column pairs (2^4 n + r, 2^4 n + r'), r < r' < 16, and n < 2^J:
  s_j = unmerged share (exact DP), dis = share of n with L(P n) != L(Q n),
  defect = disagreements on MERGED n (merged = the two forms coincide after 4 + j steps, so the
  integer orbits meet).  For an exactly invariant label defect = 0, hence dis <= s_j (the
  unconditional mean bound).  Control question: is mean s_j the same as in 3x+1 (blind), and does
  the bound dis <= s_j hold for the control label (label-blind)?
T5 cell  (set aside columns with atypical parity statistics)
  Columns x mod 2^K5; parity vector of the first K5 steps; atypical = |#odd - K5/2| >= DEV.
  (a) bijection r -> parity vector mod 2^K5 (so the atypical share is world-independent),
  (b) colour-0 density of the label on typical vs all columns, x < LIM.
T2 cell  (rank of the column family)
  GF(2) rank of the 2^k x W matrix L(2^k n + r), n in [N0, N0 + W): a lower bound for the real rank.
Run: python3 -I work/p201-bsd-controls/bsd_controls.py > work/p201-bsd-controls/out.txt
"""

from __future__ import annotations

import random
import sys
from array import array
from collections.abc import Callable
from itertools import combinations

sys.path.insert(0, __file__.rsplit("/", 2)[0] + "/d149-pair-transfer")
from pairchain import child, column_form, rel_of, surv_rel  # noqa: E402

LOGLIM = 22
LIM = 1 << LOGLIM
K3, J3 = 4, 16
K5, DEV = 12, 4
N0, W = 4096, 2048


def step(x: int, d: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + d) // 2


def attractors(d: int) -> array:
    """att[x] = minimum of the cycle the T_d-orbit of x enters, for 1 <= x < LIM."""
    att = array("q", [0]) * LIM
    for x in range(1, LIM):
        y, steps = step(x, d), 1
        while y > x and steps < 3000:
            y = step(y, d)
            steps += 1
        if y < x:
            att[x] = att[y]
        elif y == x:
            att[x] = x
        else:  # the orbit enters a cycle lying above x
            seen: set[int] = set()
            while y not in seen:
                seen.add(y)
                y = step(y, d)
            cyc = [y]
            z = step(y, d)
            while z != y:
                cyc.append(z)
                z = step(z, d)
            att[x] = min(cyc)
    return att


def avoid5() -> bytearray:
    """g5[x] = 1 iff the 3x+1 orbit of x never visits 5."""
    g = bytearray(LIM)
    small = {1: 1, 2: 1, 3: 0, 4: 1, 5: 0}
    for x in range(1, LIM):
        if x in small:
            g[x] = small[x]
            continue
        y = step(x, 1)
        while y > x:  # every value here exceeds x >= 6, so it is not 5
            y = step(y, 1)
        g[x] = g[y] if y != 5 else 0
    return g


Label = Callable[[int], int]


def t3(name: str, d: int, lab: Label, chain_d: int) -> dict[int, tuple[float, float, int, int]]:
    """Return {j: (mean s_j, mean dis, total disagreements, defects on merged n)}."""
    marks = (8, 12, 16)
    tot = {j: [0.0, 0.0, 0, 0] for j in marks}
    pairs = list(combinations(range(1 << K3), 2))
    for r1, r2 in pairs:
        fa0, fb0 = column_form(K3, r1, chain_d), column_form(K3, r2, chain_d)
        sv = surv_rel(rel_of(fa0, fb0), J3, chain_d)[0]
        # state of residue c mod 2^i: the two forms after K3 + i steps, or None once they coincide
        # (forms, not the relative state: the coin of the relative chain is not the bit of n)
        state: list[tuple[tuple[int, int], tuple[int, int]] | None] = [(fa0, fb0)]
        dis = defect = 0
        for i in range(J3 + 1):
            if i > 0:
                new = state + state  # residue c + 2^(i-1) e: same parent, coin e = bit i-1
                half = 1 << (i - 1)
                for c in range(half):
                    s = state[c]
                    if s is not None:
                        for e in (0, 1):
                            fa, fb = child(s[0], e, chain_d), child(s[1], e, chain_d)
                            new[c + e * half] = None if fa == fb else (fa, fb)
                state = new
            if i in marks:
                # n < 2^i, each n is its own residue mod 2^i
                assert sum(1 for s in state if s is not None) == sv[i], (r1, r2, i)
                dis = defect = 0
                for n in range(1 << i):
                    if lab((n << K3) + r1) != lab((n << K3) + r2):
                        dis += 1
                        if state[n] is None:
                            defect += 1
                t = tot[i]
                t[0] += sv[i] / (1 << i)
                t[1] += dis / (1 << i)
                t[2] += dis
                t[3] += defect
    npairs = len(pairs)
    out = {j: (t[0] / npairs, t[1] / npairs, int(t[2]), int(t[3])) for j, t in tot.items()}
    for j, (ms, md, nd, nf) in out.items():
        print(f"T3 | {name} | j={j} | mean s_j {ms:.4f} | mean dis {md:.4f} | dis {nd} | on merged n {nf}")
    return out


def parity_vector(r: int, k: int, d: int) -> int:
    v, x = 0, r
    for i in range(k):
        if x & 1:
            v |= 1 << i
        x = step(x, d)
    return v


def t5(name: str, d: int, lab: Label) -> None:
    pv = [parity_vector(r, K5, d) for r in range(1 << K5)]
    bij = len(set(pv)) == 1 << K5
    atyp = [abs(bin(v).count("1") - K5 / 2) >= DEV for v in pv]
    share = sum(atyp) / (1 << K5)
    z_all = z_typ = n_typ = 0
    for x in range(1, LIM):
        b = lab(x) == 0
        z_all += b
        if not atyp[x & ((1 << K5) - 1)]:
            n_typ += 1
            z_typ += b
    print(
        f"T5 | {name} | bijection mod 2^{K5}: {bij} | atypical share {share:.4f} | "
        f"colour-0 density all {z_all / (LIM - 1):.4f} | on typical columns {z_typ / n_typ:.4f}"
    )


def atypical_mask(d: int) -> list[bool]:
    return [abs(bin(parity_vector(r, K5, d)).count("1") - K5 / 2) >= DEV for r in range(1 << K5)]


def gf2_rank(rows: list[int]) -> int:
    basis: dict[int, int] = {}
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                break
    return len(basis)


def t2(name: str, lab: Label) -> None:
    cells = []
    for k in range(3, 9):
        rows = []
        for r in range(1 << k):
            v = 0
            for i in range(W):
                if lab(((N0 + i) << k) + r):
                    v |= 1 << i
            rows.append(v)
        cells.append(f"k={k}: {gf2_rank(rows)}/{1 << k}")
    print(f"T2 | {name} | GF(2) rank, n in [{N0},{N0 + W}) | " + " | ".join(cells))


def main() -> None:
    att1 = attractors(1)
    att5 = attractors(5)
    print(f"# check: 3x+1 attractors below 2^{LOGLIM}: {sorted(set(att1[1:]))}")
    print(f"# check: 3x+5 attractors below 2^{LOGLIM}: {sorted(set(att5[1:]))}")
    g5 = avoid5()
    rng = random.Random(201)
    rnd = bytearray(1 if rng.random() < 0.3 else 0 for _ in range(LIM))
    print(f"# density g5 = {sum(g5[1:]) / (LIM - 1):.4f}; f5 = {sum(1 for a in att5[1:] if a == 1) / (LIM - 1):.4f}")

    def f1(x: int) -> int:
        return int(att1[x] == 1)

    def f5(x: int) -> int:
        return int(att5[x] == 1)

    def g(x: int) -> int:
        return g5[x]

    def div5(x: int) -> int:
        return int(x % 5 == 0)

    def rnd_l(x: int) -> int:
        return rnd[x]

    print("\n## T3 (k = 4, all 120 pairs)")
    t3("3x+1, f1 (baseline)", 1, f1, 1)
    t3("3x+1, g5 avoid-5 (cell)", 1, g, 1)
    t3("3x+5, f5 (cell)", 5, f5, 5)
    t3("3x+5, div5", 5, div5, 5)
    t3("BROKEN: 3x+1, random label", 1, rnd_l, 1)
    t3("BROKEN: 3x+5 label f5 with the 3x+1 chain (mutated constant)", 5, f5, 1)

    print(f"\n## T5 (K = {K5}, atypical = |#odd - K/2| >= {DEV})")
    t5("3x+1, f1 (baseline)", 1, f1)
    t5("3x+1, g5 avoid-5 (cell)", 1, g)
    t5("3x+5, f5 (cell)", 5, f5)
    mask = atypical_mask(5)

    def planted(x: int) -> int:
        return 0 if mask[x & ((1 << K5) - 1)] else 1

    t5("BROKEN: 3x+5, planted label 0 exactly on atypical columns", 5, planted)

    print("\n## T2 (GF(2) column rank)")
    t2("3x+1, f1 (baseline)", f1)
    t2("3x+1, g5 avoid-5 (cell)", g)
    t2("3x+5, f5", f5)
    t2("3x+5, div5 (periodic; expect <= 5)", div5)
    t2("BROKEN: random label (expect full)", rnd_l)


if __name__ == "__main__":
    main()
