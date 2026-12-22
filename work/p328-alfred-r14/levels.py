"""Pandoro328: where the backward rounding breaks once marks may sit two places early (part 14, n-efa965fbf2).

Rescaled states Y' = 2^{2+t-a} x (f' = 2^{2-e} in {4,2,1} for level e = 0,1,2) obey
2^{b} Y'_{j+1} = 3 Y'_j + f'_j, so for a pair of rows  2^b D_{j+1} = 3 D_j + eta_j  with
eta = f'(partner) - f'(row) in {0, +-1, +-2, +-3}.  Two levels only (e in {0,1}) give eta in {-1,0,1}
(complete residues mod 3: backward step unique).  Any level-2 mark breaks uniqueness.

For a fixed eta sequence over L past dates, the admissible D_0 form ONE residue class mod 3^L.
So the expected number of survivors in an interval of length X is about X * N_L / 3^L, where
N_L = number of distinct eta sequences realisable by two rows (collision rule e_{j+1} - e_j < b_j
in each row) with at most m level-2 marks in the two rows together on the L dates.  Heuristic
(Hoped), but exact counts N_L.
Usage: python3 -I levels.py [MAXM]
"""

import math
import sys

S, K = 114208327604, 72057431991
LP = 235


def a(j: int) -> int:
    return (j * S) // K


def count(L: int, m: int, levels: int = 3) -> int:
    """Number of distinct eta sequences eta_{-1..-L} (backward), <= m level-2 marks in both rows."""
    B = [a(j + 1) - a(j) for j in range(-L, 0)]  # B[k] = b_{j}, j = -L + k
    fp = {0: 4, 1: 2, 2: 1}
    E = range(levels)
    pairs = [(e, g) for e in E for g in E]
    # DP forward in date j = -L .. -1. state: frozenset of (pair, cost) minimal costs -> count of eta prefixes
    # cost = number of level-2 marks so far; keep for each pair the min cost (dominance).
    states: dict[tuple, int] = {}
    for eta_pairs in _group(pairs, fp):
        eta, ps = eta_pairs
        st = {}
        for pr in ps:
            c = (pr[0] == 2) + (pr[1] == 2)
            if c <= m:
                st[pr] = min(st.get(pr, 99), c)
        if st:
            key = tuple(sorted(st.items()))
            states[key] = states.get(key, 0) + 1
    for k in range(1, L):
        b = B[k - 1]  # step from date j-1 to j uses b_{j-1}
        new: dict[tuple, int] = {}
        for key, cnt in states.items():
            prev = dict(key)
            for eta, ps in _group(pairs, fp):
                st = {}
                for pr in ps:
                    best = 99
                    for (e0, g0), c0 in prev.items():
                        if pr[0] - e0 >= b or pr[1] - g0 >= b:
                            continue  # two odd marks at the same time (or out of order)
                        best = min(best, c0)
                    c = best + (pr[0] == 2) + (pr[1] == 2)
                    if c <= m:
                        st[pr] = c
                if st:
                    nk = tuple(sorted(st.items()))
                    new[nk] = new.get(nk, 0) + cnt
        states = new
    return sum(states.values())


_cache: dict = {}


def _group(pairs, fp):
    key = tuple(pairs)
    if key not in _cache:
        g: dict[int, list] = {}
        for e, h in pairs:
            g.setdefault(fp[h] - fp[e], []).append((e, h))  # (row level, partner level)
        _cache[key] = sorted(g.items())
    return _cache[key]


def main() -> None:
    maxm = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    L = LP
    X1, X3 = 6.4125e10, 2 * 6.4125e10  # size intervals in Y and Y' units
    n2 = count(L, 0, levels=2)
    print(f"two levels: N_L={n2}  log3-rate {math.log(n2) / L / math.log(3):.4f}  X*N/3^L = {X1 * n2 / 3**L:.3g}")
    for m in range(0, maxm + 1):
        n = count(L, m)
        print(f"three levels, <= {m} level-2 marks on the {L} past dates: N_L={n:.4e}  X'*N/3^L = {X3 * n / 3**L:.3g}")
    n = count(L, 2 * L)
    print(f"three levels, unrestricted: N_L={n:.4e}  rate per date {math.log(n) / L / math.log(3):.4f} x log 3")


if __name__ == "__main__":
    main()
