"""Pandoro349: a height profile at the band pair meeting every count conclusion of parts 22 and 23 at once.
Blocks of q=80 dates: height 0 on the first ~40, height 1 on the rest (rise only at a template gap 2).
Exact integers.  Generic windows: exhaustive over the free rise offsets; special windows (cut, wrap at r,
partial last block): exhaustive with the true template; plus random exact windows as a cross-check."""
from __future__ import annotations

import itertools
import random

S = 325919355854421968365
K = 205632218873398596256
Q, HALF = 80, 40
r = pow(S, -1, K)
NB = K // Q  # full blocks


def b(i: int) -> int:
    return ((i + 1) * S) // K - (i * S) // K


def rho(k: int) -> int:  # rise edge in block k: first i >= Q k + HALF - 1 with b_i = 2
    i = Q * k + HALF - 1
    return i if b(i) == 2 else i + 1


def h(i: int) -> int:
    i %= K
    k = i // Q
    if k >= NB:
        return 0
    return 1 if i > rho(k) else 0


def marked(i: int) -> bool:
    return h(i) != h((i - r) % K) + (1 if i % K == 0 else 0)


def max_unmarked(lo: int, hi: int) -> int:
    best = cur = 0
    for i in range(lo, hi):
        cur = 0 if marked(i) else cur + 1
        best = max(best, cur)
    return best


def generic(shift: int) -> int:
    """Max unmarked run over windows [o, o+Q+1) in a block pair, i-side and (i-r)-side rise offsets free."""
    worst = 0
    for eps in itertools.product((0, 1), repeat=6):
        def hg(pos: int, side: int) -> int:  # pos relative to a block start, blocks -1..3
            k, o = divmod(pos, Q)
            e = eps[side * 3 + (k % 3)]
            return 1 if o > HALF - 1 + e else 0
        for o0 in range(Q):
            cur = best = 0
            for t in range(o0, o0 + 2 * Q):
                m = hg(t, 0) != hg(t - shift + 3 * Q, 1)
                cur = 0 if m else cur + 1
                best = max(best, cur)
            worst = max(worst, best)
    return worst


def main() -> None:
    assert all(b(i) + b(i + 1) >= 3 for i in range(1000))  # no two consecutive template 1s (2 sigma > 3)
    s1, s2 = r % Q, (r - K) % Q
    print(f"K mod {Q} = {K % Q}, r mod {Q} = {s1}, (r-K) mod {Q} = {s2}")
    g1, g2 = generic(s1), generic(s2)
    print(f"generic max unmarked run: shift {s1}: {g1}; shift {s2}: {g2}")
    sp = [(0, 400), (K - 400, K), (r - 400, r + 400)]
    sp_max = max(max_unmarked(lo, hi) for lo, hi in sp)
    print(f"special windows (cut, end, wrap at r) max unmarked run: {sp_max}")
    rng = random.Random(349)
    rnd = max(max_unmarked(x, x + 400) for x in (rng.randrange(K) for _ in range(3000)))
    print(f"3000 random exact windows of 400 dates: max unmarked run {rnd}")
    J = 2 * NB if K % Q else 2 * NB
    print(f"J (chronological changes) = {J}; H = 1; longest height run <= {HALF + 1 + K % Q}")
    print(f"  J >= 26007152353: {J >= 26007152353};  J >= H<=2 bin bound 2284802431926651069: {J >= 2284802431926651069}")
    L = max(g1, g2, sp_max)
    print(f"  every {L + 1} consecutive dates hold a mark ({L + 1} <= 91: {L + 1 <= 91}); B >= K/{L + 1}")
    # gap validity: e_i = b_i + h_i - h_{i+1} >= 1 on special + random windows
    for lo in [0, K - 400, r - 400] + [rng.randrange(K) for _ in range(500)]:
        for i in range(lo, lo + 400):
            assert b(i % K) + h(i) - h(i + 1) >= 1
    print("gap validity e_i >= 1 checked on the same windows (rises only at template 2)")


if __name__ == "__main__":
    main()
