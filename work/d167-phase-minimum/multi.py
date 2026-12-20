"""Exact phase minima along an arbitrary trunk word (stdlib).  python3 -I multi.py "k1,H1 k2,H2 ..." [q c]

Trunk = 1^k1 2 (H1-1) 1^k2 2 (H2-1) ... as forward Syracuse exponents (for 3x+1; for other (q,c) the pair
'2 (H-1)' is replaced by the single gap H+1 of ray A).  The trunk is realized by an integer Z_0, the terminal W
is its last point, and the tree of W is searched to the full depth with the exact bound
cost <= n + max_{n' >= n} (trunk cost at n' - n').
"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from tree3 import build, word_of


def realize(word, q, c, extra=1):
    """least positive odd Z_0 (plus extra periods) whose first len(word) Syracuse exponents are word."""
    E = sum(word)
    M = 2 ** (E + 1)
    # terminal odd: solve backwards modulo powers of two
    a = 1
    for e in reversed(word):
        a = (2 ** e * a - c) * pow(q, -1, M) % M
    z = a + extra * M
    while z % q == 0:          # the launch point must be a unit
        z += M
    x = z
    for e in word:
        t = q * x + c
        assert t % 2 ** e == 0 and (t >> e) % 2 == 1, "word not realized"
        x = t >> e
    return z, x


def run(spec, q=3, c=1, verbose=True, extra=1):
    word = []
    for k, H in spec:
        word += [1] * k + ([2, H - 1] if (q, abs(c)) == (3, 1) or q == 3 else [H + 1])
    J = len(word)
    Z0, W = realize(word, q, c, extra)
    suffix = [0] * (J + 1)
    for n in range(1, J + 1):
        suffix[n] = suffix[n - 1] + word[J - n]
    G = [0] * (J + 2)
    G[J] = suffix[J] - J
    for n in range(J - 1, -1, -1):
        G[n] = max(G[n + 1], suffix[n] - n)
    bounds = [n + G[n] for n in range(J + 1)]
    levels, tau, ties = build(0, J, q, c, wres=W % q ** (J + 2), bounds=bounds)
    h = [suffix[n] - tau[n] for n in range(J + 1)]
    assert min(h) >= 0
    # budget from the launch (phase 0 = depth J)
    budget = all(2 ** (tau[J] - tau[m]) <= q ** (J - m) for m in range(J))
    prof = [h[J - k] for k in range(J + 1)]         # by phase
    if verbose:
        print(f"q={q} c={c} spec={spec} J={J} Z_0 bits={Z0.bit_length()} peak nodes={max(len(L) for L in levels)}")
        print(" launch height h_0 =", prof[0], "| budget U_k >= U_0 for all k:", budget, "| distinct units searched:", sum(len(L) for L in levels))
        pos = 0
        for k, H in spec:
            seg = prof[pos:pos + k + (2 if q == 3 else 1)]
            first = next((i for i, v in enumerate(seg) if v > 0), None)
            print(f"  excursion k={k} H={H}: heights 0 for the first {first} phases of the run, then rise to max {max(seg)}; height just before the big gap = {seg[-1]}; phases with h>=6: {sum(1 for v in seg if v >= 6)}")
            pos += k + (2 if q == 3 else 1)
        print("  height at the terminal:", prof[J])
        print("  profile:", ''.join(chr(48 + v) if v < 10 else chr(55 + v) for v in prof))
    return prof, budget


if __name__ == "__main__":
    spec = [tuple(int(v) for v in p.split(',')) for p in sys.argv[1].split()]
    q = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    c = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    run(spec, q, c)
