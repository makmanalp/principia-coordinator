"""Intrinsic undercut: merges inside the run after gap H (points rho_j, j = 1..K), independent of the continuation."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as R
from greedy import words_to


def rho(H: int, j: int) -> R:
    return -1 + R(3, 2) ** j * (1 - R(1, 2 ** H))


def intrinsic(H: int, K: int):
    best = (0, None, None)
    for j in range(0, K + 1):
        ws = words_to(rho(H, j), 3, 1, nmin=j + 3)
        for w in ws:
            g = len(w) - (j + 2)
            if g > best[0]:
                best = (g, j, w)
    return best


if __name__ == "__main__":
    a, b, K = (int(v) for v in sys.argv[1:4])
    for H in range(a, b + 1):
        g, j, w = intrinsic(H, K)
        core = None
        if w:
            # strip trailing ones-run representation: show word compactly
            core = ','.join(map(str, w)) if len(w) < 40 else ','.join(map(str, w[:30])) + ',...'
        print(H, g, j, core, flush=True)
