"""5x+1 control: one-orientation counts of the depth-1 pair P = 2n, Q = 2n+1 for f = [orbit visits 1].

An orbit that exceeds n * 2^60 counts as not visiting 1 (heuristic escape cap).  Prints, per octave [X, 2X),
n10 = #{f(2n)=1, f(2n+1)=0}, n01 the reverse, and their shares of X.  Stdlib; reuses mazur_worlds.visits.
"""

from __future__ import annotations

import sys

from mazur_worlds import make_t, visits


def main() -> None:
    m, d, jmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    t = make_t(m, d)
    memo: dict[int, bool] = {}
    cap = 2 ** (jmax + 6)
    for j in range(6, jmax + 1):
        X = 2**j
        n10 = n01 = 0
        for n in range(X, 2 * X):
            a = visits(2 * n, 1, t, memo, cap, 2 * n * 2**60)
            b = visits(2 * n + 1, 1, t, memo, cap, (2 * n + 1) * 2**60)
            n10 += a and not b
            n01 += b and not a
        print(
            f"{m}x{d:+d} X=2^{j}: n10={n10} ({n10 / X:.4f}) n01={n01} ({n01 / X:.4f})",
            flush=True,
        )


if __name__ == "__main__":
    main()
