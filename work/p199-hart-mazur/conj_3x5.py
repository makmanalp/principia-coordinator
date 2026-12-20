"""Exact conjugacy check: T5(c*y) == c*T1(y) for all 1 <= y < N, with T_d(x) = x/2 or (3x+d)/2.

c = 5 is the claim (3x+5 restricted to multiples of 5 is 3x+1); c = 7 is the mutated negative control.
Also checks 5 | T5(x) iff 5 | x (so multiples of 5 never reach 1 and only multiples of 5 reach 5).
"""

from __future__ import annotations

import sys


def t(x: int, d: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + d) // 2


def main() -> None:
    n = int(sys.argv[1])
    for c in (5, 7):
        bad = next((y for y in range(1, n) if t(c * y, 5) != c * t(y, 1)), None)
        print(
            f"c={c}: first failure y={bad}"
            + ("" if bad is None else f" (T5={t(c * bad, 5)}, c*T1={c * t(bad, 1)})")
        )
    bad5 = next((x for x in range(1, n) if (t(x, 5) % 5 == 0) != (x % 5 == 0)), None)
    print(f"5|T5(x) iff 5|x: first failure {bad5}")


if __name__ == "__main__":
    main()
