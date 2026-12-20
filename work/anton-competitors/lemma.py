"""Price-free sharpness test of the explicit cutoff in n-df8e4fdec7.

The cutoff step uses only: n = T^t w with w odd, r - j odd departures among the t steps,
t <= r + s, n != -1 and |n| < 2^(B+1-j), 0 <= j <= B. It claims this forces r < 3B + 2s + 2.
We enumerate all backward shortcut paths from every such n exactly and report
R*(B, s) = max (k + j) over them (k = odd departures), to compare with 3B + 2s + 2.
Also checks the inequality |n| >= 2^(floor(k/2) - (t-k)) on every path found.
"""

from __future__ import annotations

import argparse
import sys

sys.setrecursionlimit(10000)


def best_k(n: int, ebudget: int, check: list[int]) -> int:
    """Max odd count k over backward paths from n using at most ebudget even (doubling) steps,
    ending at an odd w whose first forward step is the last backward odd step. -1 if none.
    check[0] counts inequality violations, check[1] counts paths."""
    best = -1

    def rec(u: int, k: int, e: int, last_odd: bool) -> None:
        nonlocal best
        if last_odd:
            check[1] += 1
            t = k + e
            if abs(n) < 2 ** (k // 2 - (t - k)):
                check[0] += 1
            best = max(best, k)
        # odd predecessor p with (3p+1)/2 = u
        if (2 * u - 1) % 3 == 0:
            p = (2 * u - 1) // 3
            if p != u:  # u = -1 is excluded upstream
                rec(p, k + 1, e, True)
        if e < ebudget and u != 0:
            rec(2 * u, k, e + 1, False)

    rec(n, 0, 0, False)
    return best


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--B", type=int, nargs="+", default=list(range(1, 11)))
    ap.add_argument("--s", type=int, nargs="+", default=[0, 1, 2, 3])
    ap.add_argument("--sharp", action="store_true", help="use |n| < 2^B/3^j + 2^(B-1-j) (D <= B-1)")
    a = ap.parse_args()
    print("B\ts\tR*=max(k+j)\twitness(n,j,k)\tthreshold 3B+2s+2\tgap\tineq_viol/paths")
    for B in a.B:
        for s in a.s:
            chk = [0, 0]
            best, wit = -1, None
            for j in range(0, B + 1):
                bound = 2 ** (B + 1 - j)
                for n in range(-bound + 1, bound):
                    if n in (0, -1):
                        continue
                    if a.sharp and 3**j * abs(n) * 2 ** (j + 1) >= 2 ** (B + j + 1) + 3**j * 2**B:
                        continue
                    k = best_k(n, s + j, chk)
                    if k >= 1 and k + j > best:
                        best, wit = k + j, (n, j, k)
            thr = 3 * B + 2 * s + 2
            print(f"{B}\t{s}\t{best}\t{wit}\t{thr}\t{thr - best - 1}\t{chk[0]}/{chk[1]}")


if __name__ == "__main__":
    main()
