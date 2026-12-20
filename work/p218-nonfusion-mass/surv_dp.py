"""Exact surv t (1,2) of PairClockTail, by forward DP over the kernel states.

Statement-derived: `step` is transcribed from AffinePairAbsorptionKernel.step
(Lean, Collatz/Community/Ledger/AffinePairAbsorptionKernel.lean, lines 49-67),
with exact halving asserted. By PairClockApplications.same_survival,
#{i in [n, n+2^t) : T^(t+3)(8i+5) != T^(t+3)(8i+6)} = 2^t * surv t (1,2)
for every n >= 2^t; so for rows n in [2^k, 2^(k+1)) (8 such blocks, t = k-3)
the nonfusion count at clock k is 2^k * surv (k-3) (1,2) = 8 * live(k-3).

Usage: python3 -I surv_dp.py TMAX  -> lines "t live_count states"
"""

import sys


def half(z: int) -> int:
    assert z % 2 == 0, z
    return z // 2


def step(e: int, d: int, x_odd: bool) -> tuple[int, int]:
    if d % 2 == 0:
        if not x_odd:
            return (e, half(d))
        if e >= 0:
            return (e, half(3 * d + 1 - 3**e))
        k = -e - 1
        return (e, half(3 * d + 3 ** (k + 1) - 1))
    if not x_odd:
        if e >= 0:
            return (e + 1, half(3 * d + 1))
        if e == -1:
            return (0, half(d + 1))
        k = -e - 2  # e = negSucc (k+1)
        return (e + 1, half(d + 3 ** (k + 1)))
    if e == 0:
        return (-1, half(3 * d - 1))
    if e > 0:
        k = e - 1
        return (k, half(d - 3**k))
    return (e - 1, half(3 * d - 1))


def main() -> None:
    tmax = int(sys.argv[1])
    start = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (1, 2)
    dist: dict[tuple[int, int], int] = {start: 1}
    print(0, 1, 1, flush=True)
    for t in range(1, tmax + 1):
        new: dict[tuple[int, int], int] = {}
        for (e, d), c in dist.items():
            for b in (False, True):
                s = step(e, d, b)
                if s != (0, 0):
                    new[s] = new.get(s, 0) + c
        dist = new
        print(t, sum(dist.values()), len(dist), flush=True)


if __name__ == "__main__":
    main()
