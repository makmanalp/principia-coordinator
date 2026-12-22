"""Pandoro328: slow stdlib reference for scan.c (alfredrossi part 14, n-efa965fbf2).

Future test done a DIFFERENT way from scan.c: forward search on residues mod 2^(a_16 - a_j)
(D_{j+1} = (3 D_j + eta_j) / 2^{b_j}, eta_j in {-1,0,1}, sign rule at b_j = 1), which decides
exactly whether some integer path D_0..D_16 exists with D_0 = d (mod 2^25).
Past test: direct backward rounding from d over dates -1..-235.
Usage: python3 -I ref.py LO HI   -> depth histogram (same format keys as scan.c).
"""

import sys

S, K = 114208327604, 72057431991
LP, LF = 235, 16


def a(j: int) -> int:
    return (j * S) // K


B = {j: a(j + 1) - a(j) for j in range(-LP, LF)}


def future_ok(d: int) -> bool:
    # DFS over (j, D_j mod 2^(a_LF - a_j), eta_{j-1})
    stack = [(0, d % (1 << (a(LF) - a(0))), 0)]
    while stack:
        j, x, prev = stack.pop()
        if j == LF:
            return True
        b = B[j]
        mod = 1 << (a(LF) - a(j))
        for eta in (-1, 0, 1):
            # sign rule on the pair (eta_{j-1}, eta_j) applies when b_{j-1} == 1
            if j > 0 and B[j - 1] == 1 and prev * eta == -1:
                continue
            v = 3 * x + eta
            if v % (1 << b):
                continue
            stack.append((j + 1, (v >> b) % (mod >> b), eta))
    return False


def past_depth(d: int) -> int:
    n, last = d, 0
    for k, j in enumerate(range(-1, -LP - 1, -1)):
        u = n << B[j]
        m = (u + 1) // 3
        eta = u - 3 * m
        if B[j] == 1 and eta * last == -1:
            return k
        n, last = m, eta
    return LP


def main() -> None:
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    hist = [0] * (LP + 1)
    notf = 0
    surv = []
    for d in range(lo, hi):
        if not future_ok(d):
            notf += 1
            continue
        s = past_depth(d)
        hist[s] += 1
        if s == LP:
            surv.append(d)
    print("fail future", notf)
    cum = 0
    for s in range(LP, -1, -1):
        cum += hist[s]
        if s in (0, 1, 13, 23, 105, 200, 235) or s % 25 == 0:
            print(f"reach>={s} {cum}")
    print("survivors:", *surv)


if __name__ == "__main__":
    main()
