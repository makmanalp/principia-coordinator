#!/usr/bin/env python3 -I
"""N1 / never-closes test at one 2-adic point (Pandoro62, own code, stdlib).

Given a helper pool H (affine forms f = X + Y t, X Y in the first two tab-separated columns), a buyer B = A + S t and a world
point t0 = j/d (d odd, 3 does not divide d), report Q at the buyer (B(t0) and 9B(t0)-1 enter the same T_d cycle, computed on
the world integers d*B(t0)) and the number of helpers f in H with Q(f(t0)) false.

Paper (L1 contrapositive, see REPORT.md section 3): if Q(B(t0)) is false and no helper of H is false at t0, then no cylinder
containing t0 closes over H at any depth, in any forest whose leaf certificates are forced-step identities (helper arms and
same-clock label merges).  The converse is not claimed.

usage: n1_check.py POOL A S d j [j ...]
"""
import sys
import gzip


def make_label(d):
    memo = {}

    def label(n):
        path, seen, x = [], {}, n
        for _ in range(10 ** 6):
            if x in memo:
                lab = memo[x]
                break
            if x in seen:
                lab = min(path[seen[x]:], key=abs)
                break
            seen[x] = len(path)
            path.append(x)
            x = (3 * x + d) >> 1 if x & 1 else x >> 1
        else:
            raise RuntimeError("no cycle within 10^6 steps")
        for y in path:
            if abs(y) < (1 << 20):
                memo[y] = lab
        return lab
    return label


def main():
    pool, A, S, d = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    js = [int(x) for x in sys.argv[5:]]
    op = gzip.open if pool.endswith(".gz") else open
    H = []
    for line in op(pool, "rt"):
        w = line.split("\t")
        if w[0].lstrip("-").isdigit():
            H.append((int(w[0]), int(w[1])))
    label = make_label(d)
    for j in js:
        nB = d * A + S * j
        qb = label(nB) == label(9 * nB - d)
        nf = 0
        for X, Y in H:
            lo = d * X + Y * j
            if label(lo) != label(9 * lo - d):
                nf += 1
        verdict = "Q true" if qb else ("Q FALSE, %d false helpers in pool" % nf if nf else "Q FALSE and NO false helper in pool: N1 point (never closes over this pool)")
        print("t = %d/%d  pool %d  %s" % (j, d, len(H), verdict))


if __name__ == "__main__":
    main()
