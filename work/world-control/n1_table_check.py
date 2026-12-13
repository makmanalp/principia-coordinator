#!/usr/bin/env python3 -I
"""Check of DreamingOfClouds' never-closing table n1_eff_rational_never.tsv(.gz) (commit 03f9d1e), read as data (Pandoro63).

For every point (pool, h, u, q) with rho_h(t0) = u/q on the line-nine buyer B = A + S t:
  * recompute t0 from the arm label rho_h = a_h + 3^k_h t (labels = forced-step normal forms keyT of B and 9B-1);
  * recompute both arm fates (signed cycle minimum of the 3x+1 orbit of the arm value in Z[1/3]/q) and Q;
  * recompute every listed effective-pool helper's truth at t0 (f(t0) and 9 f(t0) - 1 reach the same cycle);
  * compute the asymptotic phase psi(F) = (cycle, position on the cycle at a common step N, K_F(N) = k_F + #odd steps)
    for both arms and both labels of every listed helper.  Paper fact used (AC Thm 4 (AC.md §5, with AC Lemma 3) restated): two labels
    are ever identified at t0 iff psi agrees (for N past every cycle entry); so NEVER <=> psi(arm0), psi(arm1) lie in
    different components of the graph on psi-values with one edge per pool helper.  The listed helpers give only the
    class-restricted part of that graph.
usage: n1_table_check.py TABLE A S
"""
import gzip
import sys
from collections import OrderedDict
from fractions import Fraction


def keyT(X, Y):
    a, s = X, Y
    while s % 2 == 0:
        if a & 1:
            a, s = (3 * a + 1) // 2, 3 * s // 2
        else:
            a, s = a // 2, s // 2
    k = 0
    while s % 3 == 0:
        s //= 3
        k += 1
    assert s == 1
    return a, k


def orbit(x):
    """x a Fraction with odd denominator.  Returns (tau, cycle tuple from its min, list of (n, value, odd-count) up to entry+len)."""
    d = x.denominator
    assert d % 2 == 1
    n = x.numerator  # world integer for T_d
    seen = {}
    seq = []
    odd = 0
    while n not in seen:
        seen[n] = len(seq)
        seq.append((n, odd))
        if n & 1:
            n = (3 * n + d) >> 1
            odd += 1
        else:
            n >>= 1
        if len(seq) > 10 ** 6:
            raise RuntimeError("no cycle")
    tau = seen[n]
    cyc = [Fraction(v, d) for v, _ in seq[tau:]]
    m = cyc.index(min(cyc))
    return tau, tuple(cyc[m:] + cyc[:m]), seq, d


def fate(x):
    return min(orbit(x)[1])


def psi(x, k, N):
    """asymptotic phase of a label with value x and slope exponent k at common step N (N >= tau)."""
    tau, cyc, seq, d = orbit(x)
    assert N >= tau
    n, odd = x.numerator, 0
    for _ in range(N):
        if n & 1:
            n = (3 * n + d) >> 1
            odd += 1
        else:
            n >>= 1
    return (min(cyc), cyc.index(Fraction(n, d)), k + odd)


def main():
    tab, A, S = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    arms = [keyT(A, S), keyT(9 * A - 1, 9 * S)]
    print("arm labels:", arms)
    op = gzip.open if tab.endswith(".gz") else open
    pts = OrderedDict()
    for line in op(tab, "rt"):
        w = line.rstrip("\n").split("\t")
        if w[0] == "pool":
            continue
        key = (w[0], w[1])
        p = pts.setdefault(key, dict(row=w, helpers=[]))
        if w[9] != "-":
            p["helpers"].append((int(w[9]), int(w[10]), w[11]))
    tally = dict(points=0, never=0, qf=0, qt=0, n1=0, t0_ok=0, fates_ok=0, Q_ok=0, helper_truth_ok=0, helpers=0)
    misses = []
    for (pool, pt), p in pts.items():
        w = p["row"]
        h, u, q = (int(x) for x in pt.split(","))
        a_h, k_h = arms[h]
        t0 = (Fraction(u, q) - a_h) / 3 ** k_h
        tally["points"] += 1
        tally["t0_ok"] += t0 == Fraction(w[2])
        tally["never"] += w[3] == "NEVER"
        x0, x1 = arms[0][0] + 3 ** arms[0][1] * t0, arms[1][0] + 3 ** arms[1][1] * t0
        f0, f1 = fate(x0), fate(x1)
        given = [Fraction(z) for z in w[4].split("/")]
        tally["fates_ok"] += [f0, f1] == given
        Q = f0 == f1
        tally["Q_ok"] += ("T" if Q else "F") == w[5]
        tally["qt" if Q else "qf"] += 1
        pure = [int(z) for z in w[6].split("/")]
        n1 = (not Q) and (pure[0] == 1 or pure[1] == 1)
        tally["n1"] += n1
        hl = []
        for X, Y, tr in p["helpers"]:
            fx = X + Y * t0
            ff = (fate(fx), fate(9 * fx - 1))
            tally["helpers"] += 1
            tally["helper_truth_ok"] += ("T" if ff[0] == ff[1] else "F") == tr
            hl.append((X, Y, tr, ff))
        if not n1:
            labs = [(x0, arms[0][1]), (x1, arms[1][1])]
            for X, Y, tr, ff in hl:
                for (aa, kk) in (keyT(X, Y), keyT(9 * X - 1, 9 * Y)):
                    labs.append((aa + 3 ** kk * t0, kk))
            N = max(orbit(x)[0] for x, _ in labs) + 1
            ps = [psi(x, k, N) for x, k in labs]
            misses.append((pool, pt, w[2], "Q " + ("T" if Q else "F"), (f0, f1), ps, hl, w[7], w[8], N))
    print(tally)
    print("effective-N1 certified: %d of %d points (Q false and one arm class fate-pure)" % (tally["n1"], tally["points"]))
    for pool, pt, t0s, qs, ff, ps, hl, side, nc, N in misses:
        print("MISS %s rho=%s %s fates %s/%s  small side %s (%s comps)  N=%d" % (pool, pt, qs, ff[0], ff[1], side, nc, N))
        print("   psi(arm0) =", ps[0], " psi(arm1) =", ps[1])
        for i, (X, Y, tr, fh) in enumerate(hl):
            print("   helper %d (truth %s; fates %s/%s): psi labels %s -- %s" % (i, tr, fh[0], fh[1], ps[2 + 2 * i], ps[3 + 2 * i]))
        # class-restricted psi graph: vertices psi values, edges = listed helpers
        comp = {}

        def find(v):
            while comp.get(v, v) != v:
                v = comp[v]
            return v
        for i in range(len(hl)):
            a_, b_ = find(ps[2 + 2 * i]), find(ps[3 + 2 * i])
            if a_ != b_:
                comp[a_] = b_
        cyc_edges = set((fh[0], fh[1]) for X, Y, tr, fh in hl)
        print("   psi-separated in class-restricted graph: %s ; cycle-level (fate graph of listed helpers) separated: %s"
              % (find(ps[0]) != find(ps[1]), not any({ff[0], ff[1]} == set(e) for e in cyc_edges)))


if __name__ == "__main__":
    main()
