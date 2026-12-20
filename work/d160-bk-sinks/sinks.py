"""Universal-arrow graph and its sinks at one (P,K), both rows, fast path (norm filter + one ring product).

w -> w* (row) iff f_w | f_w* in A_row = Z[1/6][S]/(S^n - rho^P).  Necessary: q(w) | q(w*), q = 6-free part of the
norm (det M).  Exact test: h*(S) x_w(S) = 0 mod q, where M_w x_w = d e_0 and h*(S) = sum_i u*_i S^(n-1-i).
A SINK is a word from which no chain of arrows (odd and even rows mixed) reaches a word of smaller cycle minimum.
usage: sinks.py P K [outfile]        Stdlib, exact integers.  Self-check against the slow path: selftest.py.
"""
from __future__ import annotations

import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ringlib import bareiss_solve, minimum, strip6, useq, words


def row_arrows(ws: list[str], P: int, K: int, row: str, log) -> tuple[list[int], dict[int, list[int]], list[int]]:
    n = K if row == "odd" else P - K
    t0 = time.time()
    qs: list[int] = []
    xs: list[list[int]] = []
    hs: list[list[int]] = []
    for w in ws:
        u = useq(w, row, 2 * n)
        d, x = bareiss_solve([[u[i + j] for j in range(n)] for i in range(n)])
        q = strip6(d)  # q = 0: f_w is a zero divisor (possible only when gcd(n, P) > 1); no out-arrows computed
        qs.append(q)
        xs.append([v % q for v in x] if q > 1 and x is not None else [])
        hs.append(u[:n][::-1])  # h_k = u_{n-1-k}: coefficient of S^k
    log(f"  {row}: norms done in {time.time() - t0:.1f}s; unit words {sum(1 for q in qs if q == 1)}")
    order = sorted(range(len(ws)), key=lambda i: qs[i])
    units = [i for i in order if qs[i] == 1]
    sing = [i for i in order if qs[i] == 0]
    nonunit = [i for i in order if qs[i] > 1] + sing  # singular words last: targets only
    nq = [qs[i] for i in nonunit]
    nsrc = len(nonunit) - len(sing)
    log(f"  {row}: singular words (zero divisors, treated as having no out-arrow) {len(sing)}")
    succ: dict[int, list[int]] = {}
    cand = hit = 0
    t0 = time.time()
    for k, tgt in enumerate(nonunit):
        qt = nq[k]
        # sources with q <= qt (ties included, both directions get tested from their own turn)
        hi = k
        while hi + 1 < len(nq) and nq[hi + 1] == qt:
            hi += 1
        hi = min(hi, nsrc - 1)
        srcs = [nonunit[i] for i in range(hi + 1) if not qt % nq[i] and nonunit[i] != tgt]
        if not srcs:
            continue
        h = hs[tgt]
        for s in srcs:
            cand += 1
            q = qs[s]
            x = xs[s]
            rp = pow(2, P, q) if row == "odd" else pow(2, P, q) * pow(3, -P, q) % q
            ok = True
            for deg in range(n):  # coefficient of S^deg in h*x mod (S^n - rho^P)
                lo = sum(h[i] * x[deg - i] for i in range(deg + 1))
                hi2 = sum(h[i] * x[deg + n - i] for i in range(deg + 1, n))
                if (lo + rp * hi2) % q:
                    ok = False
                    break
            if ok:
                hit += 1
                succ.setdefault(s, []).append(tgt)
    log(f"  {row}: candidate pairs {cand}, arrows among non-units {hit}, {time.time() - t0:.1f}s")
    return qs, succ, units


def main() -> None:
    P, K = int(sys.argv[1]), int(sys.argv[2])
    out = open(sys.argv[3], "w") if len(sys.argv) > 3 else sys.stdout

    def log(s: str) -> None:
        print(s, file=out, flush=True)

    ws = words(P, K)
    N = len(ws)
    mins = [minimum(w) for w in ws]
    rank_order = sorted(range(N), key=lambda i: mins[i])
    rank = {i: r for r, i in enumerate(rank_order)}
    log(f"({P},{K}): {N} primitive words, D = {2**P - 3**K}")
    data = {}
    for row in ("odd", "even"):
        data[row] = row_arrows(ws, P, K, row, log)
    # best reachable rank, per row and for the union
    res = {}
    for label, rows in (("odd", ("odd",)), ("even", ("even",)), ("union", ("odd", "even"))):
        best = [rank[i] for i in range(N)]
        unit_set = set()
        for r in rows:
            unit_set |= set(data[r][2])
        changed = True
        while changed:
            changed = False
            gmin = min(best)
            for i in range(N):
                b = best[i]
                if i in unit_set:
                    b = min(b, gmin)
                for r in rows:
                    for j in data[r][1].get(i, ()):
                        if best[j] < b:
                            b = best[j]
                if b < best[i]:
                    best[i] = b
                    changed = True
        sinks = [i for i in range(N) if best[i] == rank[i]]
        res[label] = (best, sinks)
        log(f"{label}: sinks {len(sinks)} of {N} ({100 * len(sinks) / N:.2f}%), reducible {N - len(sinks)}; "
            f"units {len(unit_set)}; arrows among non-units "
            f"{sum(len(v) for r in rows for v in data[r][1].values())}")
    best, sinks = res["union"]
    sset = set(sinks)
    top = rank_order[::-1]
    first_sink = next(r for r, i in enumerate(top) if i in sset)
    log(f"largest-minimum word: rank-from-top of first sink = {first_sink}; "
        f"max min = {float(mins[top[0]]):.6f}, largest sink min = {float(mins[top[first_sink]]):.6f}, "
        f"ratio = {float(mins[top[first_sink]] / mins[top[0]]):.6f}")
    log("top 12 words by minimum (word, min, sink?, best reachable rank):")
    for i in top[:12]:
        log(f"  {ws[i]} {float(mins[i]):.5f} {'SINK' if i in sset else 'red'} -> rank {best[i]}")
    log("non-sinks by rank decile (0 = least minima): " + str([
        sum(1 for i in range(N) if i not in sset and rank[i] * 10 // N == dec) for dec in range(10)]))
    for row in ("odd", "even"):
        qs, succ, units = data[row]
        log(f"{row} unit words: " + " ".join(f"{ws[i]}(r{rank[i]})" for i in units[:20]))
        small = sorted((qs[i], ws[i], len(succ.get(i, ()))) for i in range(N) if 1 < qs[i] < 10**6)[:15]
        log(f"{row} smallest non-unit norms (q, word, out-arrows): {small}")
    log("REDUCIBLE " + " ".join(ws[i] for i in range(N) if i not in sset))


main()
