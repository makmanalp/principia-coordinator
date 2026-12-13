"""Leaf-count estimator: size a forest before launching it (`./p affine estimate CONFIG`).

A walk picks binary digits of t uniformly from the root until the arms join (a leaf at depth D), the limit is hit, or
the walk leaves the domain (classes or hull).  A leaf of depth d is reached with probability 2^-d, so 2^D (0 outside
the domain) is an unbiased estimate of the number of leaves, and 2^(D+1) - 1 of the number of nodes visited.  Walks
that hit the limit count 2^limit (a lower bound for their subtree) and are reported: if there are any, the forest is
not expected to close.  The interval is mean +- 1.96 standard errors (normal approximation); the distribution is
heavy-tailed, so it is a sizing tool, not a bound.
Idea from DreamingOfClouds, collatz-ray40-witness (est.py / ds.c random-path sampler), read as specification only;
own code (Cannoli5).
"""
from __future__ import annotations

import math
import random

from .forest import in_domain


def walk(L, limit, rng, classes=None):
    """one random walk: (depth or None outside the domain, open?)."""
    cur = [(a, k) for a, k, c in L]
    comp = [c for a, k, c in L]
    par = {}

    def find(x):
        while par.get(x, x) != x:
            par[x] = par.get(par[x], par[x])
            x = par[x]
        return x
    res = 0
    for d in range(limit + 1):
        if find(0) == find(1):
            return d, False
        if d == limit:
            return limit, True
        bit = rng.getrandbits(1)
        res |= bit << d
        if not in_domain(res, d + 1, classes):
            return None, False
        seen, nxt, ncomp = {}, [], []
        for (a, k), c in zip(cur, comp):
            if bit:
                a += 3 ** k
            if a & 1:
                a, k = (3 * a + 1) >> 1, k + 1
            else:
                a >>= 1
            j = seen.get((a, k))
            if j is None:
                seen[(a, k)] = len(nxt)
                nxt.append((a, k))
                ncomp.append(c)
            else:
                x, y = find(ncomp[j]), find(c)
                if x != y:
                    par[x] = y
        cur, comp = nxt, ncomp
    return limit, True


def _ci(xs):
    n = len(xs)
    m = sum(xs) / n
    var = sum((x - m) ** 2 for x in xs) / (n - 1) if n > 1 else 0.0
    se = math.sqrt(var / n)
    return m, se, (max(0.0, m - 1.96 * se), m + 1.96 * se)


def estimate(L, limit, n=1000, seed=1, classes=None):
    """dict with leaf and node estimates (mean, se, 95% interval), depth histogram, open and outside counts."""
    rng = random.Random(seed)
    leaves, nodes, hist, nopen, nout = [], [], {}, 0, 0
    for _ in range(n):
        d, op = walk(L, limit, rng, classes)
        if d is None:
            nout += 1
            leaves.append(0.0)
            nodes.append(0.0)
            continue
        nopen += op
        hist[d] = hist.get(d, 0) + 1
        leaves.append(float(1 << d))
        nodes.append(float((1 << (d + 1)) - 1))
    lm, lse, lci = _ci(leaves)
    nm, nse, nci = _ci(nodes)
    top = max(leaves) / sum(leaves) if sum(leaves) else 0.0
    return {"walks": n, "seed": seed, "leaves": lm, "leaves_se": lse, "leaves_ci95": lci, "nodes": nm,
            "nodes_se": nse, "nodes_ci95": nci, "open_walks": nopen, "outside_walks": nout,
            "depths": dict(sorted(hist.items())), "largest_walk_share": top}


def report(e):
    lo, hi = e["leaves_ci95"]
    out = ["walks %d (seed %d): leaves ~ %.4g  (se %.3g, 95%% CI %.4g .. %.4g, ~2^%.1f)" % (
        e["walks"], e["seed"], e["leaves"], e["leaves_se"], lo, hi, math.log2(e["leaves"]) if e["leaves"] else 0),
        "nodes ~ %.4g (se %.3g); depth histogram %s" % (e["nodes"], e["nodes_se"], e["depths"])]
    if e["outside_walks"]:
        out.append("%d walks left the domain (counted 0)" % e["outside_walks"])
    if e["open_walks"]:
        out.append("WARNING: %d walks hit the limit: the forest is not expected to close at this limit" % e["open_walks"])
    if e["largest_walk_share"] > 0.2:
        out.append("note: one walk carries %.0f%% of the estimate (heavy tail); raise --n" % (100 * e["largest_walk_share"]))
    return "\n".join(out)
