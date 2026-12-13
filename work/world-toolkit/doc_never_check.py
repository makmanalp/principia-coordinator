#!/usr/bin/env python3 -I
"""Component test on DreamingOfClouds' Q-false NEVER points that the truth test cannot see (Dingus43).
Input (data only): never-closing/n1_eff_rational_never.tsv.gz from github.com/DreamingOfClouds/collatz-ray40-witness
(one row per point and effective-pool helper X + Y t; t0 = p/q with q a power of 3; arm fates as listed by them).
For each point with listed helpers we recompute, exactly, the cycle of each helper arm at t0 and ask whether the listed
effective pool joins the buyer's two cycles.  usage: doc_never_check.py FILE.tsv.gz"""
import gzip
import sys
from fractions import Fraction
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from wt import World
from comp_cert import thresholds

NAME = {-136: -17, -10: -5, -1: -1, 1: 1}   # their fate = least signed element; ours = least |.| element
pts = {}
for line in gzip.open(sys.argv[1], "rt"):
    w = line.rstrip("\n").split("\t")
    if w[0] == "pool" or w[9] == "-":
        continue
    pts.setdefault((w[0], w[1], w[2], w[4], w[5]), []).append((int(w[9]), int(w[10]), w[11]))
for (pool, pt, t0, fates, q), hs in pts.items():
    t = Fraction(t0)
    W = World(t.denominator)
    edges = []
    for X, Y, truth in hs:
        m = t.denominator * X + Y * t.numerator
        l0, l1 = Fraction(W.label(m), t.denominator), Fraction(W.label(9 * m - t.denominator), t.denominator)
        assert (l0 == l1) == (truth == "T"), "truth value differs from theirs"
        edges.append((l0, l1))
    a0, a1 = (Fraction(NAME[int(x)]) for x in fates.split("/"))
    kf, kc = thresholds(edges, a0, a1)
    n = len(edges)
    print("%s point %s t0=%s buyer cycles %s/%s; %d effective helpers, edges %s; truth test %s; component test %s"
          % (pool, pt, t0, a0, a1, n, " ".join("%s~%s" % e for e in edges),
             "fires" if kf > n else "silent", "FIRES (arms not joined)" if kc > n else "silent (arms joined)"))
