#!/usr/bin/env python3 -I
"""Compact table from comp_cert.py JSON files (Dingus43).  usage: summarize_A.py logs/A_*.json"""
import json
import sys
for f in sys.argv[1:]:
    R = json.load(open(f))
    sizes = sorted(int(k) for k in R[0]["shuffled_mean"])
    fb = sum(r["false_buyers"] for r in R)
    print("%s: %d worlds, %d world points, %d false buyers; component test fires at the full pool: %d" % (R[0]["pool"], len(R), sum(r["points"] for r in R), fb, sum(r["full_pool_fires"] for r in R)))
    print("   share of false buyers certified, mean over shuffles (truth test / component test), by pool size k:")
    line = []
    for k in sizes:
        n1 = sum(r["shuffled_mean"][str(k)][0] for r in R) / fb
        a = sum(r["shuffled_mean"][str(k)][1] for r in R) / fb
        line.append("k=%d: %.1f%% / %.1f%%" % (k, 100 * n1, 100 * a))
    print("   " + "; ".join(line))
    for r in R:
        last = lambda i: max([k for k in sizes if r["shuffled_mean"][str(k)][i] > 0], default=0)
        print("   d=%d: false buyers %d of %d, cycles/point %.1f; last k with a hit: truth %d, component %d" % (r["d"], r["false_buyers"], r["points"], r["mean_cycles"], last(0), last(1)))
