#!/usr/bin/env python3
"""Actual tables vs the first/last-hop measure bound: 3-adic measure of leaves whose first (last) hop has
slope ratio <= 2^b, the depth profile, the leaves forcing the maximum, and small-ratio calls."""
import sys, csv, collections
from fractions import Fraction as Fr
for st in (1, 2, 3, 4):
    rows = list(csv.DictReader(open(f"{sys.argv[1]}/calls_stage{st}.tsv"), delimiter="\t"))
    by = collections.OrderedDict()
    for r in rows: by.setdefault(r["leaf"], []).append(r)
    depth = collections.Counter(len(k) for k in by)
    first = {b: Fr(0) for b in (0, 1, 2, 4, 8)}; last = dict(first); allc = dict(first)
    for leaf, hs in by.items():
        mu = Fr(1, 3 ** len(leaf))
        f = float(hs[0]["log2_slope_ratio"]); l = float(hs[-1]["log2_slope_ratio"]); mx = max(float(h["log2_slope_ratio"]) for h in hs)
        for b in first:
            if f <= b: first[b] += mu
            if l <= b: last[b] += mu
            if mx <= b: allc[b] += mu
    small = collections.Counter(r["log2_slope_ratio"] for r in rows if float(r["log2_slope_ratio"]) < 3)
    hopn = collections.Counter(len(h) for h in by.values())
    worst = sorted(by.items(), key=lambda kv: -max(float(h["log2_slope_ratio"]) for h in kv[1]))[:3]
    print(f"stage {st}: leaves {len(by)} depth profile {dict(sorted(depth.items()))} hops/leaf min {min(hopn)} median {sorted(len(h) for h in by.values())[len(by)//2]} max {max(hopn)}")
    print("   measure of leaves with first-hop ratio<=2^b:", {b: round(float(v), 5) for b, v in first.items()})
    print("   measure of leaves with last-hop  ratio<=2^b:", {b: round(float(v), 5) for b, v in last.items()})
    print("   measure of leaves with ALL calls  ratio<=2^b:", {b: round(float(v), 5) for b, v in allc.items()})
    print("   calls with log2 slope ratio < 3:", dict(sorted(small.items(), key=lambda kv: float(kv[0]))))
    for leaf, hs in worst:
        h = max(hs, key=lambda h: float(h["log2_slope_ratio"]))
        print(f"   max leaf {leaf} const {hs[0]['leaf_const']} hops {len(hs)}: worst call hop {h['hop']} clock {h['clock']} w {h['w']} log2 ratio {h['log2_slope_ratio']}; first hop {hs[0]['log2_slope_ratio']} last hop {hs[-1]['log2_slope_ratio']}")
    # constant ratio vs slope ratio
    print("   calls where const ratio exceeds slope ratio by >0.01 bit:", sum(1 for r in rows if float(r["log2_const_ratio"]) > float(r["log2_slope_ratio"]) + 0.01),
          "| max log2 const ratio", max(float(r["log2_const_ratio"]) for r in rows))
