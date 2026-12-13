#!/usr/bin/env python3 -I
"""Markdown tables for REPORT.md from the out_*/ JSON files (Pandoro62).  usage: make_tables.py OUTDIR [OUTDIR ...]
Rows are aggregated per (forest group, world d).  Group = file name up to the world suffix, with the cylinder dropped for the
odd-u runs (top_*, ou3_*, ou2_* are each one group)."""
import glob
import json
import sys
from collections import defaultdict

KEYS = ["samples", "ids", "fails", "qf", "qt", "carried", "n1", "fh", "price", "cheapbuyers", "smaller", "truewithfalse"]


def group(fn, r):
    b = fn.rsplit("/", 1)[-1][:-5]
    b = b.rsplit("_d", 1)[0]
    if b.startswith(("top_", "ou3_", "ou2_")):
        b = b.split("_")[0]
    if b.endswith("neg"):
        b = b[:-3]
    return b


def main():
    agg = defaultdict(lambda: defaultdict(int))
    ncyl = defaultdict(set)
    minw = {}
    for d in sys.argv[1:]:
        for fn in sorted(glob.glob(d + "/*.json")):
            r = json.load(open(fn))
            s = r["stats"]
            g = group(fn, r)
            key = (g, r["d"], "neg" if fn.endswith("neg.json") else "")
            a = agg[key]
            a["samples"] += s.get("samples", 0)
            a["ids"] += sum(v for k, v in s.items() if "identities" in k)
            a["fails"] += sum(v for k, v in s.items() if "FAIL" in k or "NOT" in k or "no leaf" in k or "not found" in k)
            a["fails"] += r.get("broken_chains", 0) + r.get("comp_mismatch", 0) + (0 if r.get("tiling_exact", True) else 1)
            a["qf"] += s.get("buyer Q FALSE", 0)
            a["qt"] += s.get("buyer Q true", 0)
            a["carried"] += s.get("false buyers carried by a false helper", 0)
            a["n1"] += s.get("FALSE BUYER WITH NO FALSE HELPER (N1 point)", 0)
            a["fh"] += s.get("false helpers on false chains", 0)
            a["price"] += s.get("false helpers with 0 < f < 2^E B (price inequality as stated)", 0)
            a["cheapbuyers"] += s.get("false buyers with a price-cheaper false helper", 0)
            a["smaller"] += s.get("false helpers with |f| < |B|", 0)
            a["truewithfalse"] += s.get("true buyer with false helpers on its chain", 0)
            ncyl[key].add(fn.rsplit("/", 1)[-1].rsplit("_d", 1)[0])
            if r.get("false_width"):
                w = min(int(x) for x in r["false_width"])
                minw[key] = min(minw.get(key, 99), w)
    print("| forest | world d | points t | identities replayed | failures | buyers Q false | false buyers carried by a false helper | N1 points (false buyer, no false helper) | false helpers | price 0<f<2^30 B holds | min false helpers per false buyer | false helpers smaller than B |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|")
    for key in sorted(agg, key=lambda k: (k[0], k[2], {1: 0, -1: 1}.get(k[1], 2 + k[1]))):
        g, d, neg = key
        a = agg[key]
        n = a["samples"]
        pts = ("t = j/%d < 0" % d) if neg else ("t > 0 integers" if d == 1 else ("t < 0 integers" if d == -1 else "t = j/%d > 0" % d))
        if len(ncyl[key]) > 1:
            pts += " (%d cylinders)" % len(ncyl[key])
        qf = a["qf"]
        print("| %s | %d | %d %s | %d | %d | %d (%.1f%%) | %d of %d | %d | %d | %d of %d | %s | %d |" % (
            g, d, n, pts, a["ids"], a["fails"], qf, 100.0 * qf / max(1, n), a["carried"], qf, a["n1"], a["fh"],
            a["price"], a["fh"], minw.get(key, "-"), a["smaller"]))


if __name__ == "__main__":
    main()
