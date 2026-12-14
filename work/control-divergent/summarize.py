#!/usr/bin/env python3
"""Tables for MEMO.md from out/*.json.  Stdlib only."""
import json, glob, os
here = os.path.dirname(os.path.abspath(__file__))
runs = [json.load(open(f)) for f in sorted(glob.glob(os.path.join(here, "out", "*.json")))]
print("open measure by level (R), runaway part in brackets at the last level")
for r in runs:
    rows = r["rows"]; L = rows[-1][0]
    pick = [l for l in (4, 8, 10, 12, 14, 16, 18, 20) if l <= L]
    if L not in pick: pick.append(L)
    s = "  ".join("L%d %.4f" % (l, rows[l][4]) for l in pick)
    print("%-7s %-5s F=%-4s C=%d | %s [run %.4f] | leaves %d open %d" % (r["map"], r["grammar"], r["F"], r["C"], s, rows[-1][5], r["leaves"], r["open"]))
print()
tot = fail = 0
for r in runs:
    a = r.get("audit") or {}
    tot += a.get("replay", [0, 0])[0]; fail += a.get("replay", [0, 0])[1]
print("leaf identities replayed at integer, negative and rational points over all runs: %d, failures %d" % (tot, fail))
for r in runs:
    a = r.get("audit") or {}
    if "pairs" in a:
        p = a["pairs"]; g = lambda k: p.get(k, 0)
        print("%-7s %-5s F=%-4s C=%d | closed: true-cyc %d, true-div %d, false %d | open: true-cyc %d, true-div %d, false %d | ends %s | base_max %s" % (
            r["map"], r["grammar"], r["F"], r["C"],
            g("merge_true_cyc") + g("relay_true_cyc"), g("merge_true_div") + g("relay_true_div"), g("merge_false") + g("relay_false"),
            g("open_true_cyc"), g("open_true_div"), g("open_false"), json.dumps(a["chain_ends"], sort_keys=True), a.get("base_max")))
    elif "desc" in a:
        print("%-7s desc | %s" % (r["map"], json.dumps(a["desc"], sort_keys=True)))
