#!/usr/bin/env python3 -I
"""Tables from world_replay_full.py JSONL outputs (Pandoro63).  usage: make_tables_full.py NAME=FILE.jsonl [...]"""
import json
import sys
from collections import Counter, defaultdict


def main():
    cov = []
    rows = []
    for arg in sys.argv[1:]:
        name, fn = arg.split("=", 1)
        recs = [json.loads(l) for l in open(fn)]
        bad = Counter()
        sym = Counter()
        w = defaultdict(Counter)
        minw = {}
        cyl_bad = []
        clipped = 0
        for r in recs:
            for k, v in r["bad"].items():
                bad[k] += v
            if r["bad"]:
                cyl_bad.append(r["cyl"])
            sym.update(r.get("sym", {}))
            clipped += r.get("clipped", 0)
            for d, x in r.get("worlds", {}).items():
                w[int(d)].update(x["stats"])
                if x["width"]:
                    m = min(int(k) for k in x["width"])
                    minw[int(d)] = min(minw.get(int(d), 99), m)
        cov.append("| %s | %d | %d | %d | %d | %d | %s | %s |" % (
            name, len(recs), sum(r["leaves"] for r in recs), sym["hops"], sym["leaves"], clipped,
            dict(bad) or "none", ",".join(cyl_bad[:5]) or "-"))
        for d in sorted(w, key=lambda d: {1: 0, 7: 1, -1: 2}.get(d, 3 + d)):
            s = w[d]
            n = s["samples"]
            fails = sum(v for k, v in s.items() if k.startswith("FAIL"))
            pts = "t > 0 integers" if d == 1 else ("t < 0 integers" if d == -1 else "t = j/%d > 0" % d)
            rows.append("| %s | %d%s | %d %s | %d | %d | %d | %d (%.1f%%) | %d of %d | %d | %d | %d of %d | %s | %d |" % (
                name, d, " (control)" if d in (1, 7) else "", n, pts, s["leaves hit"], s["identities"], fails,
                s["qf"], 100.0 * s["qf"] / max(1, n), s["carried"], s["qf"], s["N1"], s["fh"], s["price"], s["fh"],
                minw.get(d, "-"), s["smaller"]))
    print("Coverage and structure (every leaf, every hop replayed as a class identity of affine forms):\n")
    print("| package | cylinders | leaves | hops replayed symbolically | leaves replayed | leaves clipped to cylinder | structural/symbolic failures | cylinders with a flag |")
    print("|---|---|---|---|---|---|---|---|")
    print("\n".join(cov))
    print("\nWorld control (stratified: fixed number of points per cylinder per world):\n")
    print("| package | world d | points | leaves hit | identities replayed (exact integers) | failures | buyers Q false | false buyers carried by a false helper on their chain | N1 points | false helpers | price 0<f<2^30 B holds | min false helpers per false buyer | false helpers smaller than B |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    print("\n".join(rows))


if __name__ == "__main__":
    main()
