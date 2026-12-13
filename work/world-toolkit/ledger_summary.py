#!/usr/bin/env python3 -I
"""Summary of ledger.tsv (Dingus43).  usage: ledger_summary.py ledger.tsv"""
import sys
rows = [l.rstrip("\n").split("\t") for l in open(sys.argv[1])][1:]
for sign in ("+1", "-1"):
    R = [r for r in rows if r[1] == sign]
    two = [r for r in R if int(r[3]) >= 2]
    one = [r for r in R if int(r[3]) == 1]
    zero = [r for r in R if int(r[3]) == 0]
    found = [r for r in R if r[5] != "-"]
    nof = [r for r in two if r[5] == "-"]
    print("sign %s: worlds %d; primitive cycles seen: 0 in %d, 1 in %d, >=2 in %d; false caller found in %d; >=2 cycles but none found below cap: %s"
          % (sign, len(R), len(zero), len(one), len(two), len(found), ",".join(r[0] for r in nof) or "none"))
    if found:
        bx = max(found, key=lambda r: abs(float(r[6])))
        bn = max(found, key=lambda r: abs(int(r[5])))
        print("  largest least false caller by x: d=%s n0=%s x0=%s labels %s/%s; by numerator: d=%s n0=%s" % (bx[0], bx[5], bx[6], bx[7], bx[8], bn[0], bn[5]))
        print("  top 8 by |x0|: " + "; ".join("d=%s x0=%s" % (r[0], r[6]) for r in sorted(found, key=lambda r: -abs(float(r[6])))[:8]))
        print("  max orbit bits in the certificates: %d; max pre-period %d" % (max(max(int(r[11]), int(r[12])) for r in found), max(max(int(r[9]), int(r[10])) for r in found)))
        h = [r for r in found if r[14] != "-"]
        hx = max(h, key=lambda r: abs(float(r[15])))
        print("  height-one family x = 82 mod 576: false caller found in %d of %d; largest least: d=%s x0=%s (n0=%s); not found below cap: %s"
              % (len(h), len(found), hx[0], hx[15], hx[14], ",".join(r[0] for r in found if r[14] == "-") or "none"))
    top = sorted(R, key=lambda r: -int(r[3]))[:12]
    print("  most primitive cycles: " + "; ".join("d=%s:%s" % (r[0], r[3]) for r in top))
