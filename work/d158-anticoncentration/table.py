#!/usr/bin/env python3
"""Dingus158: summarise out/k<k>_b<b>.txt (exact counts from atoms.c) into table.md."""
import re, glob, os, math
here = os.path.dirname(os.path.abspath(__file__))
rows = {}
for f in glob.glob(os.path.join(here, "out", "k*_b*.txt")):
    m = re.search(r"k(\d+)_b(-?\d+)\.txt", f); k, b = int(m.group(1)), int(m.group(2))
    lines = open(f).read().splitlines()
    if lines:
        rows[(b, k)] = lines
def grab(lines, pat):
    return [re.search(pat, l) for l in lines if re.search(pat, l)]
out = []
names = {1: "3x+1", -1: "3x−1", 5: "3x+5"}
out.append("## A. Largest date atom, scaled by sqrt k (exact counts; w <= 16, both arms)\n")
out.append("| world | k | strict share x sqrt k | all rows: sqrt k max P(tau_w=s) | strict rows: sqrt k max P(tau_w=s given strict) | undecided |")
out.append("|---|---|---|---|---|---|")
for b in (1, -1, 5):
    for k in sorted(k for (bb, k) in rows if bb == b):
        L = rows[(b, k)]
        ss = re.search(r"sqrtk\*strict/rows=([\d.]+)", L[0]).group(1)
        a = grab(L, r"^AMAX all sqrtk\*max_\{w,s,arm\}P=([\d.]+) \((.*)\)")[0]
        s = grab(L, r"^AMAX strict sqrtk\*max_\{w,s,arm\}P=([\d.]+) \((.*)\)")[0]
        und = sum(int(x.group(1)) for x in grab(L, r"^F .*undecided=(\d+)"))
        out.append(f"| {names[b]} | {k} | {ss} | {a.group(1)} ({a.group(2)}) | {s.group(1)} ({s.group(2)}) | {und} |")
out.append("\n## A2. Per target, strict rows: sqrt k max_s P(tau_w = s given strict and hit) (atom normalised by the target's own mass)\n")
out.append("| world | k | arm x | arm y |")
out.append("|---|---|---|---|")
for b in (1, -1, 5):
    for k in sorted(k for (bb, k) in rows if bb == b):
        L = rows[(b, k)]
        cells = []
        for arm in "xy":
            g = grab(L, rf"^A strict arm={arm} w=(\d+) mass=([\d.]+) .*sqrtk\*maxP/mass=([\d.]+)\)")
            cells.append(", ".join(f"w={x.group(1)}: {x.group(3)} (mass {x.group(2)})" for x in g if int(x.group(1)) in (1, 5, 7, 16)))
        out.append(f"| {names[b]} | {k} | {cells[0]} | {cells[1]} |")
out.append("\n## U. Conditioning on the top 5 bits of t (32 cells), target = trivial cycle minimum: sqrt k max_s P(tau=s given cell, hit)\n")
out.append("| world | k | arm | rows | pooled | min over cells | median | max |")
out.append("|---|---|---|---|---|---|---|---|")
for b in (1, -1, 5):
    for k in sorted(k for (bb, k) in rows if bb == b):
        for g in grab(rows[(b, k)], r"^U (\w+) arm=(.) .*pooled=([\d.]+); .*min=([\d.]+) median=([\d.]+) max=([\d.]+)"):
            if g.group(2) == "x":
                out.append(f"| {names[b]} | {k} | {g.group(2)} | {g.group(1)} | {g.group(3)} | {g.group(4)} | {g.group(5)} | {g.group(6)} |")
out.append("\n## R5. Sheets t mod 5 (cycle-minimum hit date, any cycle), strict rows: sqrt k max_s P(s given sheet, strict)\n")
out.append("| world | k | arm x: r=0..4 | arm y: r=0..4 |")
out.append("|---|---|---|---|")
for b in (1, -1, 5):
    for k in sorted(k for (bb, k) in rows if bb == b):
        g = grab(rows[(b, k)], r"^R5 strict arm=(.):(.*)")
        out.append(f"| {names[b]} | {k} | {g[0].group(2).strip()} | {g[1].group(2).strip()} |")
out.append("\n## E. First passage of x below 64 at value v in [32,64), strict rows\n")
out.append("| world | k | sqrt k max_s P(s) | 32 max_v P(v) | max P(s,v) / (max P(s) max P(v)) | sqrt k max_{v,s} P(s given v) |")
out.append("|---|---|---|---|---|---|")
for b in (1, -1, 5):
    for k in sorted(k for (bb, k) in rows if bb == b):
        for g in grab(rows[(b, k)], r"^E strict .*P\(s\)=([\d.]+)\s+32\*max_v P\(v\)=([\d.]+)\s+domination .*=([\d.]+)\s+sqrtk\*max_\{v,s\}P\(s\|v\)=([\d.]+)"):
            out.append(f"| {names[b]} | {k} | {g.group(1)} | {g.group(2)} | {g.group(3)} | {g.group(4)} |")
out.append("\n## D/T. Two clocks on strict rows: largest atom of the difference tau(x) − tau(y)\n")
out.append("| world | k | pair | share of strict | max_c P(diff=c given pair) | at c | share x max (of strict) | x sqrt k |")
out.append("|---|---|---|---|---|---|---|---|")
for b in (1, -1, 5):
    for k in sorted(k for (bb, k) in rows if bb == b):
        for g in grab(rows[(b, k)], r"^[DT] strict (.*?) share=([\d.]+)\s+max_c P\(.*?\)=([\d.]+) at c=(-?\d+)"):
            sh, mx = float(g.group(2)), float(g.group(3))
            out.append(f"| {names[b]} | {k} | {g.group(1)} | {sh:.4f} | {mx:.5f} | {g.group(4)} | {sh*mx:.5f} | {sh*mx*math.sqrt(k):.4f} |")
open(os.path.join(here, "table.md"), "w").write("\n".join(out) + "\n")
print("\n".join(out[:3]), "...", len(out), "lines")
