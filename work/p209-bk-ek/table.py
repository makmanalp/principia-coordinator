"""Tabulate main.txt: scaled split terms per world and k, with the law value C p q L(0) from row fate shares."""

import math
import re
import sys

d = 2 - math.log2(3)
C = math.sqrt(2 * d / math.pi)
L0 = 0.5 * (1 - 1 / math.sqrt(2))
rows = open(sys.argv[1]).read().split("\n")
print("| world | k | J | sB | sE | sE_late (ET) | sE_cyc (EC) | E_cyc: on cycle / transient | p (rows) | law sB | law sE |")
print("|---|---|---|---|---|---|---|---|---|---|---|")
for i, line in enumerate(rows):
    if not line.startswith("k="):
        continue
    f = dict(re.findall(r"(\w+)=([-+\w.]+)", line))
    k = int(f["k"])
    s = math.sqrt(k) / 2**k
    cyc = re.findall(r" (\d+):(\d+):(\d+):(\d+):(\d+)", rows[i + 1])
    strict = int(f["strict"])
    fate1 = sum(int(c[4]) for c in cyc if c[0] == "1")
    p = fate1 / strict
    q = 1 - p - int(re.search(r"undecided:(\d+)", rows[i + 1]).group(1)) / strict
    et = int(f["ET_le"]) + int(f["ET_gt"])
    ec = int(f["EC_in"]) + int(f["EC_pre"]) + int(f["EC_cut"])
    print(f"| 3x{int(f['b']):+d} | {k} | {f['J']} | {s*int(f['B']):.4f} | {s*int(f['E']):.4f} | {s*et:.4f} | {s*ec:.4f} | "
          f"{f['EC_in']} / {f['EC_pre']} | {p:.4f} | {C*p*q*L0:.4f} | {C*p*0*L0:.4f} |")
