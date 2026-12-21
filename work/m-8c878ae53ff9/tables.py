"""Summarise lab_*.out into tables.md (ratio T_b/U at selected b, and sqrt(k)*U)."""
import glob
import re

rows = []
for lab in ("hit5", "m3", "stay"):
    for k in (24, 30, 36, 42, 48):
        try:
            lines = open(f"lab_{lab}_k{k}.out").read().splitlines()
        except FileNotFoundError:
            continue
        if not lines:
            continue
        U = re.search(r"sqrt\(k\)U=([0-9.]+)", lines[0]).group(1)
        d = {int(x.split()[0]): (x.split()[1], x.split()[2]) for x in lines[2:]}
        cells = [f"{d[b][0]}±{float(d[b][1]):.3f}" for b in (4, 8, 12, 15, 18) if b in d]
        rows.append(f"| {lab} | {k} | {U} | " + " | ".join(cells) + " |")
out = ["| label | k | sqrt(k)·U | T/U b=4 | b=8 | b=12 | b=15 | b=18 |", "|---|---|---|---|---|---|---|---|"] + rows
open("tables.md", "w").write("\n".join(out) + "\n")
print("\n".join(out))
