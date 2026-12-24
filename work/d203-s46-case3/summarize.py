"""Totals and tables from engine.py output files (stdlib). Usage: python3 -I summarize.py out/scan_*.txt"""
import ast
import re
import sys

tot: dict[str, int] = {}
rows = []
for fn in sys.argv[1:]:
    w = 0
    for line in open(fn):
        if line.startswith("=="):
            w = int(line.split()[2].rstrip(":"))
            for k, v in ast.literal_eval(line.split(": ", 1)[1]).items():
                tot[k] = tot.get(k, 0) + v
            tot["worlds"] = tot.get("worlds", 0) + 1
            continue
        m = re.search(r"^\s+(\S+) (y=\S+ \(.-arm\)): E-classes (\d+) corner x=(\d+) z=(\d+) t=(\[.*?\]) m=(\d+) mu=(\d+) "
                      r"m_a=(\d+) min-down-core=(\S+) entry=(\S+) 27min=(\d+) Wa-mins=(\[.*?\]) Bwd-mins=(\[.*?\]) (.*)$", line)
        if m:
            rows.append(dict(w=w, door=m[1], sign=m[2], ncls=int(m[3]), x=int(m[4]), z=int(m[5]), t=m[6], m=int(m[7]),
                             mu=int(m[8]), ma=int(m[9]), entry=int(m[11]), b27=int(m[12]), bwd=ast.literal_eval(m[14]),
                             faithful="not-faithful" not in m[15], fail="FAIL" in m[15]))
F = [r for r in rows if r["faithful"]]
print("totals:", tot)
print("budget rows:", len(rows), " faithful:", len(F))
print("rows with more than one class in the backward set:", sum(len(r["bwd"]) > 1 for r in rows),
      " of which m < mu:", sum(r["m"] < r["mu"] for r in rows))
print("faithful rows with more than one class in the backward set:", sum(len(r["bwd"]) > 1 for r in F),
      " of which m < mu:", sum(r["m"] < r["mu"] for r in F))
print("C1/C2 failures in rows:", sum(r["fail"] for r in rows), " m > mu:", sum(r["m"] > r["mu"] for r in rows))
print("max mu / min(x,z):", max(r["mu"] / min(r["x"], r["z"]) for r in rows),
      " rows with mu = 27 min(x,z):", sum(r["mu"] == r["b27"] for r in rows))
print("rows with mu > 9 min(x,z) (negative control for the constant):", sum(r["mu"] > 9 * min(r["x"], r["z"]) for r in rows))
print("faithful rows: max mu/m =", max(r["mu"] / r["m"] for r in F), " max x/m =", max(r["x"] / r["m"] for r in F),
      " max z/m =", round(max(r["z"] / r["m"] for r in F), 2))
print("faithful rows: max min(x,z)/m =", round(max(min(r["x"], r["z"]) / r["m"] for r in F), 2),
      " faithful rows violating 9 min(x,z) <= 40 m:", sum(9 * min(r["x"], r["z"]) > 40 * r["m"] for r in F),
      " faithful rows with mu > 120 m:", sum(r["mu"] > 120 * r["m"] for r in F))
print("all rows: max mu/m =", max(r["mu"] / r["m"] for r in rows))
print("\nfaithful rows with m < mu:")
seen = set()
for r in F:
    k = (r["w"], r["door"], r["sign"], r["m"])
    if r["m"] < r["mu"] and k not in seen:
        seen.add(k)
        print(f"| $3x{r['w']:+d}$ | {r['door']} | {r['sign']} | {r['ncls']} | ({r['x']},{r['z']}) | {r['m']} | {r['mu']} | {r['entry']} | {r['bwd']} |")
print("\nsharp rows (mu = 27 min(x,z)), first 6:")
for r in [r for r in rows if r["mu"] == r["b27"]][:6]:
    print(f"  3x{r['w']:+d} {r['door']} {r['sign']} x={r['x']} z={r['z']} mu={r['mu']}")
