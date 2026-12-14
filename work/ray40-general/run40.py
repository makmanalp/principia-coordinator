"""Ray-40 forest from Kelvin's 5135 helpers (n-701f926494 pool, as listed in work/floor-eligibility/helpers.tsv),
via principia/affine (labels + C forest core), with witness chains.  Price: not re-derived here; Cannoli2's
work/floor-eligibility/RESULTS.md re-checked all 5135 against the landed Floor data (Computed).
usage: python3 -I run40.py HELPERS_TSV OUTDIR [limit] [P] [jobs]"""
import sys, os
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..")))
from principia.affine import labels, forest, checks
A, S = 27023769890578, 21134460321792
hp, out = sys.argv[1], sys.argv[2]
limit = int(sys.argv[3]) if len(sys.argv) > 3 else 47
P = int(sys.argv[4]) if len(sys.argv) > 4 else 3
jobs = int(sys.argv[5]) if len(sys.argv) > 5 else 2
H = []
for l in open(hp):
    w = l.split("\t")
    if w[0].isdigit():
        H.append((int(w[2]), int(w[3])))
os.makedirs(out, exist_ok=True)
lab = labels.build(A, S, H)
lp = os.path.join(out, "labels.txt"); lab.write(lp)
with open(os.path.join(out, "edges.tsv"), "w") as f:
    for u, v, (X, Y) in lab.edges:
        f.write("%d\t%d\t%d\t%d\n" % (u, v, X, Y))
print("labels", len(lab), "comps", lab.ncomp, "R1", lab.R1, flush=True)
res = forest.run_forest(lp, limit, None, P=P, jobs=jobs, engine="c", witness=True, log=lambda *a: print(*a, flush=True))
open(os.path.join(out, "leaves.txt"), "w").write(res.leaf_text())
open(os.path.join(out, "wit.txt"), "w").write(res.wit_text())
print("leaves", len(res.leaves), "open", len(res.opened), "maxdepth", max(d for r, d in res.leaves))
print("tiling", checks.tiling(res.leaves, None) if not res.opened else "open")
with open(os.path.join(out, "rd.tsv"), "w") as f:
    f.writelines("%d\t%d\t%d\n" % r for r in checks.rd_curve(res.leaves, None))
print("sha", checks.sha256_file(os.path.join(out, "leaves.txt")))
