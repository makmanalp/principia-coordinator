"""edges.tsv (label u, label v, X, Y) for an `affine run` folder, rebuilt from its pool.tsv; checks labels.txt agrees.
usage: mkedges.py A S OUTDIR"""
import sys, os
sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..")))
from principia.affine import labels, pools
from principia.affine.config import parse_int
A, S, out = parse_int(sys.argv[1]), parse_int(sys.argv[2]), sys.argv[3]
rows = pools.read_pool(os.path.join(out, "pool.tsv"))
lab = labels.build(A, S, [(X, Y) for X, Y, _c, _r in rows])
L2, nc = labels.read_labels(os.path.join(out, "labels.txt"))
assert L2 == lab.L and nc == lab.ncomp, "labels.txt differs from the rebuild"
with open(os.path.join(out, "edges.tsv"), "w") as f:
    for u, v, (X, Y) in lab.edges: f.write("%d\t%d\t%d\t%d\n" % (u, v, X, Y))
print("edges", len(lab.edges), "labels", len(lab), "comps", lab.ncomp)
