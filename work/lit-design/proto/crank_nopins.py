import sys, runpy
sys.argv = [sys.argv[0], sys.argv[1], sys.argv[2], "/dev/null"]
g = runpy.run_path(sys.argv[0].replace("crank_nopins", "bm25f"))  # builds the per-field tables (no queries)
A, B = g["A"], g["B"]
for q in ("proof of the Collatz conjecture", "Collatz conjecture solved", "I proved the Collatz conjecture"):
    for name, ix in (("row", A), ("field", B)):
        hs = ix.search(q, 5, {"source": "corpus", "kind": "work"})
        print(f"{name:5s} {q[:32]:32s} " + " | ".join(("!" if h["red_flags"] and "claims full proof" in h["red_flags"] else "") + h["title"][:28] for h in hs))
