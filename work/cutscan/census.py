"""Census of the deepest open nodes of a forest: for each open node at depth >= MIN (optionally below a checkpoint),
run germtable.py and summarise.  Also the 'shadow' of each buyer arm: the longest suffix of its parity word along the
path to the node that is periodic with period 1, 2, 3 or 11 (cycle lengths of T on Z).
Usage: python3 -I census.py LEAVES A S HELPERS.tsv MINDEPTH [CDEPTH CRESIDUE]"""
import sys, subprocess, collections, os
leaves, A, S, H, MIN = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
cd, cr = (int(sys.argv[6]), int(sys.argv[7])) if len(sys.argv) > 7 else (0, 0)
nodes = set()
for line in open(leaves):
    r, d = map(int, line.split())
    if d > MIN and r % (1 << cd) == cr:
        for j in range(MIN, d): nodes.add((j, r % (1 << j)))
def words(res, depth):
    def norm(a, s):
        while s % 2 == 0:
            if a % 2: a, s = 3*a+1, 3*s
            a //= 2; s //= 2
        k = 0
        while s % 3 == 0: s //= 3; k += 1
        return a, k
    out = []
    for a, s in ((A, S), (9*A-1, 9*S)):
        x, k = norm(a, s); w = []
        for d in range(depth):
            v = x + 3**k if (res >> d) & 1 else x
            if v & 1: x, k = (3*v+1) >> 1, k+1; w.append(1)
            else: x = v >> 1; w.append(0)
        out.append(w)
    return out
def shadow(w):
    best = (0, 0)
    for p in (1, 2, 3, 11):
        n = 0
        while n + p < len(w) and w[-1-n] == w[-1-n-p]: n += 1
        L = n + p if n > 0 else 0
        if L >= 2 * p and L > best[0]: best = (L, p)
    return best
here = os.path.dirname(os.path.abspath(__file__))
tot = collections.Counter(); gates = collections.Counter(); profs = collections.Counter(); orient = collections.Counter()
print("depth\tresidue\tpair state\tcycle mism.\tslope mism.\tmerge\tgates per germ leaf (count)\tleaf depths\tshadow B (len,period)\tshadow 9B-1")
for d, r in sorted(nodes):
    out = subprocess.run([sys.executable, "-I", os.path.join(here, "germtable.py"), str(A), str(S), H, str(r), str(d)], capture_output=True, text=True)
    assert out.returncode == 0, out.stderr[-500:]
    lines = out.stdout.splitlines(); state = lines[0].split("pair state ")[1]
    t = collections.Counter(); g = collections.Counter(); ld = collections.Counter()
    for l in lines[2:-1]:
        f = l.split("\t"); v = f[4].split(" ")[0] + (" mismatch" if f[4] != "merge" else "")
        t[v] += 1; g[f[6]] += 1; ld[f[5]] += 1; gates[f[6].split()[0]] += 1
        if "parallel" in f[6]: orient["parallel"] += 1
        if "crossed" in f[6]: orient["crossed"] += 1
        for tok in f[7].split("["):
            if "]" in tok: profs[tok.split("]")[0].split(" ", 1)[1]] += 1
    tot.update(t)
    sb, sz = [shadow(w) for w in words(r, d)]
    print("%d\t%d\t%s\t%d\t%d\t%d\t%s\t%s\t%s\t%s" % (d, r, state, t["cycle mismatch"], t["slope mismatch"], t["merge"],
          ", ".join("%s: %d" % kv for kv in sorted(g.items())), ", ".join("%s: %d" % kv for kv in sorted(ld.items())), sb, sz), flush=True)
print("TOTAL nodes %d ; germs %d ; verdicts %s ; gates-in-chain histogram %s ; one-gate orientation %s ; helper profiles on chains %s" % (
    len(nodes), sum(tot.values()), dict(tot), dict(sorted(gates.items(), key=lambda kv: int(kv[0]))), dict(orient), dict(profs)))
