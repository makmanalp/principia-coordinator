"""Full, independent exact-integer replay of the ray-40 forest rebuilt by work/ray40-general/run40.py (Pandoro72, #155).

Own code; imports nothing from principia/.  Inputs: the priced helper list (work/floor-eligibility/helpers.tsv: idx kind
X Y ...), and the run's labels.txt, wit.txt, leaves.txt.  Trusts nothing in the run beyond the label numbering:

 1. Labels.  For B(t) = A + S t, 9B-1, and every helper f = X + Y t and 9f-1, apply the forced steps of T
    (n -> n/2 or (3n+1)/2) to the affine form while its slope is even.  Result: a + b t with b odd.  labels.txt
    (lines 'a k comp', slope 3^k) must equal this set exactly; label 0 must be T(B), label R1 (first comp-1 label) T(9B-1).
 2. Components.  Own union-find over the helper edges {label(f), label(9f-1)} (helper f priced, so P(f) <-> P(9f-1)).
 3. Every hop 'C u v' of every leaf 'L res d': u is in the component of the current label (start: label 0), and the
    forms of u and v restricted to t = res + 2^d s agree after d further steps (equal constant and equal slope b*3^o:
    exact for ALL s, since the first d steps of a form with slope divisible by 2^d have a fixed parity word);
    then current := v.  At the end the current label is in the component of R1.
 4. leaves in wit.txt == leaves.txt, and the leaves are prefix-free (as 2-adic cylinders) with Kraft sum exactly 1.
Shards: run with SHARD k NSHARDS to replay leaves i with i % NSHARDS == k (steps 1, 2, 4 are done by shard 0 only).
usage: pypy3 -I replay40.py HELPERS_TSV RUN_DIR SHARD NSHARDS [A S]   (default: ray 40)"""
import sys

A, S = 27023769890578, 21134460321792
hp, run, shard, nsh = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
if len(sys.argv) > 6:  # another ray: A S as decimal integers
    A, S = int(sys.argv[5]), int(sys.argv[6])


def normal(c0, c1):
    while c1 % 2 == 0:
        if c0 % 2 == 0:
            c0, c1 = c0 // 2, c1 // 2
        else:
            c0, c1 = (3 * c0 + 1) // 2, 3 * c1 // 2
    return c0, c1


H = []
for l in open(hp):
    w = l.split("\t")
    if w[0].isdigit():  # floor-eligibility layout (idx kind X Y ...) or pool.tsv layout (X Y class... receipt)
        H.append((int(w[2]), int(w[3])) if w[1].isalpha() else (int(w[0]), int(w[1])))
arm0, arm1 = normal(A, S), normal(9 * A - 1, 9 * S)
mine = {arm0, arm1}
hl = []
for X, Y in H:
    p, q = normal(X, Y), normal(9 * X - 1, 9 * Y)
    hl.append((p, q))
    mine.add(p)
    mine.add(q)

lines = open(run + "/labels.txt").read().split("\n")
n, ncomp = map(int, lines[0].split())
L, comp = [], []
for i in range(1, n + 1):
    a, k, c = map(int, lines[i].split())
    L.append((a, 3 ** k))
    comp.append(c)
assert len(set(L)) == n and mine <= set(L), ("labels of the helpers missing from labels.txt", len(mine - set(L)))
SUBSET = set(L) != mine  # helper file is a subset (e.g. used.tsv): only its edges join components
mineidx = set()
idx = {f: i for i, f in enumerate(L)}
R1 = comp.index(1)
assert L[0] == arm0 and L[R1] == arm1
par = list(range(n))


def find(x):
    while par[x] != x:
        par[x] = par[par[x]]
        x = par[x]
    return x


mineidx = {idx[f] for f in mine}
for p, q in hl:
    a, b = find(idx[p]), find(idx[q])
    if a != b:
        par[a] = b
# our components must refine/equal the file's comp column (sanity; not trusted)
if not SUBSET:
    assert len(set(find(i) for i in range(n))) == ncomp, "component count differs from labels.txt header"
print("subset mode (components from the given helpers only):", SUBSET, "| labels from helpers", len(mine), "of", n)
assert find(0) != find(R1), "arms joined at depth 0"
root0, root1 = find(0), find(R1)
froot = [find(i) for i in range(n)]


def push(a, b, res, d):
    """form a + b t on t = res + 2^d s, d steps: returns (constant, b * 3^o) as (c, o)."""
    c, o = a + b * res, 0
    for _ in range(d):
        if c & 1:
            c = (3 * c + 1) >> 1
            o += 1
        else:
            c >>= 1
    return c, o


nleaf = nhop = 0
bad = []
leaves_w = []
cur = None
li = -1


def close_leaf():
    if cur is not None and froot[cur] != root1:
        bad.append(("chain does not end in the R1 component", lr, ld))


lr = ld = None
mine_leaf = False
with open(run + "/wit.txt") as f:
    for line in f:
        if line[0] == "L":
            if mine_leaf:
                close_leaf()
            _, r, d = line.split()
            lr, ld = int(r), int(d)
            li += 1
            if shard == 0:
                leaves_w.append((lr, ld))
            mine_leaf = (li % nsh == shard)
            if mine_leaf:
                nleaf += 1
                cur = 0
                assert 0 <= lr < (1 << ld)
        elif mine_leaf:
            _, u, v = line.split()
            u, v = int(u), int(v)
            nhop += 1
            if SUBSET and not (u in mineidx and v in mineidx):
                bad.append(("hop label not made by the given helpers", lr, ld, u, v))
            if froot[u] != froot[cur]:
                bad.append(("hop start not in current component", lr, ld, u, cur))
            (au, bu), (av, bv) = L[u], L[v]
            cu, ou = push(au, bu, lr, ld)
            cv, ov = push(av, bv, lr, ld)
            if cu != cv or bu * 3 ** ou != bv * 3 ** ov:
                bad.append(("hop forms differ", lr, ld, u, v))
            cur = v
    if mine_leaf:
        close_leaf()

print("shard", shard, "of", nsh, "| leaves replayed", nleaf, "| hops replayed", nhop, "| failures", len(bad))
for b in bad[:20]:
    print("  FAIL", b)
if shard == 0:
    lv = []
    for l in open(run + "/leaves.txt"):
        if l.strip():
            r, d = map(int, l.split())
            lv.append((r, d))
    print("leaves.txt == leaves of wit.txt:", lv == leaves_w, len(lv))
    # prefix-free + Kraft: sort cylinders by bit-reversed residue; adjacent check suffices for prefix-freeness
    D = max(d for r, d in lv)

    def rev(r, d):
        x = 0
        for _ in range(d):
            x = (x << 1) | (r & 1)
            r >>= 1
        return x << (D - d)
    iv = sorted((rev(r, d), (1 << (D - d))) for r, d in lv)
    pos, ok = 0, True
    for start, size in iv:
        if start != pos:
            ok = False
            break
        pos = start + size
    print("leaves tile Z_2 exactly (disjoint, contiguous, total mass 1):", ok and pos == (1 << D), "max depth", D)
print("labels", n, "components", ncomp, "R1", R1, "helpers", len(H))
