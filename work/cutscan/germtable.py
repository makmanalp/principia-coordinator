"""Cut table at the cycle germs of an open node.
Usage: python3 -I germtable.py A S HELPERS.tsv RESIDUE DEPTH [--limit]
Node = the class R = RESIDUE mod 2^DEPTH of the buyer ray B = A + S R (must be open for the wallet HELPERS.tsv).
On the node the two buyer arms are labels y = x_y + 3^k_y w (B-arm) and z = x_z + 3^k_z w (9B-1-arm), w in Z_2.
A germ is the unique point of the node where one arm takes a given integer value P on a cycle of T
(0; 1,2; -1; -5,-7,-10; the 11-cycle of -17).  For each germ:
  - every endpoint has a rational value there; its T-orbit ends in a cycle; its slope on first arrival at the
    cycle minimum is 2^a 3^b, and the slope class is a*o + b*l (cycle length l, o odd steps), the invariant of
    2^a 3^b modulo the cycle unit 3^o/2^l.  Two endpoints are eventually label-equal along the branch to the germ
    iff they have the same (cycle, class).
  - merge-only verdict for the buyer arms: same (cycle, class) = merge; same cycle, other class = slope mismatch;
    different cycles = cycle mismatch.
  - the branch to the germ is followed until the wallet joins the arms (the forest leaf containing the germ); the
    shortest gate chain at that leaf is evaluated at the germ, giving its itinerary of (cycle, class) nodes.
  --limit : also the shortest gate path in the limit graph over all endpoints.
Exact integers / Fractions.  Stdlib only."""
import sys, collections
from fractions import Fraction as F
A, S = int(sys.argv[1]), int(sys.argv[2]); RES, DEPTH = int(sys.argv[4]), int(sys.argv[5]); LIMIT = "--limit" in sys.argv; ALLOW = "--allow-closed" in sys.argv
ends = [("B", A, S), ("9B-1", 9*A-1, 9*S)]; n = 0
for line in open(sys.argv[3]):
    if line.startswith("#") or not line.strip(): continue
    p = line.split("\t"); a, s = int(p[0]), int(p[1])
    ends.append(("c%d" % n, a, s)); ends.append(("9c%d-1" % n, 9*a-1, 9*s)); n += 1
def norm(a, s):
    c = 0
    while s % 2 == 0:
        if a % 2: a, s = 3*a+1, 3*s
        a //= 2; s //= 2; c += 1
    k = 0
    while s % 3 == 0: s //= 3; k += 1
    assert s == 1
    return (a, k), c
lab = []; clock0 = []
for name, a, s in ends:
    l, c = norm(a, s); lab.append(l); clock0.append(c)
def step(L, bit):
    new = []
    for x, k in L:
        y = x + 3**k if bit else x
        new.append(((3*y+1) >> 1, k+1) if y & 1 else (y >> 1, k))
    return new
def joined(L):
    par = {}
    def find(x):
        while par.setdefault(x, x) != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for i in range(2, len(L), 2):
        a, b = find(L[i]), find(L[i+1])
        if a != b: par[a] = b
    return find(L[0]) == find(L[1])
def chain_at(L, key=lambda i, L: L[i]):
    adj = collections.defaultdict(list)
    for i in range(2, len(L), 2):
        a, b = key(i, L), key(i+1, L)
        adj[a].append((b, i)); adj[b].append((a, i+1))
    s, t = key(0, L), key(1, L); prev = {s: None}; q = collections.deque([s])
    while q:
        u = q.popleft()
        if u == t: break
        for v, e in adj[u]:
            if v not in prev: prev[v] = (u, e); q.append(v)
    if t not in prev: return None
    ch = []; u = t
    while prev[u] is not None:
        pu, e = prev[u]; ch.append(e); u = pu
    ch.reverse(); seq = [0]
    for e in ch: seq += [e, e ^ 1]
    return seq + [1]
for d in range(DEPTH):
    assert ALLOW or not joined(lab), "node is not open: joined at depth %d" % d
    lab = step(lab, (RES >> d) & 1)
assert ALLOW or not joined(lab), "node is closed at its own depth"
NODE = lab
(xy, ky), (xz, kz) = NODE[0], NODE[1]; m = kz - ky
st = ("z = 3^%d y %+d" % (m, xz - 3**m * xy)) if m >= 0 else ("y = 3^%d z %+d" % (-m, xy - 3**(-m) * xz))
print("wallet %d helpers ; node R = %d mod 2^%d is %s ; clocks y = T^%d(B), z = T^%d(9B-1) ; pair state %s" % (n, RES, DEPTH, 'CLOSED' if joined(NODE) else 'open', clock0[0]+DEPTH, clock0[1]+DEPTH, st))
def Tq(x): return x / 2 if x.numerator % 2 == 0 else (3*x+1) / 2
NAME = {F(0): "0", F(1): "{1,2}", F(-1): "-1", F(-10): "{-5,-7,-10}", F(-136): "C17"}
def classify(v, k):
    seen = {}; orb = []; x = v
    while x not in seen:
        seen[x] = len(orb); orb.append(x); x = Tq(x)
        assert len(orb) < 100000
    cyc = orb[seen[x]:]; p0 = min(cyc); l = len(cyc); o = sum(1 for c in cyc if c.numerator % 2)
    i = seen[p0]; a2 = -i; b3 = k + sum(1 for c in orb[:i] if c.numerator % 2)
    return NAME.get(p0, "cyc(%s)" % p0), a2 * o + b3 * l
def prof(i):
    h = i - (i % 2); a, s = ends[h][1], ends[h][2]
    if s % 288 == 0 and a % 288 == 82: return "314"
    if s % 144 == 0 and a % 144 == 91: return "303"
    return "c%%288=%s" % (a % 288 if s % 288 == 0 else "var")
CYCPTS = [0, 1, 2, -1, -5, -7, -10, -17, -25, -37, -55, -82, -41, -61, -91, -136, -68, -34]
M60 = 1 << 80
print("arm\tP\tB-arm (cycle,class)\t9B-1-arm (cycle,class)\tmerge-only\tleaf depth\tgates\titinerary of the leaf chain (cycle,class; gate profile)" + ("\tlimit-graph gates" if LIMIT else ""))
tally = collections.Counter()
for arm in (0, 1):
    xa, ka = NODE[arm]
    for P in CYCPTS:
        wstar = F(P - xa, 3**ka); wbits = ((P - xa) * pow(3**ka, -1, M60)) % M60
        L = NODE; d = DEPTH; extra = 0
        while not joined(L) and extra < 70:
            L = step(L, (wbits >> extra) & 1); extra += 1; d += 1
        seq = chain_at(L) if joined(L) else None
        # values at the germ are taken on the NODE labels (slopes w.r.t. the node parameter w)
        def node_of(i):
            x, k = NODE[i]; return classify(x + 3**k * wstar, k)
        nb, nz = node_of(0), node_of(1)
        verdict = "merge" if nb == nz else ("slope mismatch %+d" % (nz[1] - nb[1]) if nb[0] == nz[0] else "cycle mismatch")
        it = []
        if seq is None:
            nodes = [node_of(i) for i in range(len(NODE))]
            s2 = chain_at(nodes, key=lambda i, L: L[i])
            print("%s\t%d\t%s:%d\t%s:%d\t%s\tstill open 70 bits below\t-\tlimit graph: %s" % ("B" if arm == 0 else "9B-1", P, nb[0], nb[1], nz[0], nz[1], verdict, "persistent cut" if s2 is None else "%d gates" % ((len(s2) - 2) // 2)), flush=True)
            tally["persistent cut" if s2 is None else "late"] += 1
            continue
        for q in range(0, len(seq), 2):
            i, j = seq[q], seq[q+1]; a, b = node_of(i), node_of(j)
            assert a == b, ("link not label-equal at the germ", ends[i][0], ends[j][0], a, b)
            it.append("%s:%d" % a)
            if q + 2 < len(seq): it.append("[%s %s]" % (ends[j - (j % 2)][0], prof(j)))
        ng = (len(seq) - 2) // 2
        orient = ""
        if ng == 1: orient = " parallel" if seq[1] % 2 == 0 else " crossed"
        row = "%s\t%d\t%s:%d\t%s:%d\t%s\t%d\t%d%s\t%s" % ("B" if arm == 0 else "9B-1", P, nb[0], nb[1], nz[0], nz[1], verdict, d, ng, orient, " ".join(it))
        if LIMIT:
            nodes = [node_of(i) for i in range(len(NODE))]
            s2 = chain_at(nodes, key=lambda i, L: L[i])
            row += "\t%s" % ("cut" if s2 is None else (len(s2) - 2) // 2)
        print(row, flush=True)
        tally[verdict.split(" ")[0] + " " + verdict.split(" ")[1] if verdict != "merge" else "merge"] += 1
print("tally:", dict(tally))
