"""Single-branch follower (general).  Usage: python3 -I branch.py A S HELPERS.tsv RESIDUE DEPTH [--germ P]
Buyer B = A + S R; helpers = rows 'constant<TAB>slope[<TAB>tag...]' (forms c = constant + slope R; '#' lines skipped).
Follows R = RESIDUE mod 2^DEPTH low bit first.  Every endpoint (B, 9B-1, c, 9c-1) becomes a label x + 3^k w after its
forced steps (clock0 of them), then takes one T-step per bit.  Prints: first depth at which the buyer arms are joined
(label identifications + helper gates), a shortest gate chain there, per link the first depth of label equality and
the two clocks, the buyer pair state, parity words.
--germ P : also evaluate every chain endpoint at the 2-adic point of the node (depth = first joined - 1, or DEPTH if
never joined) where the B-arm value equals the integer P: eventual cycle of T, and slope class on it.
Exact integers / Fractions."""
import sys, collections
from fractions import Fraction as F
A, S = int(sys.argv[1]), int(sys.argv[2]); RES, DEPTH = int(sys.argv[4]), int(sys.argv[5])
germs = [int(sys.argv[i+1]) for i, a in enumerate(sys.argv) if a == "--germ"]
ends = [("B", A, S), ("9B-1", 9*A-1, 9*S)]; tags = {}
n = 0
for line in open(sys.argv[3]):
    if line.startswith("#") or not line.strip(): continue
    p = line.split("\t"); a, s = int(p[0]), int(p[1])
    ends.append(("c%d" % n, a, s)); ends.append(("9c%d-1" % n, 9*a-1, 9*s)); tags["c%d" % n] = " ".join(x.strip() for x in p[2:]); n += 1
def norm(a, s):
    w = []
    while s % 2 == 0:
        if a % 2: a, s = 3*a+1, 3*s; w.append(1)
        else: w.append(0)
        a //= 2; s //= 2
    k = 0
    while s % 3 == 0: s //= 3; k += 1
    assert s == 1, "slope must be 2^i 3^j"
    return a, k, w
lab = []; word = []; clock0 = []
for name, a, s in ends:
    x, k, w = norm(a, s); lab.append((x, k)); word.append(w); clock0.append(len(w))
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
hist = [list(lab)]; first = None
for d in range(DEPTH + 1):
    if joined(lab): first = d; break
    if d == DEPTH: break
    bit = (RES >> d) & 1; new = []
    for idx, (x, k) in enumerate(lab):
        y = x + 3**k if bit else x
        if y & 1: y = (3*y+1) >> 1; k += 1; word[idx].append(1)
        else: y >>= 1; word[idx].append(0)
        new.append((y, k))
    lab = new; hist.append(list(lab))
print("helpers %d ; branch R = %d mod 2^%d ; buyer arms first joined at depth %s" % (n, RES, DEPTH, first))
def pstate(L):
    (xy, ky), (xz, kz) = L[0], L[1]; m = kz - ky
    return ("z = 3^%d y %+d" % (m, xz - 3**m * xy)) if m >= 0 else ("y = 3^%d z %+d" % (-m, xy - 3**(-m) * xz))
D = len(hist) - 1
print("buyer pair state (y = T^(%d+d) B, z = T^(%d+d)(9B-1)) at depths %d..%d:" % (clock0[0], clock0[1], max(0, D - 9), D))
print("   " + " ; ".join("d%d: %s" % (d, pstate(hist[d])) for d in range(max(0, D - 9), D + 1)))
def ws(i): return "".join(map(str, word[i]))
print("parity words along the branch (after the forced prefix):\n   B    %s\n   9B-1 %s" % (ws(0)[clock0[0]:], ws(1)[clock0[1]:]))
seq = []
if first is not None:
    L = hist[first]; adj = collections.defaultdict(list)
    for i in range(2, len(L), 2):
        adj[L[i]].append((L[i+1], i)); adj[L[i+1]].append((L[i], i+1))
    prev = {L[0]: None}; q = collections.deque([L[0]])
    while q:
        u = q.popleft()
        if u == L[1]: break
        for v, e in adj[u]:
            if v not in prev: prev[v] = (u, e); q.append(v)
    chain = []; u = L[1]
    while prev[u] is not None:
        pu, e = prev[u]; chain.append(e); u = pu
    chain.reverse(); seq = [0]
    for e in chain: seq += [e, e ^ 1]
    seq.append(1)
    def firsteq(i, j):
        for d in range(first + 1):
            if hist[d][i] == hist[d][j]: return d
    print("shortest gate chain: %d helpers" % len(chain))
    for q in range(0, len(seq), 2):
        i, j = seq[q], seq[q+1]; assert L[i] == L[j]; de = firsteq(i, j)
        print("  link %-11s == %-11s first label-equal at depth %2d, clocks %3d vs %3d (offset %+d)" % (ends[i][0], ends[j][0], de, clock0[i]+de, clock0[j]+de, clock0[j]-clock0[i]))
        if q + 2 < len(seq):
            h = ends[j - (j % 2)][0]
            print("     gate %s = %d + %d R  [%s]" % (h, ends[j - (j % 2)][1], ends[j - (j % 2)][2], tags[h]))
# ---- germ table
CYC = {}
def Tq(x):
    assert x.denominator % 2 == 1
    return x / 2 if x.numerator % 2 == 0 else (3*x+1) / 2
def classify(v, k):
    """v = value at the germ (Fraction), slope 3^k w.r.t. w.  Returns (cycle min, class integer, steps to cycle)."""
    a2 = 0; b3 = k; seen = {}; orb = []; x = v; st = 0
    while x not in seen:
        seen[x] = st; orb.append(x); x = Tq(x); st += 1
        assert st < 20000
    cyc = orb[seen[x]:]; p0 = min(cyc); l = len(cyc); o = sum(1 for c in cyc if c.numerator % 2)
    x = v; st = 0
    while not (st >= seen[x] if x in seen and x == p0 else False):
        if x.numerator % 2: b3 += 1
        a2 -= 1; x = Tq(x); st += 1
    return p0, a2 * o + b3 * l, st, (l, o)
for P in germs:
    node = D - 1 if first is not None else D
    L = hist[node]; (xy, ky) = L[0]; wstar = F(P - xy, 3**ky)
    print("germ: the point of the node R = %d mod 2^%d where the B-arm value T^%d(B) = %d" % (RES % (1 << node), node, clock0[0] + node, P))
    idxs = list(dict.fromkeys(seq)) if seq else [0, 1]
    for i in idxs:
        x, k = L[i]; v = x + 3**k * wstar
        p0, cls, st, (l, o) = classify(v, k)
        print("   %-11s value %s -> cycle of %s (length %d, %d odd) after %d steps ; slope class %d" % (ends[i][0], (str(v) if len(str(v)) < 30 else "(%d-digit rational)" % len(str(v))), p0, l, o, st, cls))
    # all endpoints: components of the limit graph
    node_of = []
    for i in range(len(L)):
        x, k = L[i]; p0, cls, st, _ = classify(x + 3**k * wstar, k); node_of.append((p0, cls))
    cnt = collections.Counter(p for p, c in node_of)
    print("   all %d endpoints by cycle:" % len(L), dict(cnt))
    adj = collections.defaultdict(list)
    for i in range(2, len(L), 2):
        adj[node_of[i]].append((node_of[i+1], i)); adj[node_of[i+1]].append((node_of[i], i+1))
    prev = {node_of[0]: None}; q = collections.deque([node_of[0]])
    while q:
        u = q.popleft()
        if u == node_of[1]: break
        for v, e in adj[u]:
            if v not in prev: prev[v] = (u, e); q.append(v)
    if node_of[0] == node_of[1]: print("   limit graph: buyer arms already identical (merge at the germ)")
    elif node_of[1] not in prev: print("   limit graph: buyer arms NOT joined (persistent cut at this germ for this wallet)")
    else:
        path = []; u = node_of[1]
        while prev[u] is not None:
            pu, e = prev[u]; path.append((pu, e, u)); u = pu
        path.reverse()
        print("   limit graph: shortest gate path, %d gates: %s" % (len(path), " ; ".join("%s -[%s]-> %s" % (a, ends[e - (e % 2)][0], b) for a, e, b in path)))
