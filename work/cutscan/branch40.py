"""Single-branch follower for ray 40 with Kelvin's 5135 helpers (pool.json of n-701f926494, read as data).
Usage: python3 -I branch40.py POOL.json RESIDUE DEPTH
Follows R = RESIDUE mod 2^DEPTH bit by bit (low bit first).  Every endpoint (buyer arms B, 9B-1; helper arms c, 9c-1)
is an affine form a + s R; after the forced steps it is a label x + 3^k z.  Reports
  - the first depth at which the two buyer arms are joined (labels identified + helper gates),
  - a shortest gate chain at that depth,
  - for each endpoint on the chain: clock, parity word along the branch, the depth at which it first becomes
    label-equal to its chain neighbour.
Exact integers."""
import sys, json, collections
B0, B1 = 27023769890578, 21134460321792
t, m, cols = json.load(open(sys.argv[1])); assert (t, m) == (0, 1)
RES, DEPTH = int(sys.argv[2]), int(sys.argv[3])
ends = [("B", B0, B1), ("9B-1", 9*B0-1, 9*B1)]
tags = {}
for n, (i, j, d, tag) in enumerate(zip(*cols)):
    s = 2**i * 3**j; a = d + (s*B0)//B1
    ends.append(("c%d" % n, a, s)); ends.append(("9c%d-1" % n, 9*a-1, 9*s)); tags["c%d" % n] = (i, j, d, tag)
assert len(ends) == 2 + 2*5135
def norm(a, s):
    w = []
    while s % 2 == 0:
        if a % 2: a, s = 3*a+1, 3*s; w.append(1)
        else: w.append(0)
        a //= 2; s //= 2
    k = 0
    while s % 3 == 0: s //= 3; k += 1
    assert s == 1
    return a, k, w
lab = []; word = []; clock0 = []
for name, a, s in ends:
    x, k, w = norm(a, s); lab.append((x, k)); word.append(w); clock0.append(len(w))
hist = [list(lab)]   # labels per depth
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
first = None
for d in range(DEPTH + 1):
    if first is None and joined(lab): first = d
    if d == DEPTH: break
    bit = (RES >> d) & 1
    new = []
    for idx, (x, k) in enumerate(lab):
        y = x + 3**k if bit else x
        if y & 1: y = (3*y+1) >> 1; k += 1; word[idx].append(1)
        else: y >>= 1; word[idx].append(0)
        new.append((y, k))
    lab = new; hist.append(list(lab))
print("branch R = %d mod 2^%d ; buyer arms first joined at depth %s" % (RES, DEPTH, first))
if first is None: sys.exit(0)
L = hist[first]
# graph on labels: gate edges
adj = collections.defaultdict(list)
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
chain.reverse()   # e = index of the endpoint we arrive at; its partner e^1 (within the helper pair) is where we left
print("shortest gate chain: %d helpers" % len(chain))
def firsteq(i, j):
    for d in range(first + 1):
        if hist[d][i] == hist[d][j]: return d
    return None
def ws(i): return "".join(map(str, word[i]))
seq = [0]
for e in chain: seq += [e, e ^ 1]   # leave through endpoint e, arrive at its partner
seq.append(1)
# seq = B, (leave endpoint, arrive endpoint)*, 9B-1 ; consecutive pairs (seq[2n], seq[2n+1]) are label-equal at depth `first`
print("links (label-equal pairs) and gates:")
for n in range(0, len(seq), 2):
    i, j = seq[n], seq[n+1]
    assert L[i] == L[j]
    de = firsteq(i, j)
    print("  %-10s == %-10s  first label-equal at depth %2d ; clocks at that depth %d vs %d ; label (x,k) = %s" % (
        ends[i][0], ends[j][0], de, clock0[i] + de, clock0[j] + de, L[i]))
    if n + 2 < len(seq):
        h = ends[j][0].replace("9", "", 1).replace("-1", "") if ends[j][0].startswith("9c") else ends[j][0]
        print("     gate %s  (i,j,d,tag)=%s  form %d + %d R" % (h, tags[h], ends[j - (j % 2)][1], ends[j - (j % 2)][2]))
print("parity words (forced prefix | branch bits up to depth %d):" % first)
for i in dict.fromkeys(seq):
    w = ws(i); c = clock0[i]
    print("  %-10s clock0=%2d  %s|%s" % (ends[i][0], c, w[:c], w[c:c + first]))
