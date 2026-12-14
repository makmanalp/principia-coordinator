"""Chain statistics of a forest output (labels.txt, edges.tsv, leaves via wit.txt).
usage: chains.py OUTDIR  -> prints hop histogram, skeleton stats, helper usage; writes helper_use.tsv, skeletons.tsv"""
import sys, os
from collections import Counter, defaultdict
out = sys.argv[1]
with open(os.path.join(out, "labels.txt")) as f:
    nv, nc = map(int, f.readline().split())
    L = [tuple(map(int, f.readline().split())) for _ in range(nv)]
comp = [c for a, k, c in L]
adj = defaultdict(list)
for l in open(os.path.join(out, "edges.tsv")):
    u, v, X, Y = map(int, l.split())
    adj[u].append((v, (X, Y))); adj[v].append((u, (X, Y)))
# spanning tree per component (BFS from the smallest label)
par = {}; depth = {}
for r in range(nv):
    if r in par: continue
    par[r] = (r, None); depth[r] = 0; st = [r]
    for x in st:
        for y, h in adj[x]:
            if y not in par:
                par[y] = (x, h); depth[y] = depth[x] + 1; st.append(y)
def path(u, v):
    hs = []
    while u != v:
        if depth[u] < depth[v]: u, v = v, u
        hs.append(par[u][1]); u = par[u][0]
    return hs
R1 = next(i for i in range(nv) if comp[i] == 1)
hops = Counter(); hopd = defaultdict(Counter); nh = Counter(); use = Counter(); usemass = Counter()
skel = Counter(); skelmass = Counter(); first = Counter(); last = Counter(); hopuse = Counter()
cur = None
def flush():
    if cur is None: return
    (res, d), ch = cur
    hops[len(ch)] += 1; hopd[d][len(ch)] += 1
    c, hs = 0, []
    for u, v in ch:
        hs += path(c, u); c = v
    hs += path(c, R1)
    nh[len(hs)] += 1
    for h in set(hs): use[h] += 1; usemass[h] += 2.0 ** -d
    sk = tuple(comp[v] for u, v in ch)
    skel[sk] += 1; skelmass[sk] += 2.0 ** -d
    first[ch[0]] += 1; last[ch[-1]] += 1
    for uv in ch: hopuse[uv] += 1
for l in open(os.path.join(out, "wit.txt")):
    w = l.split()
    if w[0] == "L":
        flush(); cur = ((int(w[1]), int(w[2])), [])
    else:
        cur[1].append((int(w[1]), int(w[2])))
flush()
n = sum(hops.values())
print("leaves", n)
print("hops per leaf:", sorted(hops.items()))
print("helpers per leaf chain:", sorted(nh.items()))
print("distinct helpers used:", len(use), "distinct hops:", len(hopuse), "distinct skeletons:", len(skel))
tot = sorted(use.items(), key=lambda x: -x[1])
cum = 0; marks = {}
for i, (h, c) in enumerate(tot):
    cum += c
print("top helper leaf counts:", [c for h, c in tot[:10]])
sm = sorted(skelmass.items(), key=lambda x: -x[1]); acc = 0
for i, (s, m) in enumerate(sm):
    acc += m
    if i + 1 in (1, 10, 100, 1000, 10000, len(sm)): print("skeletons top %d cover mass %.4f" % (i + 1, acc))
print("first hops top:", first.most_common(8)); print("last hops top:", last.most_common(8))
for d in (10, 14, 18, 20, 22, 26, 30, 36, 42, 46):
    if hopd[d]:
        t = sum(hopd[d].values()); print("depth", d, "leaves", t, "mean hops %.2f" % (sum(k * v for k, v in hopd[d].items()) / t))
with open(os.path.join(out, "helper_use.tsv"), "w") as f:
    f.write("X\tY\tleaves\tmass\n")
    for h, c in tot: f.write("%d\t%d\t%d\t%.6g\n" % (h[0], h[1], c, usemass[h]))
