import sys, itertools, random
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scc import ok, sccs
from win import window_tail
U, H, d, j, G = 2, 3, 1, 1, 4
V = U + H
nodes = list(itertools.product(range(1, G + 1), repeat=V))
adj = {st: [st[1:] + (x,) for x in range(1, G + 1) if ok(st, x, U, H, d, j)] for st in nodes}
comp = [c for c in sccs(nodes, adj) if sum(1 for v in c for w in adj[v] if w in set(c)) > len(c)][0]
S = set(comp)
# enumerate simple cycles (tiny SCC)
cycles = []
def dfs(start, v, path, seen):
    for w in adj[v]:
        if w not in S: continue
        if w == start:
            cycles.append([p[-1] for p in path[1:]] + [w[-1]])
        elif w not in seen and w > start:
            dfs(start, w, path + [w], seen | {w})
for s in comp:
    dfs(s, s, [s], {s})
cycles = sorted({tuple(c) for c in cycles}, key=len)
for c in cycles:
    print("cycle gaps", c, "mean", round(sum(c) / len(c), 4))
# a non-periodic path: start at the state where both cycles meet; walk the cheap cycle, inserting the other at positions 2^k
st = comp[0]
seq = list(st); cur = st; rng = random.Random(5)
for step in range(3000):
    nxt = [w for w in adj[cur] if w in S]
    cur = nxt[0] if (len(nxt) == 1 or (step & (step - 1)) != 0) else nxt[1]
    seq.append(cur[-1])
okw, n = window_tail(seq, U, H, d, j, 0)
mean = sum(seq[1000:]) / len(seq[1000:])
print("non-periodic path:", len(seq), "gaps; Window(2,3,1,1) at every site checked:", okw, n, "; mean gap after site 1000:", round(mean, 4))
print("first 60 gaps:", "".join(map(str, seq[:60])))
