"""Shift of finite type for Window(U,H,d,j): states = V=U+H consecutive gaps (alphabet 1..G); edge appends one gap
when the window and the strict output-date guard hold at the first site. Report SCCs with more edges than vertices
(=> uncountably many non-eventually-periodic infinite gap sequences, each the gap sequence of a unique 2-adic integer),
and the minimum cycle mean of the gaps there (Karp), to compare with log2 3."""
import sys, itertools, math
from collections import defaultdict
sys.setrecursionlimit(100000)
LOG23 = math.log2(3)

def ok(st, nxt, U, H, d, j):
    V = U + H
    a = [x - 1 for x in st]
    EU = sum(a[:U]); EV = sum(a[:V])
    R = d - EU; L = EV - d - j
    if R < 0 or L < 0 or R * L != 0:
        return False
    return nxt + st[U] > st[0]      # w_{i+1} - w_i = e_{i+V} + e_{i+U} - e_i > 0

def sccs(nodes, adj):
    idx, low, on, stack, out, c = {}, {}, set(), [], [], [0]
    def strong(v):
        idx[v] = low[v] = c[0]; c[0] += 1; stack.append(v); on.add(v)
        for w in adj[v]:
            if w not in idx:
                strong(w); low[v] = min(low[v], low[w])
            elif w in on:
                low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            comp = []
            while True:
                w = stack.pop(); on.discard(w); comp.append(w)
                if w == v: break
            out.append(comp)
    for v in nodes:
        if v not in idx:
            strong(v)
    return out

def karp_min_mean(comp, adj):
    S = set(comp); n = len(comp); s = comp[0]
    INF = float("inf")
    D = [defaultdict(lambda: INF) for _ in range(n + 1)]
    D[0][s] = 0
    for k in range(1, n + 1):
        for v in comp:
            dv = D[k - 1][v]
            if dv == INF: continue
            for w in adj[v]:
                if w in S:
                    val = dv + w[-1]
                    if val < D[k][w]: D[k][w] = val
    best = INF
    for v in comp:
        if D[n][v] == INF: continue
        worst = max((D[n][v] - D[k][v]) / (n - k) for k in range(n) if D[k][v] < INF)
        best = min(best, worst)
    return best

def run(U, H, d, j, G):
    V = U + H
    nodes = list(itertools.product(range(1, G + 1), repeat=V))
    adj = {}
    for st in nodes:
        adj[st] = [st[1:] + (x,) for x in range(1, G + 1) if ok(st, x, U, H, d, j)]
    res = []
    for comp in sccs(nodes, adj):
        S = set(comp)
        ne = sum(1 for v in comp for w in adj[v] if w in S)
        if ne > len(comp):
            res.append((len(comp), ne, karp_min_mean(comp, adj)))
    return res

if __name__ == "__main__":
    hits = 0
    for U in range(1, 6):
        for H in range(1, 6):
            if U + H > 7: continue
            for d in range(0, 4):
                for j in range(1, 4):
                    if H * d <= U * j: continue   # Anton: escape forces Hd > Uj
                    r = run(U, H, d, j, G=4)
                    if r:
                        hits += 1
                        big = max(r)
                        print(f"Window(U={U},H={H},d={d},j={j}): {len(r)} branching SCCs; largest {big[0]} states/{big[1]} edges; "
                              f"min cycle mean gap {min(x[2] for x in r):.4f} ({'<' if min(x[2] for x in r) < LOG23 else '>='} log2 3)")
    print("parameter sets with a branching SCC:", hits)
