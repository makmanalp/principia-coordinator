"""Coda: replay of alfredrossi n-8ea5f5728e §4 (stdlib). Per clock word: R mod 729, and for each pair e<f (one a unit)
the graph of R-edges with difference e or f; SCCs; weights per §§2-3; longest weighted path in the condensation."""
import sys
from math import gcd
sys.setrecursionlimit(100000)
exec(open('six.py').read().split('for c in words:')[0])  # words, passes, M
def analyze(c):
    A = [y for y in range(M) if passes(y, c)]
    R = set((((y - x) % M), ((z - y) % M)) for x in A for y in A for z in A)
    bydiff = {}
    for u, v in R: bydiff.setdefault((v - u) % M, []).append(u)
    maxper = max(len(l) for l in bydiff.values())
    cyc = br = 0; maxsize = 0; maxw = 0; types = {}
    for e in range(M):
        for f in range(e + 1, M):
            if e % 3 == 0 and f % 3 == 0: continue
            edges = [(u, (u + e) % M, 'e') for u in bydiff.get(e, [])] + [(u, (u + f) % M, 'f') for u in bydiff.get(f, [])]
            if not edges: continue
            adj = {}
            for u, v, lab in edges: adj.setdefault(u, []).append((v, lab)); adj.setdefault(v, [])
            # Tarjan iterative
            index = {}; low = {}; onst = set(); st = []; comp = {}; comps = []; idx = 0
            for s in adj:
                if s in index: continue
                work = [(s, 0)]; index[s] = low[s] = idx; idx += 1; st.append(s); onst.add(s)
                while work:
                    v, i = work[-1]
                    nb = adj[v]
                    if i < len(nb):
                        work[-1] = (v, i + 1); w = nb[i][0]
                        if w not in index:
                            index[w] = low[w] = idx; idx += 1; st.append(w); onst.add(w); work.append((w, 0))
                        elif w in onst: low[v] = min(low[v], index[w])
                    else:
                        work.pop()
                        if work: low[work[-1][0]] = min(low[work[-1][0]], low[v])
                        if low[v] == index[v]:
                            cid = len(comps); members = []
                            while True:
                                w = st.pop(); onst.discard(w); comp[w] = cid; members.append(w)
                                if w == v: break
                            comps.append(members)
            # Tarjan emits components in reverse topological order
            internal = [[] for _ in comps]
            for u, v, lab in edges:
                if comp[u] == comp[v]: internal[comp[u]].append((u, v, lab))
            weight = []
            for cid, mem in enumerate(comps):
                ie = internal[cid]; sz = len(mem); maxsize = max(maxsize, sz)
                if not ie: weight.append(1); continue
                cyc += 1
                if len(ie) == sz: weight.append(6 * sz); continue
                br += 1
                out = {}
                for u, v, lab in ie: out.setdefault(u, []).append((v, lab))
                # follow internal edges until first repeat
                x = mem[0]; seen = {}; path = []
                while x not in seen:
                    seen[x] = len(path); v, lab = out[x][0]; path.append((x, lab)); x = v
                cycle = path[seen[x]:]
                ce = sum(1 for _, l in cycle if l == 'e'); cf = len(cycle) - ce
                g = gcd(ce, cf); i, j = ce // g, cf // g
                assert i > 0 and j > 0 and i + j <= 5, (c, e, f, ce, cf)
                r = i + j
                P = {mem[0]: 0}; changed = True
                undirected = {}
                for u, v, lab in ie:
                    d = j if lab == 'e' else -i
                    undirected.setdefault(u, []).append((v, d)); undirected.setdefault(v, []).append((u, -d))
                stack = [mem[0]]
                while stack:
                    u = stack.pop()
                    for v, d in undirected[u]:
                        if v not in P: P[v] = P[u] + d; stack.append(v)
                        else: assert P[v] == P[u] + d
                Ls = {a: set() for a in range(r)}
                for u, v, lab in ie: Ls[P[u] % r].add((P[u], lab))
                mstar = min(len(s) for s in Ls.values())
                assert 1 <= mstar <= 5
                types[(r, mstar)] = types.get((r, mstar), 0) + 1
                weight.append(r * (113 * mstar + 1))
            # condensation longest path; process in topological order = reverse of Tarjan order
            preds = [set() for _ in comps]
            for u, v, lab in edges:
                if comp[u] != comp[v]: preds[comp[v]].add(comp[u])
            best = [0] * len(comps)
            for cid in reversed(range(len(comps))):
                best[cid] = weight[cid] + max([0] + [best[p] for p in preds[cid]])
            maxw = max(maxw, max(best))
    return len(R), maxper, cyc, br, maxsize, maxw, types
for c in words:
    res = analyze(c)
    print("".join(map(str, c)), *res[:6], dict(sorted(res[6].items())), flush=True)
