"""Finite check of the two-order link calculus (stdlib; written from the statements, no project code).

Model: a random multigraph on n vertices (vertices = orbit classes, edges = valid comparisons),
two injective rank functions T, V on edges.  Cuts = unions of components.
  F(d)   = components of {e : T(e) < T(d)}
  E(d,b) = components of {e : T(e) < T(d)} + {e : V(e) < V(b)}
  d T-active iff its ends are F(d)-distinct.  link(d) = the V-first edge b with ends of d joined
  by F(d) + {V <= V(b)}.
Checked on every sampled instance:
  L1  link(d) is V-active and the link of link(d) with the orders swapped is d (bijection).
  L2  E(d,b) = F(d) + {c V-active, V(c) < V(b), T(partner c) > T(d)}   (inversion lemma);
      in particular E = F when no V-earlier link has a T-later partner.
  L3  descent: r,s F(d)-distinct and E(d,b)-equivalent  =>  the first V-level k at which
      F(d)+{V<=k} joins r,s is a V-active c with partner g, T(g) > T(d), V(c) < V(b), and the
      E(g,c)-components of r,s are exactly the two E(g,c)-components of the ends of g.
Negative control: L3 with "T(g) > T(d)" replaced by "T(g) < T(d)" must fail.
"""
import random
import sys
from itertools import combinations


def comps(n: int, edges: list[tuple[int, int]]) -> list[int]:
    p = list(range(n))

    def f(x: int) -> int:
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x

    for a, b in edges:
        a, b = f(a), f(b)
        if a != b:
            p[max(a, b)] = min(a, b)
    return [f(x) for x in range(n)]


def run(seed: int, trials: int, flip: bool) -> tuple[int, int, int, int]:
    rng = random.Random(seed)
    viol = links = pairs = inv = 0
    for _ in range(trials):
        n = rng.randint(2, 7)
        m = rng.randint(1, 14)
        ends = [(rng.randrange(n), rng.randrange(n)) for _ in range(m)]
        T = list(range(m))
        V = list(range(m))
        rng.shuffle(T)
        rng.shuffle(V)

        def below(rank: list[int], k: int) -> list[tuple[int, int]]:
            return [ends[e] for e in range(m) if rank[e] < k]

        def link(R: list[int], S: list[int], d: int) -> int | None:
            cf = comps(n, below(R, R[d]))
            if cf[ends[d][0]] == cf[ends[d][1]]:
                return None
            for c in sorted(range(m), key=lambda e: S[e]):
                c2 = comps(n, below(R, R[d]) + below(S, S[c] + 1))
                if c2[ends[d][0]] == c2[ends[d][1]]:
                    return c
            raise AssertionError

        lt = {d: link(T, V, d) for d in range(m)}
        lv = {c: link(V, T, c) for c in range(m)}
        partner = {c: d for d, c in lt.items() if c is not None}
        for d, b in lt.items():
            if b is None:
                continue
            links += 1
            if lv[b] != d:
                viol += 1
            F = below(T, T[d])
            cF = comps(n, F)
            cE = comps(n, F + below(V, V[b]))
            invs = [c for c in partner if V[c] < V[b] and T[partner[c]] > T[d]]
            inv += len(invs)
            if comps(n, F + [ends[c] for c in invs]) != cE:
                viol += 1
            for r, s in combinations(range(n), 2):
                if cF[r] != cF[s] and cE[r] == cE[s]:
                    pairs += 1
                    c = next(e for e in sorted(range(m), key=lambda e: V[e])
                             if (lambda q: q[r] == q[s])(comps(n, F + below(V, V[e] + 1))))
                    g = partner.get(c)
                    ok = g is not None and V[c] < V[b] and (T[g] < T[d] if flip else T[g] > T[d])
                    if ok:
                        q = comps(n, below(T, T[g]) + below(V, V[c]))
                        ok = {q[r], q[s]} == {q[ends[g][0]], q[ends[g][1]]} and q[r] != q[s]
                    if not ok:
                        viol += 1
    return viol, links, pairs, inv


t = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
print("L1-L3: violations, links, lost pairs, inversions =", run(1, t, False))
print("negative control (T(g) < T(d)):", run(1, t, True))
