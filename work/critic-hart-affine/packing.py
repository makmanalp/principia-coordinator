#!/usr/bin/env python3
"""Part V of the paper attached to n-66b66b0cfd (pp. 16-17), exact integers, stdlib only.
(a) (I1): E = [1, X], L = floor(log2 X), S = T^L(E), U = union of forward orbits of S.
    Paper: |S| << X^0.972 and |U ∩ E| <= (L+1)|S|. We print |S|, |U ∩ E|, the bound, and exponents, in worlds 1, -1, 5.
(b) selection: label LABEL, adjacent pair (n, n+off), orientation (1,0), X <= n < 2X. Edge between two changes when an arm
    of one lies on the forward orbit of an arm of the other (any time, no cutoff). Greedy independent set. Paper: a fixed
    positive share of the changes survives.
Usage: packing.py a jmax   |   packing.py b LABEL log2LIM j
"""
import sys, math
sys.path.insert(0, __file__.rsplit("/", 1)[0])

def worldT(d):
    return lambda x: x >> 1 if not x & 1 else (3 * x + d) >> 1

if sys.argv[1] == "a":
    jmax = int(sys.argv[2])
    for d in (1, -1, 5):
        T = worldT(d)
        for j in range(10, jmax + 1, 2):
            X = 1 << j; L = j
            S = set(); heavy = 0
            for x in range(1, X + 1):
                p = 0
                for _ in range(L):
                    if x & 1: p += 1
                    x = T(x)
                S.add(x)
                if 5 * p > 3 * L: heavy += 1
            seen = set()
            for s in S:
                x = s
                while x not in seen:
                    seen.add(x); x = T(x)
            inE = sum(1 for x in seen if x <= X)
            print("world 3x%+d X=2^%d: |T^L E|=%d (X^%.3f)  starts with >3L/5 odd steps=%d  |U∩E|=%d (X^%.3f)  (L+1)|T^L E|=%d  ok=%s"
                  % (d, j, len(S), math.log(len(S), X), heavy, inE, math.log(inE, X), (L + 1) * len(S), inE <= (L + 1) * len(S)))
else:
    import labels
    name = sys.argv[2]; LIM = 1 << int(sys.argv[3]); j = int(sys.argv[4])
    T, g, tab, d = labels.make(name, LIM)
    off = abs(d); X = 1 << j
    changes = [n for n in range(X, 2 * X) if g(n) == 1 and g(n + off) == 0]
    owner = {}
    for i, n in enumerate(changes):
        owner.setdefault(n, []).append(i); owner.setdefault(n + off, []).append(i)
    adj = [set() for _ in changes]
    longest = 0
    for i, n in enumerate(changes):
        for arm in (n, n + off):
            x = arm; t = 0; seen = set()
            while x not in seen:
                seen.add(x)
                for k in owner.get(x, ()):
                    if k != i:
                        adj[i].add(k); adj[k].add(i); longest = max(longest, t)
                x = T(x); t += 1
    order = sorted(range(len(changes)), key=lambda i: len(adj[i]))
    dead = set(); kept = []
    for i in order:
        if i in dead: continue
        kept.append(i); dead.add(i); dead.update(adj[i])
    # verify incomparability of the kept family directly
    keptarms = {}
    for i in kept:
        keptarms[changes[i]] = i; keptarms[changes[i] + off] = i
    bad = 0
    for i in kept:
        for arm in (changes[i], changes[i] + off):
            x = arm; seen = set()
            while x not in seen:
                seen.add(x)
                if keptarms.get(x, i) != i: bad += 1
                x = T(x)
    iso = sum(1 for a_ in adj if not a_)
    print("%s adjacent (1,0), X=2^%d: changes D=%d; with no comparable partner %d (%.3f); greedy forward-incomparable family %d (%.3f of D); violations %d; longest comparison time %d"
          % (name, j, len(changes), iso, iso / len(changes), len(kept), len(kept) / len(changes), bad, longest))
