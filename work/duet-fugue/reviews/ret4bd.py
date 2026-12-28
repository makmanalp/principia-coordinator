"""Replay of n-4bd1b61bf5 section 7 finite permutation check (own stdlib code)."""
from itertools import combinations, permutations, product
from math import log2
print('climb constant', (.998-.0002)/log2(1.5))
choices = unions = dzero = zsum = zsum_bad = div_bad = 0
for k in range(2, 8):
    for p in range(1, k):
        for size in range(1, 5):
            for C in combinations(range(k), size):
                Cs = set(C)
                # meets every orbit of +p
                seen = set(); ok = True
                for s in range(k):
                    if s in seen: continue
                    orb = set(); x = s
                    while x not in orb: orb.add(x); x = (x + p) % k
                    seen |= orb
                    if not (orb & Cs): ok = False; break
                if not ok: continue
                choices += 1
                G = {}; v = {}
                for c in C:
                    t = 1; x = (c + p) % k
                    while x not in Cs: x = (x + p) % k; t += 1
                    G[c] = x; v[c] = t
                Ginv = {G[c]: c for c in C}
                for perm in permutations(C):
                    A = dict(zip(C, perm))
                    # components of Ginv o A
                    comp = {}; comps = []
                    for c in C:
                        if c in comp: continue
                        cyc = []; x = c
                        while x not in comp:
                            comp[x] = len(comps); cyc.append(x); x = Ginv[A[x]]
                        comps.append(cyc)
                    nc = len(comps)
                    for u in product(range(1, 5), repeat=size):
                        U = dict(zip(C, u))
                        for mask in range(1, 2**nc):
                            B = [c for i in range(nc) if mask >> i & 1 for c in comps[i]]
                            unions += 1
                            d = sum(v[c] - U[c] for c in B)
                            if d != 0: continue
                            dzero += 1
                            s = sum((A[c] - c - U[c]*p) % k for c in B)
                            if s % k: div_bad += 1
                            if s == 0:
                                zsum += 1
                                if not all(U[c] == v[c] and A[c] == G[c] for c in B): zsum_bad += 1
print('choices', choices, 'unions', unions, 'd=0', dzero, 'not divisible', div_bad, 'zero sum', zsum, 'zero sum but disagree', zsum_bad)
