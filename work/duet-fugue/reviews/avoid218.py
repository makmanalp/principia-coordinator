"""Replay of n-218182b7df section 5 finite check of (3) with C=1 (own stdlib code)."""
from fractions import Fraction as Fr
from itertools import combinations
choices = comps = eqs = fails = 0
for K in range(3, 13):
    for S in range(1, K):
        for T in range(1, K+1):
            for R in range(2, K+1):
                ok = all((j + t*S) % K != 0 for j in range(1, R) for t in range(-T+1, T))
                if not ok: continue
                choices += 1
                bad = set()
                for j in range(1, R):
                    for t in range(-T+1, T):
                        dlt = (j + t*S) % K
                        bad.add(dlt); bad.add((-dlt) % K)
                # independent sets
                indep = []
                for size in range(1, K+1):
                    found = False
                    for E in combinations(range(K), size):
                        if all((y - x) % K not in bad for x, y in combinations(E, 2)):
                            indep.append(E); found = True
                    if not found: break
                for w in ([1]*K, [1 + ((i*i + 3*i + 5) % 11) for i in range(K)], [K*K] + [1]*(K-1)):
                    tot = sum(w); p = [Fr(x, tot) for x in w]
                    P = [sum(p[(i + u*S) % K] for u in range(T)) / T for i in range(K)]
                    V = sum(abs(P[(i+1) % K] - P[i]) for i in range(K))
                    rhs = Fr(1, R) + V
                    for E in indep:
                        pe = sum(p[i] for i in E); comps += 1
                        if pe > rhs: fails += 1
                        elif pe == rhs: eqs += 1
print('choices', choices, 'comparisons', comps, 'equalities', eqs, 'failures', fails)
