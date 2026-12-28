"""Replay of n-2c2fb3eee1 section 7 local checks (own stdlib code)."""
from itertools import combinations
def nu(y): return (y & -y).bit_length() - 1
def img(y): return 3*y + (1 << nu(y))
def sec(L): return [L[i-1] - 2*L[i] + L[i+1] for i in range(1, len(L)-1)]
for P in (1, 2, 3):
    n = 2*P + 2; cnt = fails = 0
    for L in combinations(range(1, 23), n):
        I = [img(y) for y in L]
        if any(I[i] >= I[i+1] for i in range(n-1)): continue
        d = [L[i+1]-L[i] for i in range(n-1)]
        if len(set(d)) == 1: continue
        cnt += 1
        F0 = 1 << nu(L[0])
        rhs = 4*sum(3*abs(c) + abs(cp) for c, cp in zip(sec(L), sec(I)))
        if F0 > rhs: fails += 1
    print('P', P, 'non-progressions with increasing images', cnt, 'failures', fails)
tot = bad = 0; minneg = {}
for P in range(1, 17):
    n = 2*P + 2
    for a in range(1, 129):
        for d in range(1, 129):
            L = [a + i*d for i in range(n)]; tot += 1
            steps = 0
            while len({1 << nu(y) for y in L}) == 1:
                L = [img(y) for y in L]; steps += 1
                assert steps < 400
            L = [img(y) for y in L]
            neg = sum(1 for c in sec(L) if c < 0)
            minneg[P] = min(minneg.get(P, 99), neg)
            if neg < P: bad += 1
print('progressions', tot, 'with fewer than P negative changes', bad)
print('min negatives by P', minneg)
