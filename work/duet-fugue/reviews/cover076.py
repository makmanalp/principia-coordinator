"""Replay of n-07615ac28e section 6 finite covering check (own stdlib code)."""
from itertools import combinations
def run(include_zero):
    cases = eqs = fails = 0
    for S in range(2, 14):
        for size in range(1, S+1):
            for A in combinations(range(S), size):
                n = len(A)
                gaps = {}
                for k, a in enumerate(A):
                    nxt = A[(k+1) % n]
                    gaps[a] = (nxt - a) % S if n > 1 else S
                    if gaps[a] == 0: gaps[a] = S
                for t in range(1, S):
                    for mult in (1, 2, 3, 4):
                        L = mult*t
                        ok = True
                        for a in A:
                            if not any(((b - a) % S <= L) and (include_zero or (b - a) % S > 0 or False) and gaps[b] > t for b in A):
                                ok = False; break
                        if not ok: continue
                        cases += 1
                        # union of integer arcs {a+1..a+t} (mod S)
                        U = set()
                        for a in A:
                            for s in range(1, t+1): U.add((a+s) % S)
                        B = sum(min(g, t) for g in gaps.values())
                        big = sum(1 for g in gaps.values() if g > t)
                        if len(U) != min(B, S) or B > (L+t)*big: fails += 1
                        if B == (L+t)*big: eqs += 1
    return cases, eqs, fails
print('distance 0..L:', run(True))
