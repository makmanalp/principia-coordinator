"""Replay of n-c5daf0cd19 section 5 first check (own stdlib code)."""
from itertools import product
tuples = zeros = negs = rep = nondiag_zero = 0
for p in range(2, 7):
    for m in range(2, 9):
        c = [sum(((i >> k) & 1) * p**k for k in range(4)) for i in range(m)]
        seen = set()
        for tup in product(range(m), repeat=p):
            tuples += 1
            *I, j = tup
            D = sum(c[i] for i in I) - (p-1)*c[j]
            if D == 0:
                zeros += 1
                if any(i != j for i in I): nondiag_zero += 1
            elif D < 0:
                negs += 1
                rec = tuple(frozenset((i, j)) if i != j else frozenset() for i in I)
                if rec in seen: rep += 1
                seen.add(rec)
print('tuples', tuples, 'zeros', zeros, 'nondiagonal zeros', nondiag_zero, 'negative terms', negs, 'repeated monomials', rep)
