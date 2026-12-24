"""Coda: transported Ticket.trit in the 3x-1 row of n-bac870a679 (stdlib; our own code).
Joins: orbit classes (cycle minima) plus left(u): A(u)~B(u) for doors cheaper than left(5), i.e. u=1..4."""
import sys
D = -1
def step(n): return n // 2 if n % 2 == 0 else (3 * n + D) // 2
def cls(n):
    seen = set()
    while n >= 65536 or n not in seen:
        if n < 65536: seen.add(n)
        n = step(n)
    cyc = [n]; z = step(n)
    while z != n: cyc.append(z); z = step(z)
    return min(cyc)
A = lambda u: 2**40 * u - D
B = lambda u: 2**63 * u - 5 * D
par = {}
def find(x):
    par.setdefault(x, x)
    while par[x] != x: x = par[x]
    return x
def union(a, b):
    a, b = find(a), find(b)
    if a != b: par[max(a, b)] = min(a, b)
for u in range(1, 5):
    ca, cb = cls(A(u)), cls(B(u)); union(ca, cb); print('left', u, 'joins classes', ca, cb)
for q, tag in ((21, 'up'), (5, 'down')):
    a, b = cls(9 * q), cls(27 * q)
    print(tag, 'q', q, '9q class', a, '27q class', b, '-> joined' if find(a) == find(b) else '-> separate (trit holds)')
print('classes of 1,5,17 after doors:', find(1), find(5), find(17))
# transported Ticket.choice: some c in {1+36q, 1+72q}, c%9==1, with c and 9c-1 separate (rank c >= price >= rank d automatic for non-doors)
for q, tag in ((21, 'up'), (5, 'down')):
    for c in (1 + 36 * q, 1 + 72 * q):
        a, b = cls(c), cls(9 * c - 1)
        print('choice', tag, 'c', c, 'valid', c % 9 == 1, 'class c', a, 'class 9c-1', b, 'separate' if find(a) != find(b) else 'joined')
# Bill at corner x (and the analogous z-side values for Fee): trit 9x vs 27x; choice c in {1+36x, 1+72x} with c vs 9c-1
for x, tag in ((15, 'Bill x'), (5, 'Fee z')):
    a, b = cls(9 * x), cls(27 * x)
    print(tag, x, 'trit 9x class', a, '27x class', b, 'separate' if find(a) != find(b) else 'JOINED')
    for c in (1 + 36 * x, 1 + 72 * x):
        print('   c', c, 'valid', c % 9 == 1, 'class c', cls(c), 'class 9c-1', cls(9 * c - 1), 'separate' if find(cls(c)) != find(cls(9 * c - 1)) else 'joined')
