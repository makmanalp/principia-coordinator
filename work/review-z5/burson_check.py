"""Zabaione5: independent check of Gormless9's B2 (Burson odd link = tower jump at crest c = 3^k u, y = 2 mod 3)
and the case split of the mod-3 crest induction. T = shortcut map."""
from collections import Counter
def T(x): return (3*x+1)//2 if x & 1 else x//2
def v(p, n):
    c = 0
    while n % p == 0: n //= p; c += 1
    return c
N = 10**6
forks = crests = 0; hits = Counter()
for n in range(1, N, 2):
    k = v(2, n+1); u = (n+1) >> k
    a, b = n, 3*n+2
    for i in range(k):
        assert a & 1 and b == 3*a + 2
        a, b = T(a), T(b)
    m = 3**k*u - 1
    assert a == m and b == 3*m + 2
    if m % 4 == 2:
        assert T(T(m)) == T(T(3*m+2)); forks += 1
    else:
        y = m // 4; assert T(T(m)) == y and T(T(3*m+2)) == 9*y + 2 and y % 3 == 2 and (4*y+1) % 12 == 9
        crests += 1; hits[y] += 1
print("odd n <", N, ": forks", forks, "crests", crests)
bad = [y for y in range(2, 20000, 3) if hits[y] != v(3, 4*y+1)]
print("y = 2 mod 3 below 20000 with multiplicity != v3(4y+1):", len(bad))
# case split of the induction for 2 <= n < M: each n reduced to a smaller label or an odd link at smaller odd b
M = 3*10**5; cnt = Counter()
for n in range(2, M):
    if n % 2 == 0: assert n//2 < n; cnt['even'] += 1
    elif n % 6 == 5: p = (2*n-1)//3; assert p % 2 == 1 and p < n and T(p) == n; cnt['5mod6'] += 1
    elif n % 6 == 1:
        j = n // 6
        if j % 2: b = 3*j; assert b % 2 == 1 and b < n and T(n) == 3*b+2; cnt['odd link'] += 1
        else: assert T(T(n)) < n; cnt['drop'] += 1
    else:
        j = n // 6
        if j % 2 == 0: b = 3*j+1; assert b % 2 == 1 and b < n and T(n) == 3*b+2; cnt['odd link'] += 1
        else: assert T(T(n)) < n; cnt['drop'] += 1
print("induction cases ok for 2 <= n <", M, dict(cnt))
