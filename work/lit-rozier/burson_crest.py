# Exact checks: Burson's odd link n ~ 3n+2 is, after forced shortcut steps, a tower jump at a crest divisible by 3
# (Cadogan's family y = 2 mod 3) or a forced fork.  T = shortcut map.
from collections import Counter
def T(n): return (3*n+1)//2 if n & 1 else n//2
N = 10**6
kinds = Counter(); hit = Counter()
for n in range(1, N, 2):
    k = ((n+1) & -(n+1)).bit_length() - 1; u = (n+1) >> k          # n = 2^k u - 1, u odd
    x, z = n, 3*n+2
    for i in range(k):
        assert z == 3*x+2 and x & 1          # odd-run transport: T(3x+2) = 3T(x)+2 for odd x
        x, z = T(x), T(z)
    m = x; assert m == 3**k*u - 1 and z == 3*m+2 and m % 2 == 0
    if m % 4 == 2:
        assert T(T(m)) == T(T(z)); kinds['fork'] += 1               # forced merge after 2 more steps
    else:
        y = m // 4; assert y % 3 == 2 and T(T(m)) == y and T(T(z)) == 9*y+2
        kinds['crest'] += 1
        if y < 20000: hit[y] += 1
print(dict(kinds))
# coverage: every y = 2 mod 3 is hit exactly v3(4y+1) times (starts n_j = 2^j 3^(k-j) u - 1, j=1..k)
def v3(x):
    c = 0
    while x % 3 == 0: x //= 3; c += 1
    return c
ok = all(hit[y] == v3(4*y+1) for y in range(2, 20000, 3) if 2**v3(4*y+1) * (4*y+1) // 3**v3(4*y+1) < N)
print("every y=2 mod 3 below 20000 hit v3(4y+1) times:", ok, "| y not 2 mod 3 hit:", sum(1 for y in hit if y % 3 != 2))
# Cadogan's family: 9n+4 ~ 3n+1 (n odd)  <=>  y ~ 6y+1 with y=(3n+1)/2, T(6y+1)=9y+2
assert all(((3*n+1)//2) % 3 == 2 and 9*n+4 == 6*((3*n+1)//2)+1 for n in range(1, 10**5, 2))
# Sufficiency replay: label propagation using ONLY shortcut invariance, P(1), and P(y)->P(9y+2) for y = 2 mod 3,
# following the induction (even: n/2; 5 mod 6: (2n-1)/3; else Burson link at a smaller odd n', slid up its odd run).
import sys; sys.setrecursionlimit(10000)
def smaller_reason(n):
    """return m < n with P(m) => P(n) derivable from the three rules (checked identities)."""
    if n % 2 == 0: return n//2
    if n % 6 == 5: m = (2*n-1)//3; assert T(m) == n; return m
    if n % 6 == 1:
        j = (n-1)//6
        if j % 2 == 0: m = T(T(n)); assert m < n; return m
        b = 3*j                       # T(n) = 3b+2, b odd
        assert T(n) == 3*b+2
    else:
        j = (n-3)//6
        if j % 2 == 1: m = T(T(n)); assert m < n; return m
        b = 3*j+1; assert T(n) == 3*b+2 and b % 2 == 1
    # odd link at b < n: slide up the odd run to the crest (y = 2 mod 3) or a fork
    x = b
    while x & 1: x = T(x)
    if x % 4 == 0: assert (x//4) % 3 == 2
    return b
assert all(smaller_reason(n) < n for n in range(2, 300000))
print("induction replay ok for 2 <= n < 300000 (every n reduced to a smaller one using only y = 2 mod 3 links)")
