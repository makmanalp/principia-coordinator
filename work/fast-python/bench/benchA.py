# Hot loop from work/keep-census/kc.py: iterate T on ~2^4096-scale ints.
import sys, time, random
MODE = sys.argv[1] if len(sys.argv) > 1 else 'int'
random.seed(1)
BITS = int(sys.argv[2]); N = int(sys.argv[3]); M = int(sys.argv[4])
xs = [random.getrandbits(BITS) | (1 << (BITS-1)) for _ in range(N)]

if MODE == 'gmpy2':
    from gmpy2 import mpz
    xs = [mpz(x) for x in xs]
def T(x): return x >> 1 if x & 1 == 0 else (3*x + 1) >> 1
def it(x, m):
    for _ in range(m): x = T(x)
    return x
# block version: k steps at once from low k bits (exact; same result)
K = 16
def table(K):
    tab = []
    for r in range(1 << K):
        a, b, c = 1, 0, r   # T^K(2^K q + r) = (3^c... ) track x = (A*q*2^K + B)/2^K form
        A, B = 1 << K, r    # value = A*q + B, divide steps
        for _ in range(K):
            if B & 1: A, B = 3*A, 3*B + 1
            A >>= 1; B >>= 1
        tab.append((A, B))   # T^K(2^K q + r) = A*q + B, A = 3^odd
    return tab
if MODE == 'block':
    TAB = table(K); MASK = (1 << K) - 1
    def it(x, m):
        while m >= K:
            A, B = TAB[x & MASK]; x = A*(x >> K) + B; m -= K
        for _ in range(m): x = T(x)
        return x
t = time.perf_counter()
out = [it(x, M) for x in xs]
dt = time.perf_counter() - t
print(MODE, BITS, N, M, sys.implementation.name, sys.version.split()[0], 'checksum', sum(out) % 1000003, 'sec %.3f' % dt)
