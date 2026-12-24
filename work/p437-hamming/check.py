"""Exact-integer spot checks for n-ef4e89b3de steps 1-4 (stdlib)."""
import math, random
from fractions import Fraction as F

def cycles(d, lim=4000):
    seen, out = set(), []
    for s in range(1, lim, 2):
        x, path = s, []
        for _ in range(3000):
            if x in seen: break
            path.append(x)
            x = x//2 if x % 2 == 0 else (3*x+d)//2
            if x in path:
                c = path[path.index(x):]
                if min(c) not in seen: out.append(c)
                seen.update(c); break
        seen.update(path)
    return out

def windows(w, m):
    S = len(w)
    return {tuple(w[(j+t) % S] for t in range(m)) for j in range(S)}

viol = 0; tests = 0
for d in [1, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47]:
    for c in cycles(d):
        i0 = c.index(min(c)); c = c[i0:] + c[:i0]; S = len(c)
        w = [x % 2 for x in c]; K = sum(w)
        if K == 0: continue
        for m in range(0, min(S, 30)):
            p = len(windows(w, m))
            if p >= S: continue
            tests += 1
            if not (2**m < max(c[:p+1])): viol += 1
        # step 4 identity (exact): 2^k x_k = 3^O x_0 prod(1 + d/(3x))
        for k in range(S+1):
            O = sum(w[:k]); pr = F(1)
            for x in c[:k]:
                if x % 2: pr *= 1 + F(d, 3*x)
            assert 2**k * c[k % S] == 3**O * c[0] * pr
print("step2 tests", tests, "violations", viol)

# template complexity <= m+1, q <= 2*min(r0,r1), level => prefix bound
def tau(K, S, b, n): return ((n+1)*K + b)//S - (n*K + b)//S
bad = 0
for _ in range(400):
    K = random.randint(2, 40); S = random.randint(K+1, 2*K)
    b = random.randint(-50, 50)
    t = [tau(K, S, b, n) for n in range(S)]
    for m in range(S+1):
        if len(windows(t, m)) > m+1: bad += 1
    # random two-level word: C(n) + h(n) counting with h in {0,1}, h periodic
    C = lambda n: (n*K + b)//S - b//S
    for _ in range(5):
        h = [0]*S
        for n in range(S):
            if random.random() < 0.2: h[n] = 1
        O = [C(n) + h[n] for n in range(S)] + [C(S) + h[0]]
        if any(O[n+1] - O[n] not in (0, 1) for n in range(S)): continue
        w = [O[n+1]-O[n] for n in range(S)]
        q1 = sum(w[n] != t[n] for n in range(S))
        t2 = [tau(K, S, b+K, n) for n in range(S)]
        q2 = sum(w[n] != t2[n] for n in range(S))
        r1 = sum(1 for n in range(S) if w[n] and h[(n+1) % S] == 1)
        r0 = sum(1 for n in range(S) if w[n] and h[(n+1) % S] == 0)
        if q1 > 2*r1 or q2 > 2*r0: bad += 1
        for k in range(S+1):
            if not (sum(w[:k]) < F(k*K, S) + 2): bad += 1
print("template/level checks bad", bad)
# odd harmonic: sum_{n<N} 1/(2n+1) <= 1 + log(2N-1)/2
print(all(sum(1/(2*n+1) for n in range(N)) <= 1 + math.log(2*N-1)/2 + 1e-12 for N in range(1, 3000)))
