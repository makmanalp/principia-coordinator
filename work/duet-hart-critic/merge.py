# Label-free: for random x in [2^k, 2^(k+1)), where do the orbits of 2x and 2x+1 (shortcut map T) first share a value?
# S(t) = fraction of pairs whose orbits have NOT met within t steps of the orbit of 2x;  low(B) = fraction whose first common value is < B.
import random, sys, math
def T(n): return n >> 1 if n & 1 == 0 else (3 * n + 1) >> 1
def orbit(n):
    o = [n]
    while n != 1:
        n = T(n); o.append(n)
    return o
random.seed(12345)
ts = [4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048]
print("k samples | S(t) for t =", ts, "| first common value < 2^10, < 2^20 | never meet above 2")
for k, ns in ((25, 40000), (50, 40000), (100, 30000), (200, 16000), (400, 8000), (800, 3000)):
    surv = [0] * len(ts); low10 = low20 = low2 = 0
    for _ in range(ns):
        x = random.randrange(1 << k, 1 << (k + 1))
        a = orbit(2 * x); pos = {v: i for i, v in enumerate(a)}
        n = 2 * x + 1
        while n not in pos:
            n = T(n)
        i = pos[n]
        for j, t in enumerate(ts):
            surv[j] += i > t
        low10 += n < 1 << 10; low20 += n < 1 << 20; low2 += n <= 2
    print(k, ns, "|", " ".join(f"{s / ns:.4f}" for s in surv), "|", f"{low10 / ns:.4f} {low20 / ns:.4f} | {low2 / ns:.4f}", flush=True)
