import random
H0, HS = 571723570, 301989888
words = [(0, 8), (18, 32), (10, 64), (90, 128), (186, 256), (14, 16), (61, 256), (3, 4)]
random.seed(7)
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
N = 4000; Ks = [33, 41, 60, 110, 200, 400, 800, 1600]; first = []
n = 0
while n < N:
    w = random.getrandbits(1200)
    if any(w % m == a for a, m in words): continue
    n += 1; x = H0 + HS * w; y = 9 * x - 1; f = None
    for k in range(1, 1601):
        x = T(x); y = T(y)
        if x == y: f = k; break
    first.append(f)
for K in Ks:
    u = sum(1 for f in first if f is None or f > K)
    print(K, 'unmerged fraction of complement', u / N, ' *sqrt(K)=', round(u / N * K**0.5, 3))
