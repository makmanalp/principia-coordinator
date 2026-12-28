"""Replay attempt of n-8f108393b7 section 6 finite checks (own stdlib code)."""
from math import gcd
pairs = [(k, p) for k in range(3, 56) for p in range(1, k) if gcd(k, p) == 1]
print('coprime pairs', len(pairs), 'tests if (k-1)*5 each:', sum((k-1)*5 for k, p in pairs))
fails = tests = idfail = 0; worst = 0.0
for k, p in pairs:
    Y = lambda i: (31*(i % k)**2 + (7*p+1)*(i % k)) % 37
    v = [Y(i+1) - Y(i) for i in range(k)]; b = [Y(i+p) - Y(i) + 37 for i in range(k)]
    V = lambda i: v[i % k]; Bb = lambda i: b[i % k]
    d = [V(i) - V(i-1) for i in range(k)]; Dd = lambda i: d[i % k]
    # signed identity (3): J(t)+J(p-t)=0
    for t in range(k):
        J = lambda tt: sum(Bb(i)*Dd(i+tt) for i in range(k))
        if J(t) + J(p - t) != 0: idfail += 1
    T = 1 + ((13*p + 7) % k); R = 1 + (p % 5)
    Bset = {0}
    U = set((x + t*p) % k for x in Bset for t in range(T))
    def dist(i): return min(min((i - u) % k, (u - i) % k) for u in U)
    chi = [min(1.0, dist(i)/R) for i in range(k)]
    w = [sum(chi[(i + t*p) % k] for t in range(T))/T for i in range(k)]
    W = lambda i: w[i % k]
    for h in range(1, k):
        X = [V(i+h) - V(i) for i in range(k)]; B = [Bb(i+h) - Bb(i) for i in range(k)]
        Xf = lambda i: X[i % k]; Bh = lambda i: B[i % k]
        D = [Xf(i) - Xf(i-1) for i in range(k)]; Dh = lambda i: D[i % k]
        sX2 = sum(x*x for x in X)
        supBX = max(sum(abs(Bh(i)*Xf(i+t)) for i in range(k)) for t in range(k))
        for s in range(-2, 3):
            tests += 1
            lhs = sum(W(i)*Bh(i)*(Dh(i+p+s) + Dh(i-s)) for i in range(k))
            bound = sX2/T + (4 + 4*abs(s))*supBX/R
            if abs(lhs) > bound + 1e-9: fails += 1
            worst = max(worst, abs(lhs)/bound if bound else 0)
print('identity (3) failures', idfail, ' (9) tests', tests, 'failures', fails, 'max ratio', round(worst, 4))
