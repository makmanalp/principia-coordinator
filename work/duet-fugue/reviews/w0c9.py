"""Replay of n-0c99a0014e section 7 weighted identity checks (own stdlib code)."""
from math import sqrt
cases = fails = t6 = f6 = 0; worst = 0.0
for k in range(3, 26):
    for p in range(1, k):
        for u in range(1, 6):
            y = [((11*i*i + u*i + 3*u) % 17) - 8 for i in range(k)]
            q = [(u*i + 3*i*i + 4) % 13 for i in range(k)]
            Y = lambda i: y[i % k]
            v = [Y(i+1) - Y(i) for i in range(k)]
            b = [Y(i+p) - Y(i) + u - 3 for i in range(k)]
            w = [q[i % k] + q[(i+p) % k] + q[(i+2*p) % k] for i in range(k)]
            V = lambda i: v[i % k]; Bf = lambda i: b[i % k]; W = lambda i: w[i % k]
            d = [V(i) - V(i-1) for i in range(k)]; Dd = lambda i: d[i % k]
            assert all(V(i+p) - V(i) == Bf(i+1) - Bf(i) for i in range(k))
            for s in range(-2, 3):
                t6 += 1
                if sum(Bf(i)*(Dd(i+s) + Dd(i+p-s)) for i in range(k)) != 0: f6 += 1
            iR = max(abs(W(i+1) - W(i)) for i in range(k)); iT = max(abs(W(i+p) - W(i)) for i in range(k))
            for h in range(1, k):
                X = [V(i+h) - V(i) for i in range(k)]; B = [Bf(i+h) - Bf(i) for i in range(k)]
                Xf = lambda i: X[i % k]; Bh = lambda i: B[i % k]
                D = [Xf(i) - Xf(i-1) for i in range(k)]; Dh = lambda i: D[i % k]
                nX = sqrt(sum(x*x for x in X)); nB = sqrt(sum(x*x for x in B))
                for s in range(-2, 3):
                    cases += 1
                    lhs = sum(W(i)*Bh(i)*(Dh(i+p+s) + Dh(i-s)) for i in range(k))
                    A1 = sum(W(i)*(Xf(i+p)*Xf(i+p+s) - Xf(i)*Xf(i+s)) for i in range(k))
                    A2 = sum((Bh(i+1) - Bh(i))*(W(i)*Xf(i+p+s) + W(i-s)*Xf(i-s)) for i in range(k))
                    assert A1 == A2
                    bound = iT*nX*nX + (2 + 2*abs(s))*iR*nB*nX
                    if abs(lhs) > bound + 1e-9: fails += 1
print('identity (6) tests', t6, 'failures', f6)
print('(9) cases', cases, 'failures', fails)
