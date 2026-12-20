"""First-moment heuristic: expected number of valid words from alpha=P that fall below 1.

Random-3-adic model: at a step with q >= 1, P(q=j) = (2/3) 3^-(j-1), next type A/D w.p. 1/2.
M(th)[s][s'] = sum over moves s->s' of E[m^-th]; E[#paths from P to <=1] <= P^-th * sum_n 1'M^n 1.
"""
import math

def f(d: int, th: float) -> float:  # E[(2^(d+q)/3^q)^-th], q >= 1 geometric
    x = (1.5 ** th) / 3
    assert x < 1
    return (2 / 3) * 2 ** (-d * th) * 1.5 ** th / (1 - x)

def rho(th: float) -> float:
    a = f(1, th) + f(2, th) + f(3, th)
    g = f(4, th)
    m = [[0.5 * a, 0.5 * a + 16 ** -th], [4 ** -th + 0.5 * g, 0.5 * g]]  # rows A, D
    tr = m[0][0] + m[1][1]; det = m[0][0] * m[1][1] - m[0][1] * m[1][0]
    return tr / 2 + math.sqrt(tr * tr / 4 - det)

for th in [0, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 2.0, 2.5]:
    print(f"theta={th:4} rho={rho(th):.4f}")
lo, hi = 0.01, 2.0
mn = min((rho(t / 1000), t / 1000) for t in range(10, 2700))
print("min rho", mn)
# root of rho=1 below the minimum
lo, hi = 0.0, mn[1]
for _ in range(60):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if rho(mid) > 1 else (lo, mid)
print("theta* (rho=1, first root)", lo)
