"""Coda: numerical test of alfredrossi 9b911a32 (Decimal, 400 digits). alpha = theta/(2-theta), theta = log2 3.
For i>=5: J_i = ceil(log2(8 i a_{i+1})), B_i = {q_i h 2^j: h<=i, j<=J_i}. Check (a) sup_{B_i} i||m alpha|| <= 16 i^3/q_i;
(b) for lambda = theta/(l - k theta) (nontrivial cycle frequencies), which blocks i contain m with 1 <= i||m lambda|| <= 2."""
from decimal import Decimal as D, getcontext
import math
getcontext().prec = 400
th = D(3).ln() / D(2).ln(); al = th / (2 - th)
def cf(x, n):
    a = []; 
    for _ in range(n):
        q = int(x); a.append(q); x = 1 / (x - q)
    return a
a = cf(al, 60)
q = [1, a[1]]  # q_0 = 1, q_1 = a_1
for i in range(2, 59): q.append(a[i] * q[-1] + q[-2])
def dist(x):
    f = x - D(math.floor(x)); return min(f, 1 - f)
I = range(5, 40)
worst = 0.0
for i in I:
    J = math.ceil(math.log2(8 * i * a[i + 1]))
    s = max(i * dist(q[i] * h * 2 ** j * al) for h in range(1, i + 1) for j in range(J + 1))
    worst = max(worst, float(s / (D(16) * i ** 3 / q[i])))
print(f"(a) max over i=5..39 of [sup i||m alpha||] / (16 i^3/q_i) = {worst:.4f} (<= 1 required)")
for (l, k) in ((5, 3), (8, 5), (11, 7), (19, 12), (27, 17), (65, 41)):
    lam = th / (l - k * th)
    hits = []
    for i in I:
        J = math.ceil(math.log2(8 * i * a[i + 1]))
        if any(1 <= i * dist(q[i] * h * 2 ** j * lam) <= 2 for h in range(1, i + 1) for j in range(J + 1)): hits.append(i)
    print(f"(b) lambda = theta/({l} - {k} theta): blocks hit for i in 5..39: {len(hits)}/{len(I)}; misses: {[i for i in I if i not in hits][:12]}")
