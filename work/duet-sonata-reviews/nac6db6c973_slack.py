# Finite-size trend of the weak consequence of (2) with I = all blocks, L = 18 and 20, exhaustive over L-bit starts.
import math, sys

LOG3 = math.log2(3)
def v(n, p):
    k = 0
    while n and n % p == 0: n //= p; k += 1
    return k
def c(y): return 0.0 if y == 0 else math.log2(abs(y)) - v(abs(y), 2) - LOG3*v(abs(y), 3)
for kind, name in (("c", "3x+1"), ("u", "ceil(3x/2)")):
    for L in (18, 20):
        best = {2: None, 3: None}
        for a in range(1 << (L - 1), 1 << L):
            x = a; lo2 = a*a; ok = True; cs = 0.0; ca = math.log2(a) - LOG3*v(a, 3)
            for i in range(3):
                x0 = x; h = 0
                for _ in range(L):
                    if kind == "u": x = (3*x + (x & 1)) >> 1; h += 1
                    elif x & 1: x = (3*x + 1) >> 1; h += 1
                    else: x >>= 1
                    if x*x < a: ok = False; break
                if not ok: break
                cs += c((x << L) - 3**h * x0)
                if i >= 1:
                    s = ca + cs - (i + 1)*L - v(x, 2)
                    if best[i + 1] is None or s < best[i + 1][0]: best[i + 1] = (s, a)
        for k in (2, 3): print("%-10s L = %d, k = %d: least slack %.2f (%.2f L) at a = %d" % (name, L, k, best[k][0], best[k][0]/L, best[k][1]), flush=True)
