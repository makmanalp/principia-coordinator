"""Cross-checks and broken-input controls for check.py (stdlib; our own p415 elimination code as 2nd method)."""
from __future__ import annotations
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "p415-orders"))
from check import data, e_factor, construct, interp_v7, v, odd_path  # noqa: E402
from index import index_E, formula  # noqa: E402
from fractions import Fraction

print("== integer elimination (p415 index_E) vs two-table e ==")
for x0, K in [(43289359, 4), (557446308393367446658720338500159, 6), (140707679, 5), (24873078443984353030190456309599, 5)]:
    xs, es, a, As = data(x0, K)
    V, Np, g = formula(a, As)
    iK = index_E(a, As, K); iK1 = index_E(a, As, K + 1)
    e, g2 = e_factor(a, As)
    print(f"x0={x0} K={K}: elim deg K -> {Fraction(iK, V*Np)}, deg K+1 -> {Fraction(iK1, V*Np)}; two-table e={e}, g={g}")

print("== 7-adic: residue-method precision P=60 vs 120 ==")
for K in (8, 14, 20):
    x0, es, L, AK = construct(K)
    _, _, a, As = data(x0, K)
    print(K, interp_v7(a, As, 60), interp_v7(a, As, 120))

def sharp(es, h=6, wpow=2):
    K = len(es)
    As = [sum(es[:i]) for i in range(1, K + 1)]
    wsq = [pow(3**i * pow(2, -As[i - 1], 7), wpow, 7) for i in range(1, K + 1)]
    u = {i: es[i] - 1 for i in range(1, K)}
    bad = []; r = 1; n = 0
    while 1 + h * r <= K - 1:
        d = dict(u)
        for _ in range(r):
            d = {i: d[i + h] - d[i] for i in d if i + h in d}
        for i, val in d.items():
            n += 1
            if not (v(7, val) == r and (val // 7**r) % 7 == wsq[i - 1]):
                bad.append((r, i, val))
        r += 1
    return n, bad

print("== broken controls (must be rejected) ==")
x0, es, L, AK = construct(20)
n, bad = sharp(es, h=6); print("true h=6:", n, "fails", len(bad))
n, bad = sharp(es, h=3); print("wrong step h=3:", n, "fails", len(bad), "first", bad[:1])
n, bad = sharp(es, h=6, wpow=1); print("wrong residue w_i^1:", n, "fails", len(bad), "first", bad[:1])
# mutate one count by +3 (keeps 3|u) at i=7
es2 = list(es); es2[7] += 3
n, bad = sharp(es2); print("count e_7 += 3:", n, "fails", len(bad), "first", bad[:1])
# break the start: x0 == 21 mod 7^L instead of 20, same 2-adic class -> same counts, check 7 | e
M2 = 1 << (AK + 1); M7 = 7**L
x2 = x0 % M2
xb = x2 + M2 * ((21 - x2) * pow(M2, -1, M7) % M7)
_, esb, ab, Asb = data(xb, 20)
print("x0==21 mod 7^L: counts same:", esb == es, " v7(min nonconst coeff)=", interp_v7(ab, Asb), " min v7(a_i)=", min(v(7, t) for t in ab))
# drop the precision: L-1 instead of L in the discrete log (K=20, L=5 -> 4)
