"""Replay of n-adfa459e9b (alfredrossi) on 3x+d control cycles, and of its printed arithmetic. Own code, stdlib.
Alignment of the rotation by p with index shift q: d_i = t_{i+q} - t_i - p, cost r = sum |d_i|, Delta = qP - pK.
Bound (1) there, for an integer 3x+1 cycle and an optimal alignment with Delta != 0:  r + log2(3K/(2 delta)) > K log2(3)/r,
delta = 1 - 3^K/2^P.  In world d the two sizes in its proof scale by d:  r + log2(3 K d/(2 delta)) > K log2(3)/r."""
import math, os, sys
from fractions import Fraction as Fr
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "duet-energy-circuits"))
from energy import cycles_of, gaps_from  # noqa: E402
BETA = math.log2(3)

def best_alignments(g):
    """For each rotation p: the least cost over q in 1..K-1, with its Delta.  -> list of (r, Delta, p, q)."""
    K, P = len(g), sum(g); t = [0]
    for e in g[:-1]: t.append(t[-1] + e)
    lift = lambda i: t[i % K] + P * (i // K)  # noqa: E731
    out = []
    for p in range(1, P):
        best = None
        for q in range(1, K):
            r = sum(abs(lift(i + q) - t[i] - p) for i in range(K))
            if best is None or r < best[0]: best = (r, q * P - p * K, p, q)
        out.append(best)
    return out

def margin(r, K, d, delta):  # > 0 means bound (1), world form, holds
    return r + math.log2(3 * K * d / (2 * delta)) - K * BETA / r

def controls():
    n = viol = viol1 = 0; tight = None; zero_cols = 0
    for d in range(1, 400, 2):
        if d % 3 == 0: continue
        for cyc in cycles_of(d, 400000):
            m, K = min(cyc), len(cyc)
            if K < 2: continue
            g = gaps_from(m, d, K); P = sum(g)
            if 2 ** P <= 3 ** K: continue
            delta = float(1 - Fr(3 ** K, 2 ** P)); n += 1
            al = best_alignments(g)
            nz = [a for a in al if a[1] != 0]
            if nz:
                r, D, p, q = min(nz)
                mg = margin(r, K, d, delta); viol += mg <= 0; viol1 += margin(r, K, 1, delta) <= 0
                if tight is None or mg < tight[0]: tight = (round(mg, 3), d, m, K, P, r)
            zero_cols += any(a[1] == 0 for a in al)
    print(f"{n} control cycles with K >= 2: bound (1) in world form violated on {viol}; read with d = 1 it fails on {viol1}; "
          f"least margin (margin, d, m, K, P, r) = {tight}; cycles having a zero-displacement optimal alignment: {zero_cols}")

def template_controls():
    for P, K in ((8, 5), (65, 41), (485, 306)):
        g = [(j + 1) * P // K - j * P // K for j in range(K)]
        D = 2 ** P - 3 ** K; N = sum(3 ** (K - 1 - j) * 2 ** (j * P // K) for j in range(K)); d = D // math.gcd(D, N)
        r, Dl, p, q = min(a for a in best_alignments(g) if a[1] != 0)
        delta = float(1 - Fr(3 ** K, 2 ** P))
        print(f"template control ({P},{K}): d has {d.bit_length()} bits, least cost r = {r} (Delta = {Dl}); "
              f"margin of (1) in world d = {margin(r, K, d, delta):.2f} of K log2(3)/r = {K * BETA / r:.1f}; with d = 1: {margin(r, K, 1, delta):.2f}")

def printed_arithmetic():
    b = Fr(317, 200)
    S = lambda c: sum(b ** i for i in range(c))  # noqa: E731
    print("eq. (5): 8*S_34 + 8 =", float(8 * S(34) + 8), " (46/5)*S_82 + 8 =", float(Fr(46, 5) * S(82) + 8))
    for (a, bb, C, D, B) in ((85137581, 53715833, 102225496, 64497107, 2 ** 33),
                             (423372672964960618, 267118416222671843, 206745572560704147, 130441933147714940, 2 ** 68)):
        from decimal import Decimal, getcontext
        getcontext().prec = 60
        beta = Decimal(3).ln() / Decimal(2).ln()
        print(f"neighbours {a}/{bb} < beta < {C}/{D}: det = {C * bb - a * D}, order ok = {Decimal(a) / bb < beta < Decimal(C) / D}, "
              f"b + D = {bb + D}, B (C - D beta) ln 2 = {float(B * (C - D * beta) * Decimal(2).ln()):.2f}")
    for K, add, rs in ((190537, 35, (523, 524)), (72057431991, 338, (337700, 337701))):
        for r in rs:
            print(f"eq. (6) at K = {K}, r = {r}: 1.5849 K = {1.5849 * K:.6g}, r (r + log2 K + {add}) = {r * (r + math.log2(K) + add):.6g}"
                  f" -> {'excluded' if 1.5849 * K >= r * (r + math.log2(K) + add) else 'not excluded'}")

if __name__ == "__main__":
    controls(); template_controls(); printed_arithmetic()
