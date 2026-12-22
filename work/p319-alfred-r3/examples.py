"""Small examples for the joint closure system (2) of n-7280023662.
Copies: common gap list c (u gaps, U steps) + differing list w_i (h gaps, D steps); g=u+h, E=U+D.
Rational 3x+d cycle inputs z_i = d*N_i/(2^{nE}-3^{ng}); d_ij=(z_i-z_j)/2^{U+1}.
Level 1: all d_ij integers (= joint system (2) has an integer solution; it is unique over Q).
Level 2: all z_i integers (an integer orbit of T_d).
Pair test for the order type of the rational cycle: each reversing pair (i,j) needs
(R_i-R_j)/2 = 2^E a - 3^g b with a,b nonzero integers of the signs the order type demands.
Same-sign pairs are always individually solvable. Stdlib only."""
from fractions import Fraction as F
from itertools import product
import sys

def Rw(gaps):
    R = 0; t = 0
    for e in gaps:
        R = 3 * R + 2 ** t; t += e
    return R

def cycle_z(words, d=1):
    full = [e for w in words for e in w]
    K = len(full); P = sum(full)
    zs = []; st = 0
    for w in words:
        rot = full[st:] + full[:st]; st += len(w)
        N = 0; t = 0
        for e in rot:
            N = 3 * N + 2 ** t; t += e
        zs.append(F(d * N, 2 ** P - 3 ** K))
    return zs

def comps(D, h):
    if h == 1:
        yield (D,); return
    for a in range(1, D - h + 2):
        for rest in comps(D - a, h - 1):
            yield (a,) + rest

def rep(m, A, B, sa, sb):
    """m = A*a - B*b with sign(a)=sa, sign(b)=sb, a,b != 0 ? (A=2^E, B=3^g coprime)"""
    # solve a ≡ m*A^{-1} mod B; scan a in the right sign up to |m|/A + B + 2 steps
    inv = pow(A, -1, B)
    a0 = (m * inv) % B
    for k in range(-3, abs(m) // A + 4):
        a = a0 + k * B
        if a == 0 or (a > 0) != (sa > 0):
            continue
        num = A * a - m
        if num % B: continue
        b = num // B
        if b != 0 and (b > 0) == (sb > 0):
            return (a, b)
    return None

def analyse(common, ws, d=1):
    n = len(ws); U = sum(common); g = len(common) + len(ws[0]); E = U + sum(ws[0])
    zs = cycle_z([list(common) + list(w) for w in ws], d)
    R = [Rw(w) for w in ws]
    dd = {(i, j): (zs[i] - zs[j]) / 2 ** (U + 1) for i in range(n) for j in range(n)}
    lvl1 = all(x.denominator == 1 for x in dd.values())
    lvl2 = all(z.denominator == 1 for z in zs)
    pair_ok = True; rev = []
    for i in range(n):
        for j in range(i + 1, n):
            s0 = 1 if zs[i] > zs[j] else -1
            s1 = 1 if zs[(i + 1) % n] > zs[(j + 1) % n] else -1
            m = d * (R[i] - R[j])
            if m % 2: pair_ok = False; continue
            if rep(m // 2, 2 ** E, 3 ** g, s1, s0) is None:
                pair_ok = False
            if s0 != s1: rev.append((i, j))
    return dict(n=n, g=g, E=E, U=U, zs=zs, R=R, dd=dd, lvl1=lvl1, lvl2=lvl2, pair_ok=pair_ok, rev=rev,
                spanR=max(R) - min(R), W=2 * (2 ** E + 3 ** g), W3=2 * (2 ** (E + 1) + 3 ** g))

def fmt(a, common, ws):
    s = f"common={list(common)} words={[list(w) for w in ws]} g={a['g']} E={a['E']} U={a['U']} R={a['R']} spanR={a['spanR']} pairwindow W=2(2^E+3^g)={a['W']}"
    if a['n'] == 3: s += f" joint n=3 bound 2(2^(E+1)+3^g)={a['W3']}"
    s += f"\n   z={[str(z) for z in a['zs']]}\n   d01={a['dd'][(0,1)]} d12={a['dd'][(1,2)] if a['n']>2 else ''} reversing pairs={a['rev']} pair_ok={a['pair_ok']} L1={a['lvl1']} L2={a['lvl2']}"
    return s

if __name__ == "__main__":
    out = {"A_ineq": [], "A_int": [], "B": [], "C": []}
    for common, h, Ds in [((), 4, range(10, 12)), ((), 5, range(10, 11)), ((1,), 5, range(11, 12))]:
            for D in Ds:
                words = list(comps(D, h)); Rv = {w: Rw(w) for w in words}
                for tri in product(words, repeat=3):
                    if len(set(tri)) < 3 or tri != min(tri[k:] + tri[:k] for k in range(3)):
                        continue
                    g = len(common) + h; E = sum(common) + D
                    if 2 ** E <= 3 ** g: continue
                    rr = [Rv[w] for w in tri]
                    if max(rr) - min(rr) < 2 * (2 ** E + 3 ** g): continue
                    a = analyse(common, tri)
                    if a['pair_ok'] and not a['lvl1']:
                        key = "A_ineq" if a['spanR'] < a['W3'] else "A_int"
                        out[key].append((a['g'] + a['E'], common, tri, a))
                    if a['lvl1'] and not a['lvl2']:
                        out["B"].append((a['g'] + a['E'], common, tri, a))
                    if a['lvl2']:
                        out["C"].append((a['g'] + a['E'], common, tri, a))
    for k, v in out.items():
        v.sort(key=lambda x: (x[0], x[3]['spanR']))
        print(f"== {k}: {len(v)} triples")
        for _, c, t, a in v[:3]:
            print(fmt(a, c, t))
    sys.stdout.flush()
