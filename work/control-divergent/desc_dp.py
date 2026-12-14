#!/usr/bin/env python3
"""Exact open measure of the descent (stopping-time) forest by dynamic programming.  Stdlib only.

A class is open at depth d when every forced image so far has slope >= the class modulus, i.e. the product of the
branch multipliers stays > 1 over every prefix.  The branch digits are uniform (input A of the Tao template), so
the open measure is a count of digit words.  Cross-checked against brute force over residues (ctl.forced_orbit).

  c31, c51 : words over {even, odd}, q^odd > 2^steps on every prefix
  ouro     : state n mod 5 (one 5-adic digit, then binary digits), multiplier d = odd digit = state mod 5
  mat      : 3-adic digits; class 0 mod 3 is absorbing (T = 2x, no digit consumed, slope doubles): open for ever
"""
import sys
from fractions import Fraction
from math import log
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))   # -I drops the script folder
import ctl

def dp_q(q, D):
    cur = {0: 1}; rows = [(0, Fraction(1))]
    for i in range(1, D + 1):
        nxt = {}
        for o, c in cur.items():
            for o2 in (o, o + 1):
                if q ** o2 > 2 ** i:
                    nxt[o2] = nxt.get(o2, 0) + c
        cur = nxt
        rows.append((i, Fraction(sum(cur.values()), 2 ** i)))
    return rows

D_OF = {0: 5, 1: 1, 2: 7, 3: 3, 4: 9}
EXP = {1: (0, 0, 0), 3: (1, 0, 0), 5: (0, 1, 0), 7: (0, 0, 1), 9: (2, 0, 0)}
def dp_ouro(D):
    cur = {(s, 0, 0, 0): 1 for s in range(5)}; rows = [(0, Fraction(1))]
    for i in range(1, D + 1):
        nxt = {}; lim = 2 ** i
        for (s, a, b, c), cnt in cur.items():
            # even digit: n -> n/2, state s -> 3 s mod 5 (the parity is one uniform binary digit in every state)
            if 3 ** a * 5 ** b * 7 ** c > lim:
                k = ((3 * s) % 5, a, b, c); nxt[k] = nxt.get(k, 0) + cnt
            d = D_OF[s]; e = EXP[d]; a2, b2, c2 = a + e[0], b + e[1], c + e[2]
            if 3 ** a2 * 5 ** b2 * 7 ** c2 > lim:
                k = ((3 * (d * s + 1)) % 5, a2, b2, c2); nxt[k] = nxt.get(k, 0) + cnt
        cur = nxt
        rows.append((i, Fraction(sum(cur.values()), 5 * 2 ** i)))
    return rows

def brute(mp, M_list):
    out = []
    for M in M_list:
        op = 0
        for r in range(M):
            orb, run = ctl.forced_orbit(mp, r, M)
            if not any(Y < M for (_, Y) in orb[1:]): op += 1
        out.append((M, Fraction(op, M)))
    return out

def mat_exact(D):
    """Matthews map, exact by walking the 3-adic tree with merged states (class, e7, digits)."""
    # state: (cls, e, k): number has consumed k digits, ratio 7^e/3^(steps from classes 1,2) ; steps = k' tracked as s
    cur = {(1, 0, 0): Fraction(1, 3)}      # (class, e7, s = steps taken through classes 1 and 2)
    absorbed = Fraction(1, 3); rows = [(1, absorbed + Fraction(1, 3), absorbed)]
    for depth in range(2, D + 1):
        nxt = {}
        for (cls, e, s), mu in cur.items():
            e2, s2 = (e + 1, s + 1) if cls == 1 else (e, s + 1)
            if 7 ** e2 <= 3 ** s2: continue                # descended: closed
            absorbed += mu / 3
            for c2 in (1, 2):
                k = (c2, e2, s2); nxt[k] = nxt.get(k, 0) + mu / 3
        cur = nxt
        # a class-2 state will close at its next step unless 7^e > 3^(s+1); count it open only if it survives
        openm = absorbed + sum(mu for (cls, e, s), mu in cur.items() if cls == 1 or 7 ** e > 3 ** (s + 1))
        rows.append((depth, openm, absorbed))
    return rows

if __name__ == "__main__":
    D = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    for q, name in ((3, "c31"), (5, "c51")):
        rows = dp_q(q, D)
        b = brute(ctl.MAPS[name], [2 ** i for i in (4, 8, 12)])
        assert all(rows[i][1] == b[k][1] for k, i in enumerate((4, 8, 12))), name
        print("# %s descent forest, open measure R_d (exact DP; brute-force check at d = 4, 8, 12 passed)" % name)
        for d in (4, 8, 12, 16, 20, 30, 40, 60, 80, 100, 150, 200, 300, 400):
            if d <= D: print("%s d=%3d  R=%.6e" % (name, d, rows[d][1]))
        print("%s decay: log2(R_%d/R_%d)/%d = %.5f per digit" % (name, D, D // 2, D - D // 2, log(rows[D][1] / rows[D // 2][1], 2) / (D - D // 2)))
    Do = min(D, 110)
    rows = dp_ouro(Do)
    mp = ctl.MAPS["ouro"]
    b = brute(mp, [5 * 2 ** i for i in (4, 8, 11)])
    assert all(rows[i][1] == b[k][1] for k, i in enumerate((4, 8, 11))), ("ouro", [rows[i][1] for i in (4, 8, 11)], b)
    print("# ouro descent forest, open measure at one 5-adic digit + d binary digits (exact DP; brute-force check at d = 4, 8, 11 passed)")
    for d in (4, 8, 12, 16, 20, 30, 40, 60, 80, 100, 110):
        if d <= Do: print("ouro d=%3d  R=%.6e" % (d, rows[d][1]))
    print("ouro decay: log2(R_%d/R_%d)/%d = %.5f per digit" % (Do, Do // 2, Do - Do // 2, log(rows[Do][1] / rows[Do // 2][1], 2) / (Do - Do // 2)))
    rows = mat_exact(60)
    b = brute(ctl.MAPS["mat"], [3 ** i for i in (3, 6, 9)])
    print("# mat descent forest (3-adic digits): open measure, of which absorbed in 3Z (runaway, open for ever)")
    for d, R, A in rows:
        if d in (1, 2, 3, 6, 9, 12, 20, 30, 40, 60): print("mat d=%2d  R=%.9f  absorbed=%.9f" % (d, R, A))
    print("mat brute force (cap-limited forced orbits): " + ", ".join("3^%d: %.9f" % (i, float(b[k][1])) for k, i in enumerate((3, 6, 9))))
