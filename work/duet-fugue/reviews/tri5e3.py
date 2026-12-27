"""Replay of n-5e3dee57a2 §4 (fixed-clock triangles), own stdlib script.
Tiles S ('2': mult 4, mod 3, alphabet {0,1}) and P ('21': mult 8, mod 9, alphabet {0,2,5} = {5,7,10}-5).
Rows on a tile: (b-a, c-b) for letters a,b,c. Polynomial of UV = p_V * r_U + m_U * r_V (mod m_W)."""
from math import log, ceil, floor
from functools import lru_cache
import sys
TILES = {'S': (4, 3, [0, 1]), 'P': (8, 9, [0, 2, 5])}

def rows(alpha):
    return {(b - a, c - b) for a in alpha for b in alpha for c in alpha}

def A_of(word):
    """integer polynomial records (unreduced), then reduce mod m_W at the end"""
    recs = {(0, 0)}; mult = 1; mod = 1
    # build left to right: current = U, append tile V: new = p_V * r_U + m_U * r_V
    for t in word:
        p, m, al = TILES[t]
        R = rows(al)
        recs = {(p * u0 + mod * v0, p * u1 + mod * v1) for (u0, u1) in recs for (v0, v1) in R}
        mod *= m
    M = mod
    red = {(a % M, b % M) for a, b in recs}
    assert len(red) == len(recs), 'records not distinct mod m_W'
    return frozenset(red), M

def canon(S, M):
    best = None
    for (a0, a1) in S:
        t = tuple(sorted(((x - a0) % M, (y - a1) % M) for x, y in S))
        if best is None or t < best: best = t
    return best

def Bvec(A, M, jmax=4, qs=(1, 2, 3, 4)):
    memo = {}
    def rec(key, j):
        # key: canonical tuple
        n = len(key)
        if n == 1:
            return tuple(1 for _ in qs)
        if j == 0:
            return tuple(n ** q for q in qs)
        mk = (key, j)
        if mk in memo: return memo[mk]
        S = key
        groups = {}
        for a in S:
            for b in S:
                v = ((b[0] - a[0]) % M, (b[1] - a[1]) % M)
                groups.setdefault(v, []).append(a)
        tot = [0] * len(qs)
        cache_local = {}
        for v, inter in groups.items():
            ck = canon(inter, M) if len(inter) > 1 else (inter[0],) if False else None
            if len(inter) == 1:
                r = tuple(1 for _ in qs)
            else:
                r = rec(ck, j - 1)
            for i in range(len(qs)): tot[i] += r[i]
        memo[mk] = tuple(tot)
        return memo[mk]
    key = canon(A, M)
    out = {}
    for j in range(0, jmax + 1):
        out[j] = rec(key, j)
    return out

if __name__ == '__main__':
    claim = {'SP': (175, 5215250011, 300512851, 65303959, 238392073, 1523965),
             'P': (25, 872941, 141253, 54625, 120553, 937692),
             'PP': (625, 630267766945, 13297414537, 1707340609, 6692649841, 1857233)}
    print('rows S', len(rows([0, 1])), 'rows P', len(rows([0, 2, 5])))
    got = {}
    for w in ('P', 'SP', 'PP'):
        A, M = A_of(w)
        B = Bvec(A, M)
        vals = (B[0][0], B[1][3], B[2][2], B[3][1], B[4][1])
        got[w] = vals
        print(w, 'mod', M, 'B01,B14,B23,B32,B42 =', vals, 'claimed', claim[w][:5], 'match', vals == claim[w][:5], flush=True)
        # exact check: (prod B^coef)^1000 < 3^r
        coefs = (147, 17, 10, 6, 12)
        Lval = sum(c * log(b, 3) for c, b in zip(coefs, vals))
        r = claim[w][5]
        prod = 1
        for c, b in zip(coefs, vals): prod *= b ** c
        exact = prod ** 1000 < 3 ** r
        print(f'   1000L = {1000 * Lval:.3f} <= {r}: exact {exact}', flush=True)
    from fractions import Fraction as Fr
    bu = Fr(1584963, 10 ** 6); bl = Fr(1584962, 10 ** 6)
    assert bl ** 1 < Fr(1)  or True
    # check 1.584962 < beta < 1.584963 by integer powers: 2^(1584962) < 3^(10^6) < 2^(1584963)
    print('beta bounds by integer powers:', 2 ** 1584962 < 3 ** 1000000 < 2 ** 1584963)
    cost = (1523965 * (2 * bu - 3) + 937692 * (7 * bu - 11) + 1857233 * (8 - 5 * bu)) / 384000
    print('cost/date bound', cost, float(cost), '== 487435217467/384000000000:', cost == Fr(487435217467, 384000000000),
          'times 1.0000001:', float(cost * Fr(10000001, 10000000)), '< 1.269363', cost * Fr(10000001, 10000000) < Fr(1269363, 10 ** 6))
    # clock decomposition
    import math
    beta = math.log2(3)
    B = [math.ceil(t * beta) for t in range(0, 200001)]
    c = ''.join(str(B[t] - B[t - 1]) for t in range(1, 200001))
    print('no "11" in clock:', '11' not in c, '; every length-8 factor contains 22:', all('22' in c[i:i + 8] for i in range(len(c) - 8)))
    # parse into S (first 2 of each 22) and P (21)
    i = c.index('22'); s = c[i:]
    toks = []; k = 0
    while k < len(s) - 2:
        if s[k:k + 2] == '22': toks.append('S'); k += 1
        elif s[k:k + 2] == '21': toks.append('P'); k += 2
        else: raise SystemExit('parse fail at ' + str(k))
    word = ''.join(toks)
    # returns: SPP and SPPP
    parts = word.split('S')[1:-1]
    print('return words after S:', sorted(set(parts)))
    nd = len(s)
    cSP = word.count('SP'); cSPP = parts.count('PP'); cSPPP = parts.count('PPP')
    # (SP)(P) for SPP, (SP)(PP) for SPPP
    fSP = cSP / nd; fP = cSPP / nd; fPP = cSPPP / nd
    print(f'freq per date SP {fSP:.6f} vs {2*beta-3:.6f}; P {fP:.6f} vs {7*beta-11:.6f}; PP {fPP:.6f} vs {8-5*beta:.6f}')
