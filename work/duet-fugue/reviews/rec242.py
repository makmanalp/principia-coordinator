"""Replay of n-2422876322 §5 finite checks (own stdlib script)."""
from itertools import product
from math import comb
# four-date gap residues mod 81
def residues(word):
    c = [int(ch) for ch in word]
    B = [0]
    for x in c: B.append(B[-1] + x)
    s = len(c)
    # allowed digit sequences: pairs (j,j+1) with c_j=2,c_{j+1}=1 inside window need digits in {11,21,22}
    allowed = []
    for f in product((1, 2), repeat=s):
        ok = all(not (c[j] == 2 and c[j + 1] == 1) or (f[j], f[j + 1]) in ((1, 1), (2, 1), (2, 2)) for j in range(s - 1))
        if ok: allowed.append(f)
    P = lambda f: sum(3 ** j * 2 ** (B[s] - B[j + 1]) * f[j] for j in range(s)) % 81
    vals = {P(f) for f in allowed}
    diffs = {(a - b) % 81 for a in vals for b in vals}
    return len(diffs)
print('gap residues mod 81:', {w: residues(w) for w in ('1212', '2121', '2212', '1221', '2122')}, '(claimed 63,49,63,63,63)')
# (3) permutation check
cnt = 0; ok = 0
for al in range(81):
    if al % 3 == 0: continue
    for be in range(0, 81, 3):
        for ga in range(0, 81, 9):
            for de in range(0, 81, 27):
                cnt += 1
                img = {(al * k + be * comb(k, 2) + ga * comb(k, 3) + de * comb(k, 4)) % 81 for k in range(81)}
                ok += len(img) == 81
print('(3) choices', cnt, 'permutations', ok)
# fit bound: least power of 3 >= d
for d in range(1, 30):
    h = 1
    while h < d: h *= 3
    assert 2 * h + d <= 7 * d and 80 * h + d <= 241 * d, d
print('2h+d<=7d and 80h+d<=241d for d=1..29: ok; quadratic: N <', 2 * 3 + 2)
# F3 check: least h with (T-1)^d | T^h - 1 equals least power of 3 >= d (small d)
def polymod3_divides(d, h):
    # (T-1)^d | T^h - 1 over F3 <=> multiplicity of root 1 in T^h-1 >= d
    # multiplicity = 3^{v3(h)}
    v = 0; hh = h
    while hh % 3 == 0: hh //= 3; v += 1
    return 3 ** v >= d
for d in range(1, 30):
    h = next(h for h in range(1, 10 ** 4) if polymod3_divides(d, h))
    p = 1
    while p < d: p *= 3
    assert h == p
print('least h equals least power of 3 >= d: ok')

# numeric control of the theorem for starts (s=1): legal starts mod 3^n on the fixed clock, longest polynomial fits
import math
def legal(n, off=0):
    beta = math.log2(3)
    c = [math.ceil((t + off) * beta) - math.ceil((t + off - 1) * beta) for t in range(1, n + 1)]
    B = [0]
    for x in c: B.append(B[-1] + x)
    M = 3 ** n; inv = pow(2 ** B[n], -1, M)
    return {(inv * sum(3 ** (j) * 2 ** (B[n] - B[j + 1]) * f[j] for j in range(n))) % M for f in product((1, 2), repeat=n)}, M
for n in (5, 6, 7):
    S, M = legal(n)
    Sl = sorted(S)
    best = {1: 0, 2: 0}
    for d in (1, 2):
        for x0 in Sl:
            for x1 in Sl:
                if d == 1:
                    seq = [x0, x1]
                    while True:
                        nxt = (2 * seq[-1] - seq[-2]) % M
                        if nxt in S and nxt not in seq: seq.append(nxt)
                        else: break
                    best[1] = max(best[1], len(seq))
                else:
                    for x2 in Sl:
                        seq = [x0, x1, x2]
                        if len(set(seq)) < 3: continue
                        while True:
                            nxt = (3 * seq[-1] - 3 * seq[-2] + seq[-3]) % M
                            if nxt in S and nxt not in seq: seq.append(nxt)
                            else: break
                        best[2] = max(best[2], len(seq))
    print(f'n={n}: |starts|={len(S)}; longest distinct linear fit {best[1]} (bound N<{2*1+1}), quadratic fit {best[2]} (bound N<{2*3+2})')
