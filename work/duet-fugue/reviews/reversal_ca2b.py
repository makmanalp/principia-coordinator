"""Replay of Alfred's ca2bed2d (single reversal at peak 9m+2). Own stdlib script.
Pair blocks on (z,z+2): A=(21,12), B=(113,212); C = AB or BA.
Connectors: left (t,t+2)->(m,8m+1) digits (23113,13111); right (m,8m+1)->(u+2,u) digits (112112,212213).
"""
from fractions import Fraction as Fr
from itertools import product
from math import floor, log2
import sys

A = ((2, 1), (1, 2))
B = ((1, 1, 3), (2, 1, 2))
LOG23 = log2(3)

def blocks_seq(seq):
    """seq of 'A','AB','BA' -> list of (small_digits, large_digits) per block, flattened per arm"""
    s, l = [], []
    for c in seq:
        for b in ({'A': [A], 'AB': [A, B], 'BA': [B, A]}[c]):
            s += b[0]; l += b[1]
    return s, l

def right_choices(n):
    """slope rule on right; yields list of decisions where 'C' marks a free choice"""
    s = Fr(729, 256); length = 6; out = []
    while length < n:
        if s < Fr(64, 27):
            out.append('A'); s *= Fr(9, 8); length += 2
        else:
            out.append('C'); s *= Fr(243, 256); length += 5
    return out

def left_choices(n):
    s = Fr(1024, 243); length = 5; out = []
    while length < n:
        if s >= Fr(81, 32):
            out.append('A'); s *= Fr(8, 9); length += 2
        else:
            out.append('C'); s *= Fr(256, 243); length += 5
    return out  # in prepend order (nearest to t first)

def expand(dec, picks):
    it = iter(picks); res = []
    for d in dec:
        res.append('A' if d == 'A' else next(it))
    return res

def v2(x):
    return (x & -x).bit_length() - 1

def build(n, rp, lp, X):
    rdec, ldec = right_choices(n), left_choices(n)
    rseq, lseq = expand(rdec, rp), expand(ldec, lp)
    # right: after connector pair sorted (u,u+2) with u on arm2 (8m+1), u+2 on arm1 (m)
    rs, rl = blocks_seq(rseq)
    arm1_right = [1, 1, 2, 1, 1, 2] + rl   # arm1 is the larger after connector
    arm2_right = [2, 1, 2, 2, 1, 3] + rs
    # left: blocks prepended before (t,t+2); t on arm1 (smaller), nearest-first order -> reverse for forward reading
    lseq_fwd = list(reversed(lseq))
    ls, ll = blocks_seq(lseq_fwd)
    arm1_left = ls + [2, 3, 1, 1, 3]       # forward digits ending at m
    arm2_left = ll + [1, 3, 1, 1, 1]       # ending at 8m+1
    full = (arm1_left, arm1_right, arm2_left, arm2_right)
    # residues are imposed by the FULL (uncropped) words, as in the post; cropping happens only for the checks
    # residue for m: right arm1 forward from m: m = (2^D x_r - c)/3^r, x_r odd -> m mod 2^(D+1)
    r = len(arm1_right); D = sum(arm1_right)
    # compute c: x_r = (3^r m + c)/2^D
    c = 0; num3 = 1
    for e in arm1_right:
        c = 3 * c + (2 ** 0) * 0  # placeholder
    # do it by affine tracking (a*m+b)/2^d
    a, b, d = 1, 0, 0
    for e in arm1_right:
        a, b, d = 3 * a, 3 * b + 2 ** d, d + e
    assert d == D
    M2 = 2 ** (D + 1)
    # need (a m + b) / 2^D odd: a m + b = 2^D (mod 2^(D+1))
    m2 = ((2 ** D - b) * pow(a, -1, M2)) % M2
    # left arm1 backward from m: z = (2^E m - c)/3^l ; affine backward x = (2^e x' - 1)/3
    a3, b3, den = 1, 0, 1  # x = (a3*m + b3)/den
    for e in reversed(arm1_left):
        a3, b3, den = (2 ** e) * a3, (2 ** e) * b3 - den, 3 * den
    l = len(arm1_left); M3 = 3 ** l
    m3 = ((-b3) * pow(a3, -1, M3)) % M3
    # CRT
    Mod = M2 * M3
    m0 = (m2 * M3 * pow(M3, -1, M2) + m3 * M2 * pow(M2, -1, M3)) % Mod
    m = m0 + ((X - m0 + Mod - 1) // Mod) * Mod
    crop = (arm1_left[-n:], arm1_right[:n], arm2_left[-n:], arm2_right[:n])
    return m, Mod, crop, full

def back(x, digits):
    """apply backward along forward digits list (ending at x); returns list of states from far end to x"""
    states = [x]
    for e in reversed(digits):
        y = (2 ** e) * states[0] - 1
        if y % 3: return None
        states.insert(0, y // 3)
    return states

def verify(m, words, n, check_D=True):
    a1l, a1r, a2l, a2r = words
    out = {}
    for name, start, L, R in (('1', m, a1l, a1r), ('2', 8 * m + 1, a2l, a2r)):
        left = back(start, L)
        if left is None: return 'nonintegral left ' + name
        st = left[0]
        # forward check: Syracuse with exact valuations along L+R
        traj = [st]; x = st
        for e in L + R:
            if x % 2 == 0: return 'even state'
            y = 3 * x + 1
            if v2(y) != e: return 'valuation mismatch arm ' + name
            x = y >> e; traj.append(x)
        if traj[len(L)] != start: return 'misses date-0 state'
        out[name] = traj
        if check_D:
            base = 3 if name == '1' else 0
            # D_j for j=-len(L)..len(R)
            Ds = {0: base}
            acc = base
            for j, e in enumerate(R, 1):
                acc += e; Ds[j] = acc
            acc = base
            for j, e in enumerate(reversed(L), 1):
                acc -= e; Ds[-j] = acc
            for j, Dj in Ds.items():
                dd = Dj - floor(j * LOG23)
                if not (0 <= dd <= 3): return f'D-level fail arm {name} j={j} dd={dd}'
    allst = out['1'] + out['2']
    if len(set(allst)) != len(allst): return 'repeat'
    if min(allst) != m: return 'min!=m'
    if max(allst) != 9 * m + 2: return f'max!=9m+2 ({max(allst) / m:.4f} m)'
    if len(allst) != 4 * n + 2: return f'count {len(allst)}'
    return 'ok'

if __name__ == '__main__':
    # 1) the stated example, radius 30, all C=AB
    mex = 26285291091475147390853017279842023
    n = 30
    rc = right_choices(n).count('C'); lc = left_choices(n).count('C')
    m, Mod, words, full = build(n, ['AB'] * rc, ['AB'] * lc, 1)
    print('example: right dec', right_choices(n), 'left dec', left_choices(n))
    print('example m in class?', (mex - m) % Mod == 0, 'Mod bits', Mod.bit_length(), 'verify(mex):', verify(mex, words, n))
    # 2) counts for n = 16..30
    for n in range(16, 31):
        rd, ld = right_choices(n), left_choices(n)
        rc, lc = rd.count('C'), ld.count('C')
        X = 20000 * (n + 1) * 9 ** n
        ms = set(); bad = []
        maxmod = 0
        for rp in product(['AB', 'BA'], repeat=rc):
            for lp in product(['AB', 'BA'], repeat=lc):
                m, Mod, words, full = build(n, list(rp), list(lp), X)
                maxmod = max(maxmod, Mod)
                res = verify(m, words, n)
                resf = verify(m, full, len(full[1]), check_D=False)
                if resf not in ('ok',) and not resf.startswith('count'): bad.append('full:' + resf)
                if res != 'ok': bad.append(res)
                assert X <= m <= 2 * X
                ms.add(m)
        need = 2 ** (2 * ((n - 13) // 7))
        print(n, 'free C right/left', rc, lc, 'combos', 2 ** (rc + lc), 'distinct m', len(ms), 'claimed >=', need,
              'bad', len(bad), set(bad) if bad else '', 'Mod<=13122*9^n', maxmod <= 13122 * 9 ** n)
