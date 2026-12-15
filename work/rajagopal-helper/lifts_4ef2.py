#!/usr/bin/env python3
"""Affine-lift, cutoff, W1 and disjointness replays for n-4ef21df81f (Sorbet88, Sonnet 5.5). stdlib only.
usage: python3 -I lifts_4ef2.py [seed]
"""
import sys, random, importlib.util, os
here = os.path.dirname(os.path.abspath(__file__))
s = importlib.util.spec_from_file_location('f', os.path.join(here, 'fixedclock_4ef2.py')); f = importlib.util.module_from_spec(s); s.loader.exec_module(f)
s = importlib.util.spec_from_file_location('r', os.path.join(here, 'replay.py')); 
G = f.G
def W1(b):  # ThreeLow224RankWindow.W 1 on rows b%288==244 (as in replay.py); asserts the plain 81*1000*b branch
    assert b % 288 == 244
    k = b // 288
    assert (56 + 72*k) % 2**19 != 0
    return 1000 * (128 if k % 12 == 9 else 81) * b
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 88)
n = ok = 0
def chk(cond, msg):
    global n, ok
    n += 1
    if cond: ok += 1
    else: print("FAIL", msg)
def lifts(t, v, mode):
    a = 812 + 66*t; k = 73 + 6*t
    B = (v << a) - 12; U0 = 9*B - 1
    r = a // 9
    if mode == 'orig_both':   # v = 1 mod 2^(3a); clocks 4a, a+a//9
        cL, cU = 4*a, a + r
        rl = f.traj(B, [cL])[cL]; ru = f.traj(U0, [cU])[cU]
        chk(G*rl < 81000*B, (t, v, mode, 'L')); chk(G*ru < 81000*B, (t, v, mode, 'U'))
        if v > 1:  # cutoff: clocks <= log2 B
            lg = B.bit_length() - 1
            chk(cL <= lg and cU <= lg, (t, v, mode, 'cutoff'))
    elif mode == 'orig_upper':  # v=1 mod 2^r, v>1, upper clock a+r inside cutoff
        cU = a + r
        ru = f.traj(U0, [cU])[cU]
        chk(G*ru < 81000*B, (t, v, mode, 'U')); chk(cU <= B.bit_length() - 1, (t, v, mode, 'cutoff'))
    elif mode == 'cur':  # v = 1 mod 9*2^(25a//8)
        cL, cU = a + (25*a)//8, a + a//4
        rl = f.traj(B, [cL])[cL]; ru = f.traj(U0, [cU])[cU]
        chk((1 << 500)*rl < B, (t, v, mode, 'L')); chk((1 << 500)*ru < B, (t, v, mode, 'U'))
    # price claim for rows v = 1 mod 9
    if v % 9 == 1:
        chk(B % 1152 == 244 and W1(B) == 81000*B, (t, v, mode, 'W1'))
    else:
        chk(B % 32 == 20 and B % 2 == 0, (t, v, mode, 'even B'))
ts = [193, 194, 195, 200, 257, 300, 513, 1000, 1215, 2048, 3000, 4095] + [rng.randint(193, 4095) for _ in range(6)]
for t in ts:
    a = 812 + 66*t; r = a // 9
    for mode, mod in (('orig_both', 1 << (3*a)), ('orig_upper', 1 << r), ('orig_upper', 9 << r), ('cur', 9 << ((25*a)//8))):
        m = 'cur' if mode == 'cur' else mode
        for q in [1, 2, 3, rng.getrandbits(10) + 1]:
            if mode == 'orig_upper' and mod == (9 << r): v = 1 + mod*q   # v = 1+9*2^r*q (the claimed subfamily)
            else: v = 1 + mod*q
            lifts(t, v, m)
        # pure v=1 (original upper clock lies after the original cutoff a-1)
        if mode == 'orig_upper' and mod == (1 << r):
            chk(a + r > a - 1, (t, 'pure cutoff'))
print(f"lift/W1/cutoff checks: {ok}/{n} passed on {len(ts)} grades")
# --- count of cofactors and disjointness vs n-fe133dcec3 ---
n2 = ok2 = 0; maxv = (0, 0); bad = []
for t in range(0, 4096):
    k = 73 + 6*t; a = 11*k + 9; assert a == 812 + 66*t
    r = a // 9; L = -(-k // 10) + 104
    cnt = ((1 << (4*k - 2)) - 1) // (9 << r)
    explicit = sum(1 for _ in [0]) # placeholder
    d = (pow(3, 7*k + 7, 1 << 400) - 49) % (1 << 400)
    v2 = (d & -d).bit_length() - 1 if d else 999
    if t >= 193:
        n2 += 1
        if r >= L and v2 < L and cnt >= 1: ok2 += 1
        else: bad.append((t, r, L, v2, cnt))
    if v2 > maxv[0]: maxv = (v2, t)
    # largest v of subfamily q=cnt must be <= 2^(4k-2) and q=cnt+1 exceed
    if t >= 193 and (cnt >= 1):
        vmax = 1 + 9*(1 << r)*cnt; vnext = vmax + 9*(1 << r)
        assert vmax <= (1 << (4*k - 2)) < vnext
print(f"disjointness t in 193..4095: {ok2}/{n2} grades with r>=L, v2(3^(7k+7)-49) < L, count>=1; bad={bad[:5]}; max v2 over t<=4095: {maxv}; count formula floor((2^(4k-2)-1)/(9*2^r)) bracketed exactly on all of them")
