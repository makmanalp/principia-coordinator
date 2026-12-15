#!/usr/bin/env python3
"""For random u (plus extremes 0, 6560): own search of a tuple (search_fe79_4ef2.find), pure lift t_H, then exact integer
endpoint replays (both contacts, W1=81000 n, fee ratio < bound) for several (h,t,v). usage: sample_fe79_4ef2.py seed count procs"""
import sys, random, os, importlib.util
from fractions import Fraction
from multiprocessing import Pool
here = os.path.dirname(os.path.abspath(__file__))
def load(n):
    s = importlib.util.spec_from_file_location(n, os.path.join(here, n + '.py')); m = importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
S = load('search_fe79_4ef2')
def Tit(n, k):
    for _ in range(k): n = n >> 1 if n % 2 == 0 else (3*n+1) >> 1
    return n
def W1(b):
    assert b % 288 == 244; k = b // 288; assert (56 + 72*k) % 2**19 != 0
    return 1000*(128 if k % 12 == 9 else 81)*b
def one(u):
    rng = random.Random(u)
    r = S.find(u, 120)
    if r is None: return (u, None, 0, 0)
    P, b, s, L, U = r; H = max(8, 26 - s)
    while not 900 * 2**(H+s+25+b) < 99 * 3**(H+2): H += 1
    t = u % 3**8; d = 8; assert pow(2, 812+b+66*t, 3**10) == P % 3**10
    while d < H:
        for c in range(3):
            cand = t + c*3**d
            if pow(2, 812+b+66*cand, 3**(d+3)) == P % 3**(d+3): t = cand; break
        else: return (u, 'nolift', 0, 0)
        d += 1
    ok = n = 0
    bound = lambda h: Fraction(900 * 2**(h+s+25+b), 99 * 3**(h+2))
    for h in [H, H+1, H+2, 94 if 94 >= H else H+3] + [rng.randint(H, H+40) for _ in range(2)]:
        for q in range(3):
            tt = rng.randint(0, 6); a = 812 + 66*tt; m = 3**(h+2); v0 = P*pow(2, -(a+b), m) % m or m
            v = v0 + m*rng.choice([0, 1, rng.getrandbits(120)])
            N = v << (a+b); Z = (N-P)//m; w = h + s + 25
            B = (v << a) - 12; C = 9*(Z << w) - 908
            g = v % 9 == 1 and C > 0 and B % 1152 == 244 and C % 1152 == 244
            TaB = Tit(B, a); TaRB = Tit(9*B-1, a)
            g &= TaB == 3**(a-4)*v - 1 and TaRB == 3**(517+42*tt)*v - 17
            clk = w + a + b
            g &= Tit(9*C-1, clk) == TaB and Tit(C, clk) == TaRB
            g &= W1(C) == 81000*C and W1(B) == 81000*B and Fraction(W1(C), W1(B)) < bound(h) < 1
            n += 1; ok += bool(g)
    return (u, (P, b, s, H), ok, n)
if __name__ == "__main__":
    seed, k, procs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed); us = [0, 6560] + [rng.randrange(6561) for _ in range(k)]
    tot = totn = nohit = 0; Hs = []
    with Pool(procs) as p:
        for u, tup, ok, n in p.imap_unordered(one, us):
            if tup is None or tup == 'nolift': nohit += 1; print(u, "no tuple/lift", tup, flush=True); continue
            tot += ok; totn += n; Hs.append((tup[3], u))
            if ok != n: print("FAIL replay", u, tup, ok, n, flush=True)
    print(f"sample: {len(us)-nohit}/{len(us)} u with own tuple+pure lift; endpoint replays {tot}/{totn}; H range {min(Hs)} .. {max(Hs)}")
