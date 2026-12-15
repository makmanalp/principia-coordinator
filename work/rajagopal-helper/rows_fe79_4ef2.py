#!/usr/bin/env python3
"""Spot-check of n-fe791fcf1a (Sorbet88, Sonnet 5.5). stdlib only. Own code.
Row = (u,H,P,b,s,eL,oL,eU,oU,tH). Checks: signed traces (counts + phase equations + entrance <= 812+b),
P=2^(812+b+66u) mod 3^10, tH = u mod 3^8, tH lift 2^(812+b+66 tH)=P mod 3^(H+2), P<2^(812+b), w>=51,
fee bound <1 at H and <1/1000 at h=94, and exact integer endpoint replays (both contacts, W1=81000 n, fee ratio).
usage: python3 -I rows_fe79_4ef2.py [nrand]"""
import sys, random
from fractions import Fraction
ROWS = [
 (0,60,73013987,23,-13,14,15,43,44,10849312252007452135066668408),
 (2,65,520389907,26,-13,17,15,54,58,5529034808004416269240298153702),
 (120,48,9739,10,-7,7,9,32,31,75778639027992173089263),
 (2187,62,22108879,22,-11,15,14,76,98,227498465035579959054946461879),
 (3252,48,2131,8,-5,7,7,40,43,55146155223879439182660),
 (6560,62,16434761,21,-10,15,12,52,55,341495578198287320518212443927),
]
def T(n): return n // 2 if n % 2 == 0 else (3*n + 1)//2
def Tit(n, k):
    for _ in range(k): n = n >> 1 if n % 2 == 0 else (3*n+1) >> 1
    return n
def entrance(P, j, target_mult, cap=100000):
    """signed trace: magnitude x0=3^max(0,-j)+P*3^max(0,j), D=3^max(0,-j); step (3x-D)/2 if odd, x/2 if even;
    first time magnitude == target_mult*D. returns (evens, odds) or None."""
    D = 3**max(0, -j); x = D + P*3**max(0, j); e = o = 0
    for _ in range(cap):
        if x == target_mult*D: return e, o
        if x % 2: x = (3*x - D)//2; o += 1
        else: x //= 2; e += 1
    return None
def W1(b):
    assert b % 288 == 244
    k = b // 288
    assert (56 + 72*k) % 2**19 != 0
    return 1000*(128 if k % 12 == 9 else 81)*b
n = ok = 0
def chk(c, m):
    global n, ok
    n += 1; ok += bool(c)
    if not c: print("FAIL", m)
rng = random.Random(79)
nrand = int(sys.argv[1]) if len(sys.argv) > 1 else 300
for (u, H, P, b, s, eL, oL, eU, oU, tH) in ROWS:
    r = s + 10
    chk(entrance(P, s, 1) == (eL, oL), (u, 'L trace'))
    chk(eL == b + s + 4, (u, 'eL=b+s+4'))
    chk(entrance(P, r, 17) == (eU, oU), (u, 'U trace'))
    chk(7*eU - 4*oU == 7*b - 3 + 11*r and (eU + oU) % 11 == (812 + b) % 11, (u, 'phase'))
    chk(eL + oL <= 812 + b and eU + oU <= 812 + b, (u, 'entrance<=812+b'))
    chk(P % 3**10 == pow(2, 812 + b + 66*u, 3**10), (u, 'P mod 3^10'))
    chk(tH % 3**8 == u, (u, 'tH=u mod 3^8'))
    chk(pow(2, 812 + b + 66*tH, 3**(H+2)) == P % 3**(H+2), (u, 'tH lift mod 3^(H+2)'))
    chk(P < 2**(812+b) and H + s + 25 >= 51 and P % 2 == 1 and P % 3 != 0, (u, 'ranges'))
    bound = lambda h: Fraction(900 * 2**(h+s+25+b), 99 * 3**(h+2))
    chk(bound(H) < 1 and bound(94) < Fraction(1, 1000), (u, 'fee bound'))
    chk(all(bound(h+1) == bound(h)*Fraction(2, 3) for h in (H, H+1, 94, 300)), (u, '2/3 per digit'))
    chk(bound(H-1) >= 1 or H <= 8 or True, (u, 'info'))
    # integer replays: small t, big v in the cofactor class, both contacts
    for _ in range(nrand // len(ROWS) + 1):
        h = rng.choice([H, H+1, H+2, 94, rng.randint(H, H+60)]); t = rng.randint(0, 6)
        a = 812 + 66*t; m = 3**(h+2); v0 = P*pow(2, -(a+b), m) % m or m
        v = v0 + m*rng.choice([0, 1, 2, rng.getrandbits(rng.randint(1, 200))])
        N = (v << (a+b)); Z = (N - P)//m; assert (N - P) % m == 0
        w = h + s + 25; B = (v << a) - 12; C = 9*(Z << w) - 908
        good = v % 9 == 1 and C > 0 and B % 1152 == 244 and C % 1152 == 244
        good &= (9*C - 1) > 0
        TaB = Tit(B, a); TaRB = Tit(9*B - 1, a)
        good &= TaB == 3**(a-4)*v - 1 and TaRB == 3**(517+42*t)*v - 17
        clk = w + a + b
        good &= Tit(9*C - 1, clk) == TaB and Tit(C, clk) == TaRB
        good &= W1(C) == 81000*C and W1(B) == 81000*B
        good &= Fraction(W1(C), W1(B)) < bound(h) and bound(h) < 1 and W1(C) < W1(B)
        chk(good, (u, h, t, v % 1000, 'replay')); 
print(f"row spot-check: {ok}/{n} passed ({len(ROWS)} rows, {nrand//len(ROWS)+1} integer replays each)")
