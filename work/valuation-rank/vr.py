#!/usr/bin/env python3
"""Valuation rule for Link 3 (part m-7ba2934b8753). stdlib, exact integers/rationals. Dingus108.
T1 valuation moves w_N; T2 identity-move price at U_R, U'_R vs the audit's b_min; T3 the test arm at the
witnesses; T4 the integer family u_s=(4^s-1)/3; T5 worlds 3x+5, 3x-1; T6 a 3v~v coincidence."""
from fractions import Fraction as F
import sys, random
random.seed(108)
def T(n, d=1): return n//2 if n % 2 == 0 else (3*n+d)//2
def v2(n):
    assert n != 0
    k = 0
    while n % 2 == 0: n //= 2; k += 1
    return k
def v2q(x):  # 2-adic valuation of a rational with odd denominator
    return v2(F(x).numerator)
def parity(x):  # x: Fraction with odd denominator
    return x.numerator % 2
def Tp(W):  # mixed pair step, branch by parity of W[0]
    if parity(W[0]) == 0: return (W[0]/2, W[1]/2)
    return ((3*W[0]+1)/2, (3*W[1]+1)/2)

# ---------- T1
def t1():
    n = 0
    for d in (1, 5, -1):
        for N in range(1, 61):
            b = 3**N - 2**N
            assert b % 2 == 1 and b % 3 != 0
            for _ in range(20):
                m = random.randrange(1, 10**9)
                u = (2**N)*m - d            # u = -d mod 2^N
                if u <= 0: continue
                x = u
                for _ in range(N):
                    assert x % 2 == 1; x = T(x, d)
                assert 3**N*u + d*b == 2**N * x; n += 1
    # Legal Q m w_N  <=>  Q-m+1 <= N <= Q   (Legal: Q<=q+m, q<=Q+m, b<=3^Q ; q=N-1)
    for Q in range(3, 40):
        for m in range(1, Q):
            for N in range(1, 2*Q+3):
                q, b = N-1, 3**N-2**N
                legal = (Q <= q+m) and (q <= Q+m) and (b <= 3**Q)
                assert legal == (Q-m+1 <= N <= Q), (Q, m, N)
    print("T1 valuation moves: identity 3^N u + d(3^N-2^N) = 2^N T_d^N(u) on u=-d mod 2^N: %d checks ok (d=1,5,-1, N<=60); Legal window Q-m+1<=N<=Q ok" % n)

# ---------- witnesses
def admU(Rmax=400): return [R for R in range(2, Rmax+1, 2) if R % 3 != 0]
def admUp(Rmax=400): return [R for R in range(2, Rmax+1, 2) if R % 6 != 4]
def U(R): return (F(-(2**R+1), 3), F(2**R-1, 3))
def Up(R): return (F(2**R-1, 3), F(2**(R+2)-1, 3))

def ident_move(W, K):
    """follow W's own mixed orbit to just after its K-th odd step; return (p, c, blocks) with 2^p T^p W = 3^K W + c."""
    c, p, k = 0, 0, 0
    X = W
    while k < K:
        if parity(X[0]) == 1: c = 3*c + 2**p; k += 1
        X = Tp(X); p += 1
    return p, c, X

def t2():
    tot = 0; worst = None
    for name, fam, adm, bmin in (
        ("U_R", U, admU(), lambda a, R: (3**(a-1)-2**(a-1))*2**R + 3**(a-1)),
        ("U'_R", Up, admUp(), lambda a, R: (4**(a-1)-3**(a-1))*2**R + 3**(a-1))):
        n = 0
        for R in adm:
            W = fam(R)
            assert parity(W[0]) == 1 and v2q(W[0]+1) == 1 and v2q(3*W[0]+1) == R
            for K in (2, 3, 5, 8, 13, 21):
                p, c, X = ident_move(W, K)
                V = (3**K*W[0] + c, 3**K*W[1] + c)
                assert V == (2**p*X[0], 2**p*X[1])          # exact agreement: V = 2^p T^p W
                assert c == bmin(K, R), (name, R, K)       # equals the audit's minimal agreeing intercept
                n += 1
            # block structure of the binary coordinate
            X = W; mx = 0
            for j in range(R+60):
                if X[0] != -1 and parity(X[0]) == 1: mx = max(mx, v2q(X[0]+1))
                X = Tp(X)
            if name == "U_R": assert X[0] == -1 and mx == 1
            else: assert X[0] in (1, 2) and mx == 1
        tot += n
        print("T2 %s: %d admissible R<=400; identity move at the K-th odd step (K=2,3,5,8,13,21) agrees exactly and its intercept equals b_min(p=0,a=K): %d of %d; v_2(x_2+1)=1 at every odd point off the centre, v_2(3x_2+1)=R at the start" % (name, len(adm), n, n))
    # price: c / 3^K  ~ 2^R * const
    R = 400; print("   price at U_400, K=13: c/3^K = 2^R * %.4f ; at U'_400: 2^R * %.4f" % (
        float(F(ident_move(U(R), 13)[1], 3**13 * 2**R)), float(F(ident_move(Up(R), 13)[1], 3**13 * 2**R))))

# ---------- T3 test arm at the witnesses
NEG = {-1: "-1", -5: "-5", -7: "-5", -10: "-5"}
c17 = [-17]; x = T(-17)
while x != -17: c17.append(x); x = T(x)
for y in c17: NEG[y] = "-17"
def t3(qs=(1, 2, 3, 5, 10, 40, 200)):
    print("T3 test arm V = 3^(q+1) u + 1 at the witnesses (2-adic coordinate):")
    for q in qs:
        nu = 3**q - 1
        # U_R
        cnt = {"-1": 0, "-5": 0, "-17": 0}; opp = 0; nmaxs = []; cong = 0
        for R in admU():
            V = -3**q*(2**R+1) + 1
            assert V == 3**(q+1)*U(R)[0] + 1
            if (V + nu) % 2**R == 0: cong += 1
            x = V; e = 0; nmax = 0; steps = 0
            while x not in NEG:
                if x % 2 == 0: e += 1
                else:
                    if x != -1: nmax = max(nmax, v2(x+1))
                x = T(x); steps += 1
                assert steps < 10**6
            cyc = NEG[x]; cnt[cyc] += 1; nmaxs.append((nmax, R))
            agree = (cyc == "-1" and e == R + q)       # audit criterion: exactly R-p+a-1 even steps, p=0, a=q+1
            if not agree: opp += 1
        nm = max(nmaxs); frac = sum(1 for (n_, R_) in nmaxs if n_ >= R_ - 4*q - 8)
        print("   q=%3d U_R : V_2 = -(3^q-1) mod 2^R in %d/%d; absorbed at -1:%d -5:%d -17:%d; opposite %d/%d; N_max on the test arm >= R-4q-8 in %d cases (largest N=%d at R=%d)" % (
            q, cong, len(nmaxs), cnt["-1"], cnt["-5"], cnt["-17"], opp, len(nmaxs), frac, nm[0], nm[1]))
        # U'_R
        opp = 0; n = 0; nmaxs = []; reach = 0
        for R in admUp():
            V = 3**q*(2**R-1) + 1
            assert V == 3**(q+1)*Up(R)[0] + 1 and (V + nu) % 2**R == 0
            x = V; e = k = 0; nmax = 0
            while x != 1:
                if x % 2 == 0: e += 1
                else: k += 1; nmax = max(nmax, v2(x+1))
                x = T(x)
                assert e + k < 10**6
            reach += 1; n += 1; nmaxs.append((nmax, R))
            if e - k != R + 2*q: opp += 1               # audit criterion e-k = R-p+2a-2
        nm = max(nmaxs); frac = sum(1 for (n_, R_) in nmaxs if n_ >= R_ - 4*q - 8)
        print("   q=%3d U'_R: V_2 reaches 1 in %d/%d; opposite %d/%d; N_max on the test arm >= R-4q-8 in %d cases (largest N=%d at R=%d)" % (
            q, reach, n, opp, n, frac, nm[0], nm[1]))

# ---------- T4 the integer family u_s
def t4():
    ok = 0; tot = 0
    for q in (1, 2, 3, 5, 10, 40, 200):
        for s in range(1, 201):
            u = (4**s-1)//3
            if u % 3 == 0: continue
            V = 3**(q+1)*u + 1
            x = V; st = 0
            while x != 1: x = T(x); st += 1
            ok += 1; tot += 1
    print("T4 integers u_s=(4^s-1)/3 (units, s<=200), q in {1,2,3,5,10,40,200}: V=3^(q+1)u_s+1 reaches 1 in %d of %d (so the bracket holds there, Computed)" % (ok, tot))
    # exact reduction for q=1,2: P(V(u_s)) <-> P(3^A - 1)
    for q, A_of_s in ((1, lambda s: 2*s), (2, lambda s: 2*s)):
        good = 0
        for s in range(3, 201):
            u = (4**s-1)//3
            V = 3**(q+1)*u + 1
            x = V; hit = False
            for _ in range(2*s+10):
                if x == 3**A_of_s(s) - 1: hit = True; break
                x = T(x)
            good += hit
        print("   q=%d: the orbit of V(u_s) passes through 3^(2s)-1 for %d of 198 s in 3..200 (run of N=2s-%d odd steps on the test arm)" % (q, good, 1 if q == 1 else 2))

# ---------- T5 worlds
def cyc_label(n, d, cache, cycles):
    path = []
    x = n
    while x not in cache:
        path.append(x); cache[x] = None; x = T(x, d)
        if cache.get(x, 0) is None and x in path:
            # new cycle
            i = path.index(x); cyc = path[i:]; lab = min(cyc); cycles.add(lab)
            for y in cyc: cache[y] = lab
            break
    lab = cache[x]
    for y in path: cache[y] = lab
    return lab
def t5(X=30000):
    print("T5 worlds (odd u<%d, 3 does not divide u; move 3^(q+1)u+d; label = minimum of the cycle reached):" % X)
    for d in (1, 5, -1):
        cache = {}; cycles = set()
        us = [u for u in range(1, X, 2) if u % 3 != 0]
        for band in ((1, 2, 3, 4), (10, 11, 12, 13)):
            first = None; bad = 0
            for u in us:
                lu = cyc_label(u, d, cache, cycles)
                if all(cyc_label(3**(q+1)*u + d, d, cache, cycles) != lu for q in band):
                    bad += 1
                    if first is None: first = (u, lu, [cyc_label(3**(q+1)*u + d, d, cache, cycles) for q in band])
            print("   d=%2d band q=%s: opposite to the whole band at %d of %d inputs (share %.4f); first such u: %s" % (
                d, band, bad, len(us), bad/len(us), first))
        print("   d=%2d cycles met (minima): %s" % (d, sorted(cycles)[:12]))
        # valuation move in world d is exact wherever it applies
        chk = 0
        for u in us[:3000]:
            N = v2(u + d) if u + d != 0 else 0
            if N >= 1:
                lu = cyc_label(u, d, cache, cycles)
                assert cyc_label(3**N*u + d*(3**N-2**N), d, cache, cycles) == lu; chk += 1
        print("   d=%2d valuation move w_N at N=v_2(u+d): same label in %d of %d" % (d, chk, chk))

def t6():
    n = 0
    for j in range(2000):
        v = 23 + 32*j
        a, b = v, 3*v
        for _ in range(5): a, b = T(a), T(b)
        assert a == b; n += 1
    print("T6 coincidence: T^5(3v)=T^5(v) for every v=23 mod 32 (%d checked): words 11100 and 10001, c=19 both" % n)

if __name__ == "__main__":
    t1(); t2(); t3(); t4(); t5(); t6()
