"""Independent replay of n-b46e6c4144 (second comparison after r+3 steps). Stdlib, exact integers.
Written from the note's prose; none of the author's code was run.  Usage: python3 second_comparison_check.py [part...]
parts: tab, ident, tails, fin, scan, poly, ctl"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from w1lib import T, tag, tag_naive, hit, v2

def first_one(x):
    h = o = 0
    while x != 1:
        if x & 1: x = (3*x+1)>>1; o += 1
        else: x >>= 1
        h += 1
    return h, o

def centre(c, j):
    N = 808+66*c-j
    h, p = first_one(3**N-1)
    return N, h, p

def Vmod(r, d):
    """V_r mod 2^d, V_r=(3^(66*2^r)-1)/2^(r+3)"""
    mask = (1 << (r+3+d)) - 1
    x = 3**66 & mask
    for _ in range(r): x = (x*x) & mask      # 3^(66*2^r) mod 2^(r+3+d) by r squarings
    return ((x-1) >> (r+3)) % (1 << d)

def arm_params(c, j, r):
    """y_j and l_j = m_j - floor(r/2) for H=r+3 >= h"""
    N, h, p = centre(c, j); H = r+3
    assert H >= h
    y = 1+((H-h) % 2); m = N+p+(H-h+1)//2
    return y, m-r//2, h

class Meet:
    """affine arms alpha_i + 3^e_i * w, w=z>>s ; step with bits of z (powers of 3 cached)."""
    def __init__(s, arms, z):
        s.a = [a for a, e in arms]; s.e = [e for a, e in arms]; s.P = [3**e for a, e in arms]; s.z = z; s.s = 0
    def step(s):
        w0 = (s.z >> s.s) & 1
        for i in (0, 1):
            a = s.a[i]
            if (a + w0) & 1:
                s.P[i] *= 3; s.a[i] = (3*a+1+(s.P[i] if w0 else 0))//2; s.e[i] += 1
            else:
                s.a[i] = (a+(s.P[i] if w0 else 0))//2
        s.s += 1
    def met(s): return s.e[0] == s.e[1] and s.a[0] == s.a[1]

def meet_time(c, j, r, maxd=None):
    y0, l0, _ = arm_params(c, 0, r); yj, lj, _ = arm_params(c, j, r)
    d = maxd or r+2
    z = pow(3, r//2, 1 << d) * Vmod(r, d) % (1 << d)
    m = Meet([(y0, l0), (yj, lj)], z)
    for s in range(d):
        m.step()
        if m.met(): return m.s
    return None

def part_tab():
    print("== centre table (c,j,h,p,y_j,m_j-r/2 for even r)")
    exp = {(5,0):(8941,4503,1,1172),(5,4):(8754,4389,2,1148),(5,26):(8096,3996,2,1062),
           (8,0):(11095,5664,1,1454),(8,4):(10713,5427,1,1404)}
    for (c,j),(h0,p0,y0,l0) in exp.items():
        N,h,p = centre(c,j)
        # even r with H>=h: y,l formula; check y/l independent of r among even r
        ys = set(); ls = set()
        for r in range(max(h,0)+(h%2), max(h,0)+40, 2):
            y,l,_ = arm_params(c,j,r); ys.add(y); ls.add(l)
        print(c,j,(h,p),'note',(h0,p0),'y,l',sorted(ys),sorted(ls),'note',(y0,l0),
              'OK' if (h,p)==(h0,p0) and ys=={y0} and ls=={l0} else 'MISMATCH')

def part_ident():
    print("== identity T^H L = y + 3^m V_r on exact integers (small N' analogue; real N' needs H>=8754 so 3^(66*2^r) is not materialisable)")
    bad = 0; cnt = 0
    for Np in list(range(1, 60)) + [123, 400]:
        h, p = first_one(3**Np-1) if Np > 1 else (None, None)
        if Np == 1: continue
        for r in range(0, 15):
            H = r+3
            if H < h: continue
            M = 66*2**r
            L = 3**(Np+M)-1
            V = (3**M-1)//2**H; assert (3**M-1) % 2**H == 0 and V & 1
            x, o = tag(L, H)
            y = 1+((H-h) % 2); m = Np+p+(H-h+1)//2
            cnt += 1
            if x != y+3**m*V: bad += 1; print("BAD", Np, r)
    print("tested", cnt, "cases, failures", bad)
    # V recursion and stabilisation
    for r in range(1, 8):
        Vr = (3**(66*2**r)-1)//2**(r+3); Vn = (3**(66*2**(r+1))-1)//2**(r+4)
        assert Vn == Vr+2**(r+2)*Vr*Vr
    print("V_{r+1}=V_r+2^(r+2)V_r^2 verified r=1..7")
    for d in (20, 50, 200):
        assert all(Vmod(r, d) == Vmod(d, d) for r in (d-2, d-1, d, d+5)), d
    print("V_r mod 2^d stable for r>=d-2 (d=20,50,200)")
    # v2(3^(66*2^r)-1)=r+3
    assert all(v2(3**(66*2**r)-1) == r+3 for r in range(0, 12)); print("v2 = r+3 ok")

def tail(c, d, j=4):
    r_div = 1  # z = V_d mod 2^d works when 2^(d-1) | r (3^(r/2)=1 mod 2^d)
    assert v2(3**(2**(d-2)) - 1) if d < 40 else True
    y0, l0, _ = arm_params(c, 0, 10**9) if False else (None, None, None)
    # tables for even r (large): independent of r
    N0, h0, p0 = centre(c, 0); Nj, hj, pj = centre(c, j)
    H = 0  # parity: r divisible by 2^(d-1) so r even; H=r+3 odd
    y0 = 1+((1-h0) % 2) if True else 0  # (H-h) mod 2 with H odd => (1-h) mod 2
    yj = 1+((1-hj) % 2)
    l0 = N0+p0+(4-h0)//2; lj = Nj+pj+(4-hj)//2
    z = Vmod(d, d)                       # note: 3^(r/2) = 1 mod 2^d
    arms = [(y0, l0), (yj, lj)]
    # direct tag-based test as in the note
    xs = []
    for (y, l) in arms:
        x, o = tag(y+3**l*z, d)
        xs.append((x, o))
    ok = xs[0][0] == xs[1][0] and l0+xs[0][1] == lj+xs[1][1]
    return ok, xs[0][1], xs[1][1], (y0, l0, yj, lj)

def part_tails():
    print("== infinite-tail check items (r divisible by 2^(d-1))")
    for c, d, eo in ((5, 18354, (9108, 9132)), (8, 2140, (1052, 1102))):
        ok, o0, oj, par = tail(c, d)
        print("c", c, "d", d, "meet", ok, "odd counts", (o0, oj), "note", eo, "OK" if ok and (o0, oj) == eo else "MISMATCH", par)
        # is d minimal?  scan smaller d with the same recipe (z=V_d mod 2^d is d-dependent; use incremental Meet instead)
        y0, l0 = par[0], par[1]; yj, lj = par[2], par[3]
        zfull = Vmod(d, d+200) ; m = Meet([(y0, l0), (yj, lj)], zfull)
        first = None
        for s in range(d+200):
            m.step()
            if m.met(): first = m.s; break
        print("   first meeting step along true z (z=V mod 2^(d+200)):", first)

def part_fin():
    print("== finite replay r=2,4,16,256 : hit(n,1,j,1,1024)")
    for c, js in ((5, (20, 4, 6, 20)), (8, (4, 22, 18, 22))):
        for k, j in enumerate(js):
            r = 2**(2**k); t = 2**r+c; a = 812+66*t; n = a-4
            res = hit(n, 1, j, 1, 1024)
            print("c", c, "k", k, "r", r, "j", j, "hit", res)
    print("== upper tests: c=5 hit(u,17,1,7,4); c=8 hit(u,17,0,10,16) for r>=13; r=2,4 for 8: (0,10,11),(-3,5,13)")
    for k in range(0, 4):
        r = 2**(2**k)
        for c in (5, 8):
            t = 2**r+c; u = 517+42*t
            if c == 5: res = hit(u, 17, 1, 7, 4)
            elif r >= 13: res = hit(u, 17, 0, 10, 16)
            else: res = hit(u, 17, *((0, 10, 11) if r == 2 else (-3, 5, 13)))
            print("upper c", c, "r", r, res)
    # also all r (non-power-of-two form) for the upper tests, and the lower hit at j list, to see form dependence
    import itertools
    print("-- upper tests over all r in 2..300 (period check): fail list")
    for c in (5, 8):
        f = []
        for r in range(2, 301):
            t = 2**r+c; u = 517+42*t
            res = hit(u, 17, 1, 7, 4) if c == 5 else (hit(u, 17, 0, 10, 16) if r >= 13 else None)
            if res is False: f.append(r)
        print(" c", c, "fails of the stated upper test:", f[:20], len(f))
    print("== residue claims k=5,11 (c=5), k=4 (c=8)")
    for c, r, want in ((5, 2**32, (1108, 278320)), (5, 2**2048, (532, 51776)), (8, 2**16, None)):
        sh, cst = (5, 236) if c == 5 else (4, 172)
        t1458 = (pow(2, r, 1458)+c) % 1458          # 2^r mod 1458 (exponent r huge: python pow fine)
        e = (812+66*t1458+sh) % 1458                # ord of 2 mod 3^7 is 1458
        K3 = 3**7; M2 = 2**28
        n3 = (pow(2, e, K3)-cst) % K3; n2 = (-cst) % M2   # e >= 28
        # CRT to num mod K3*M2
        inv = pow(K3, -1, M2); x = n3 + K3*(((n2-n3)*inv) % M2)
        ok = x % 81 == 0
        Y = (x//81)                                 # Y mod 27*2^28
        Ym = Y % (3456*2**21)
        print("c", c, "r=2^%d" % (r.bit_length()-1), "t%81", (t1458 % 81), "81|num", ok, "Y%1152", Ym % 1152, "(Y-20)/4 mod 2^19", ((Ym-20)//4) % 2**19, "note", want)

def part_scan(R0=None, R1=None):
    print("== does meeting by d<=r+2 depend on form of r?  first meeting step along true z, pair (0,j)")
    for c, j, lo in ((5, 4, 8940), (8, 4, 11100)):
        row = []
        for r in range(lo, lo+24, 2):
            try: t = meet_time(c, j, r)
            except AssertionError: continue
            row.append((r, t))
        miss = [r for r, t in row if t is None]
        print("c", c, "j", j, "r", lo, "..", lo+23, "meet times (r:step) first 12", row[:12], "no meeting by r+2:", miss)
    for c, j, rs in ((5, 4, (12288, 16384, 20000, 20001)), (8, 4, (12288, 16384)), (5, 26, (12288, 16384))):
        for r in rs:
            try: print("c", c, "j", j, "r", r, "meet", meet_time(c, j, r))
            except AssertionError: print("c", c, "j", j, "r", r, "H<h")

def part_poly():
    print("== local bit calculation checks")
    # L = lim (9^(2^s)-1)/2^s ; v2=3
    for s in (3, 6, 10, 20):
        Ls = (9**(2**s)-1)//2**s
        assert v2(Ls) == 3
    print("v2(L_s)=3 ok; L_s mod 2^(s+5) stable:", all(((9**(2**s)-1)//2**s - (9**(2**(s+3))-1)//2**(s+3)) % 2**(s+5) == 0 for s in range(3, 14)))
    rnd = random.Random(1); bad = 0
    for trial in range(300):
        A = [rnd.randint(-9, 9) for _ in range(rnd.randint(1, 4))]
        if A[-1] == 0: A[-1] = 1
        Af = lambda w: sum(a*w**i for i, a in enumerate(A))
        dA = [i*a for i, a in enumerate(A)][1:] or [0]
        Ad = lambda w: sum(a*w**i for i, a in enumerate(dA))
        s = rnd.randint(3, 10); S = 2**(2*s+8)
        Ls = (pow(9, 2**(s+4), 2**(3*s+40))-1)//2**(s+4) % S  # L mod 2^(s+5+..)
        Ls = ((9**(2**(s+4))-1)//2**(s+4))
        F = lambda w: 9**w*Af(w)
        for _ in range(5):
            w = rnd.randint(0, 200); u = rnd.randrange(1, 40, 2); v = w+2**s*u
            lhs = F(v)-F(w); G = Ad(w)+Ls*Af(w)
            rhs = 9**w*2**s*u*G
            if (lhs-rhs) % 2**(2*s) != 0: bad += 1
    print("F(v)-F(w) = 9^w 2^s u G(w) mod 2^(2s): failures", bad, "of 1500")
    # centre h,p values for the 8192 side: spot check a few c exactly (full list needs ~minutes; do c=0..3)
    print("== centre reach-1 spot check, c=0..2 (note claims all 8192 reach 1; max h 2073036 / 1316841)")
    for c in range(0, 3):
        for f, x in ((0, 3**(808+66*c)-1), (1, 3**(517+42*c)-17)):
            h, p = first_one(x); print(" c", c, "f", f, "h", h, "p", p)
    # H>=h threshold: r must exceed
    print("   => the density claim needs r+3 >= h(c), up to 2.07e6 for c<=4095 (an O_c,Q(1) loss; fine for X->inf)")

def part_ctl():
    print("== controls")
    def Td(x, d): return (3*x+d)//2 if x & 1 else x//2
    def cyc_of(x, d, cap=400000):
        seen = {}; i = 0
        while x not in seen and i < cap:
            seen[x] = i; x = Td(x, d); i += 1
        if i >= cap: return None
        m = x; y = Td(x, d)
        while y != x: m = min(m, y); y = Td(y, d)
        return m, seen[x]
    print("-- (a) premise 'the centre reaches the 1,2 cycle' in worlds 3x+d: cycle (min element, tail length) of 3^N-1, N=2..80")
    for d in (1, -1, 5):
        from collections import Counter
        C = Counter(); tails = []
        for N in range(2, 81):
            r = cyc_of(3**N-1, d)
            C[r[0] if r else None] += 1
        print(" d=%+d" % d, dict(C))
    def meet_world(a0, e0, a1, e1, z, d, maxs=3000):
        a = [a0, a1]; e = [e0, e1]
        for s in range(maxs):
            w0 = (z >> s) & 1
            for i in range(2):
                if (a[i]+w0) & 1: a[i] = (3*a[i]+d+3**(e[i]+1)*w0)//2; e[i] += 1
                else: a[i] = (a[i]+3**e[i]*w0)//2
            if a[0] == a[1] and e[0] == e[1]: return s+1
        return None
    rnd = random.Random(7)
    print("-- (b) merger rate of a power-of-3 pair (1+3^24 z vs 2+z) in worlds (algebra identical; 3000 bits, 20 trials)")
    for d in (1, -1, 5):
        ts = [meet_world(1, 24, 2, 0, rnd.getrandbits(3000), d) for _ in range(20)]
        got = sorted(t for t in ts if t)
        print(" d=%+d met %d/20 median %s" % (d, len(got), got[len(got)//2] if got else None))
    def meet_nonpow(z, maxs=2000):
        A = [[1, 3], [2, 5]]
        for s in range(maxs):
            w0 = (z >> s) & 1
            for st in A:
                a, m = st
                v = a+m*w0
                if v & 1: st[0], st[1] = (3*v+1)//2 - 3*m*w0, 3*m   # bookkeeping: value=a'+m' w'
                else: st[0], st[1] = v//2 - m*w0, m
                # recompute properly below
            pass
        return None
    # straightforward non-power control: slopes 3 and 5 with exact affine bookkeeping
    def nonpow(z, maxs=2000):
        arms = [(1, 3), (2, 5)]   # alpha + m*w, w=z>>s ; normalise by bits
        for s in range(maxs):
            w0 = (z >> s) & 1
            new = []
            for a, m in arms:
                v = a+m*w0                  # value with w = w0 + 2 w'  ->  v + 2 m w'
                if v & 1: new.append(((3*v+1)//2, 3*m))
                else: new.append((v//2, m))
            arms = new
            if arms[0] == arms[1]: return s+1
        return None
    miss = sum(1 for _ in range(20) if nonpow(rnd.getrandbits(2000)) is None)
    print("-- (c) non-power slope ratio (3 vs 5): no meeting in %d/20 trials (expected 20/20)" % miss)
    print("-- (d) planted-341 (row 23): premise = centre trajectory avoids the planted tree")
    inv = {341}; frontier = {341}
    for _ in range(40):
        nxt = set()
        for y in frontier:
            nxt.add(2*y)
            q = 2*y-1
            if q % 3 == 0 and (q//3) % 2 == 1 and q//3 > 0: nxt.add(q//3)
        frontier = nxt-inv; inv |= nxt
    hits = []
    for N in range(2, 120):
        x = 3**N-1
        while x != 1:
            if x in inv: hits.append(N); break
            x = T(x)
    print("   3^N-1 (N<120) entering the depth-40 inverse tree of 341 before 1:", hits, "-> the planting would kill the premise exactly for these centres")

if __name__ == '__main__':
    parts = sys.argv[1:] or ['tab', 'ident', 'tails', 'fin', 'scan', 'poly', 'ctl']
    for p in parts: globals()['part_'+p]()
