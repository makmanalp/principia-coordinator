#!/usr/bin/env python3
"""Wall-jump families transported to 3x+d (x = n/d).  Exact integers.
Link in model d: n ~ 2n+d  (b ~ 2b+1 with b = n/d), n in the transported class.
Families (Lean-backed under Below at d=1):
 F1  224 j=6 z=1 (wthin n-d746192f53 s3): b = 897 mod 1458
 F2  303 odd a=2e+1, e>=8, V>=11 (q303_odd_shell_iff): N=2b+1=3^e m, m*2^(2e+1)=272 mod 432 (i.e. mod 27),
     v2(N+1)=V>=11 ; hard half 3^(V-1) w = 1 mod 4 (other half is free)
 F3  314 even a=2t, t>=8, V>=24 near half (q314_even_near_shell_jump): N=3^(t+1) m, m*4^t = 46 mod 81,
     v2(N+1)=V>=24, 3^(V-1) w = 1 mod 4
"""
import sys, random
from math import gcd

def make(d):
    cyc = {}      # element -> cycle id (min)
    def comp(n):
        path = []
        seen = set()
        while True:
            if n in cyc: return cyc[n]
            if len(path) > 3000 and n in seen:
                # new cycle
                c = [n]; x = (n//2) if n % 2 == 0 else (3*n+d)//2
                while x != n:
                    c.append(x); x = (x//2) if x % 2 == 0 else (3*x+d)//2
                m = min(c, key=abs)
                for x in c: cyc[x] = m
                return m
            if len(path) > 3000: seen.add(n)
            path.append(n)
            n = (n//2) if n % 2 == 0 else (3*n+d)//2
            if len(path) > 200000: raise RuntimeError("long orbit %d" % d)
    return comp, cyc

def crt(r1, m1, r2, m2):
    # m1, m2 coprime
    return (r1 + m1 * (((r2 - r1) * pow(m1, -1, m2)) % m2)) % (m1*m2)

def fam1(d, K):
    # b-numerator nb = 897 d mod 1458, link nb ~ 2nb+d
    r = (897 * d) % 1458
    out = []; n = r if r > 0 else 1458
    while len(out) < K:
        if gcd(n, abs(d)) == 1: out.append(n)
        n += 1458
    return out

def famN(d, K, which, rng):
    out = []
    while len(out) < K:
        if which == 2:
            e = rng.randint(8, 12); V = rng.randint(11, 16)
            # m = 272 * 2^-(2e+1) mod 27 ; numerator: nN = 3^e * u, u = m*d mod 27
            u = (272 * pow(2, -(2*e+1), 27) * d) % 27
            m3 = 3**(e+3); r3 = (3**e * u) % m3
        else:
            t = rng.randint(8, 12); V = rng.randint(24, 28)
            u = (46 * pow(4, -t, 81) * d) % 81
            m3 = 3**(t+5); r3 = (3**(t+1) * u) % m3
        # nN = -d + 2^V w0 mod 2^(V+2), 3^(V-1) w0 = d mod 4  (w = w0/d as 2-adic: 3^(V-1) w = 1 mod 4)
        w0 = (d * pow(3, -(V-1), 4)) % 4
        m2 = 2**(V+2); r2 = (-d + 2**V * w0) % m2
        base = crt(r3, m3, r2, m2)
        nN = base + m2*m3*rng.randint(0, 2**20)
        nb = (nN - d)//2
        assert (nN - d) % 2 == 0
        if nb > 0 and gcd(nb, abs(d)) == 1: out.append(nb)
    return out

def cosets(d):
    D = abs(d)
    if D == 1: return 1, lambda n: 0
    H = {1}; fr = [1]
    while fr:
        x = fr.pop()
        for g in (2, 3):
            y = x*g % D
            if y not in H: H.add(y); fr.append(y)
    rep = {}
    for a in range(1, D):
        if gcd(a, D) == 1 and a not in rep:
            for h in H: rep[a*h % D] = a
    return len(set(rep.values())), lambda n: rep[n % D]

def run(d, K1, K2, seed=1):
    rng = random.Random(seed*1000003 + d)
    comp, cyc = make(d)
    # census of cycles on coprime starts
    for n in range(1, 30000):
        if gcd(n, abs(d)) == 1: comp(n)
    res = []
    gen = []
    while len(gen) < K1:
        n = 2*rng.randint(1, 1458*K1//2) + 1
        if gcd(n, abs(d)) == 1: gen.append(n)
    for name, inst in (("F1", fam1(d, K1)), ("F2", famN(d, K2, 2, rng)), ("F3", famN(d, K2, 3, rng)), ("GEN", gen)):
        bad = 0; first = None
        for nb in inst:
            a, b = comp(nb), comp(2*nb + d)
            if a != b:
                bad += 1
                if first is None: first = (nb, a, b)
        res.append((name, len(inst), bad, first))
    ncos, cos = cosets(d)
    cid = sorted(set(cyc.values()), key=abs)
    cid = [c for c in cid if gcd(c, abs(d)) == 1]
    per = {}
    for c in cid: per.setdefault(cos(c), []).append(c)
    multi = {k: v for k, v in per.items() if len(v) > 1}
    return ncos, cid, multi, res

if __name__ == "__main__":
    ds = [int(x) for x in sys.argv[3:]]
    K1, K2 = int(sys.argv[1]), int(sys.argv[2])
    for d in ds:
        ncos, cid, multi, res = run(d, K1, K2)
        Tfail = bool(multi)
        s = " ".join("%s %d/%d%s" % (nm, bad, tot, (" first nb=%d (%d|%d)" % fst) if fst and nm == "F1" else "") for nm, tot, bad, fst in res)
        print("d=%d cosets=%d cycles=%d T_d_fails=%s | %s" % (d, ncos, len(cid), Tfail, s), flush=True)
