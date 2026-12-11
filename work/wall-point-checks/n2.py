"""N2: Dunderpate's price enumeration (ptw2.enum_at, exact weights, U root) at the -1 points
n_m' = (Phi(-m') - 1)/2^(a+4), m' = m + 2^(a+5) j, m = the minimal m (nu = n_m).  Also the ladder test (n1.evaluate).
usage: n2.py a jLo jHi k [nochain]"""
import sys, os
here = os.path.dirname(os.path.abspath(__file__))
for d in ("../lit-deep-read", "../past-the-walls", "."): sys.path.insert(0, os.path.join(here, d))
from fractions import Fraction as F
from phiwalls import point
from ptw import r81_of, cyc
from ptw2 import enum_at, grade_at
from n1 import evaluate
a, jlo, jhi, k = map(int, sys.argv[1:5]); chain = len(sys.argv) < 6
G = (a+3)//2; mod = 2**(a+5); m0 = ((1 + 2**(a+4)) * pow(3, -1, mod)) % mod
npaid = 0; nwall = 0; nclosed = 0; tot = 0
for j in range(jlo, jhi+1):
    m = m0 + mod*j; K = m.bit_length() + 1
    bits = [((2**K - m) >> i) & 1 for i in range(K)]
    u = point(bits, [1]); p = (u - 1) / 2**(a+4)
    assert cyc(u) == -1 and p.denominator % 2 and p.numerator % 2
    if j == 0: assert p == F(-1, 3**G)
    fl = cyc(1 + 2**a*p)
    allr = []; t = 0
    for tt in range(3**k):
        gr, tested, res = enum_at(a, p, -2-k, r81_of(a) + 81*tt); t += tested; allr += res
    o = evaluate(a, 0, p, cap=300, verbose=False) if (chain and j) else {"V": None, "half": "", "closed": None}
    tot += 1; wall = str(fl) != "-1"; nwall += wall; npaid += bool(allr) and wall; nclosed += bool(o["closed"]) and wall
    extra = ""
    if o["closed"]: extra = f" class closed d={o['depth']} len={o['len']} nonpos={o['nonpos']} split={o['split']}"
    elif o["closed"] is False: extra = " class open (depth<=7, cap 300)"
    print(f"a={a} j={j} p={p} V={o['V']} {o['half']} L->{fl} grade={gr} tested={t} paid on U root={len(allr)} best={sorted(allr)[:1]}{extra}", flush=True)
print(f"SUMMARY a={a} k={k} j={jlo}..{jhi}: points {tot}, wall points (L fate != -1) {nwall}, of which with a paid helper on the U root {npaid}, with class closed by the ladder {nclosed}")
