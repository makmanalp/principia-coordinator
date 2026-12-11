#!/usr/bin/env python3
"""Controls: wall families F2, F3 vs links with the same 2-adic shape (same g = v2(b+1), hard half, same size)
but a random 3-adic residue; F1 hard half vs generic hard half."""
import sys, random
from math import gcd
sys.path.insert(0, __file__.rsplit('/',1)[0])
from wallmodels import make, crt, famN, fam1

def ctrlN(d, K, which, rng):
    out = []
    while len(out) < K:
        if which == 2:
            e = rng.randint(8, 12); V = rng.randint(11, 16); m3 = 3**(e+3)
        else:
            t = rng.randint(8, 12); V = rng.randint(24, 28); m3 = 3**(t+5)
        r3 = rng.randrange(m3)
        w0 = (d * pow(3, -(V-1), 4)) % 4
        m2 = 2**(V+2); r2 = (-d + 2**V * w0) % m2
        nN = crt(r3, m3, r2, m2) + m2*m3*rng.randint(0, 2**20)
        nb = (nN - d)//2
        if nb > 0 and gcd(nb, abs(d)) == 1: out.append(nb)
    return out

def hard(nb, d):
    x = nb + d; g = (x & -x).bit_length() - 1; w0 = x >> g
    return (pow(3, g, 4) * w0 - d) % 4 == 0

def rate(comp, d, inst):
    return sum(1 for nb in inst if comp(nb) != comp(2*nb + d)), len(inst)

if __name__ == "__main__":
    K = int(sys.argv[1]); tot = {}
    for d in [int(x) for x in sys.argv[2:]]:
        rng = random.Random(77 + d); comp, cyc = make(d)
        f1 = [nb for nb in fam1(d, 6*K) if hard(nb, d)][:K]
        g1 = []
        while len(g1) < len(f1):
            n = 2*rng.randint(1, 1458*3*K) + 1
            if gcd(n, abs(d)) == 1 and hard(n, d): g1.append(n)
        sets = {"F1h": f1, "C1h": g1, "F2": famN(d, K, 2, rng), "C2": ctrlN(d, K, 2, rng), "F3": famN(d, K, 3, rng), "C3": ctrlN(d, K, 3, rng)}
        line = []
        for k, inst in sets.items():
            b, t = rate(comp, d, inst); line.append("%s %d/%d" % (k, b, t))
            a = tot.setdefault(k, [0, 0]); a[0] += b; a[1] += t
        print("d=%d | %s" % (d, " ".join(line)), flush=True)
    print("TOTAL " + " ".join("%s %d/%d=%.4f" % (k, a, b, a/b) for k, (a, b) in tot.items()))
