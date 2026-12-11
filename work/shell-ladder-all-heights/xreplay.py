"""Exact-integer replay of the height-independent chains in xchains.json.
usage: xreplay.py AHI VSPAN PER.  For each chain (a0, V0, helpers x = 2^p (X-1)/3^j + c): every even a in a0..AHI,
every V in V0..V0+VSPAN, PER random odd w with 3^V w = 1 mod 4 and n = (2^V w - 1)/3^Gam odd, 2^a n = 46 mod 162.
Checks: B = 82+288k, U = 9B-1; T^(a+6) B = 1 + X/4; T^(a+5) U = 3X/2 - 1; each helper integer, in its Bottom row,
= 1 mod 9, 0 < x < B; each arm reaches its ladder point in the stated number of steps; consecutive ends coincide."""
import sys, json, random
from fractions import Fraction as F
def T(x): return (3*x+1)//2 if x & 1 else x//2
def Tn(x, k):
    for _ in range(k): x = T(x)
    return x
def rowof(x):
    return 224 if x % 288 == 244 else 314 if x % 288 == 82 else 303 if x % 144 == 91 else None
def canon(kind, i, s, V, w):
    if kind == 'P':
        j = (V-s)//2; y = Tn(1 + 3**i*(1 << (V-s))*w, 2*j); assert y == 1 + 3**(i+j)*(1 << (V-s-2*j))*w
        return ('P', y)
    y = Tn(3**i*(1 << (V-s))*w - 1, V-s); assert y == 3**(i+V-s)*w - 1
    if y % 4 == 0: return ('M', y//4)
    y2 = Tn(y, 2); assert 4*y2 == 3**(i+V-s+1)*w - 1
    return ('M', y2)
random.seed(11); AHI, VSPAN, PER = map(int, sys.argv[1:4])
for ch in json.load(open(sys.argv[4] if len(sys.argv) > 4 else "xchains.json")):
    tot = 0
    for a in range(ch['a0'], AHI+1, 2):
        Gam = a//2+1; r81 = 46*pow(pow(2, a, 81), -1, 81) % 81; M = 3**(Gam+4); cres = (1 + 3**Gam*r81) % M
        for V in range(ch['V0'], ch['V0']+VSPAN+1):
            wres = cres*pow(2**V, -1, M) % M; done = 0
            while done < PER:
                w = wres + M*random.randrange(0, 10**4)
                if w % 2 == 0 or (pow(3, V, 4)*w) % 4 != 1: continue
                done += 1; X = (1 << V)*w; n = (X-1)//3**Gam
                assert 3**Gam*n + 1 == X and n % 2 == 1 and (2**a*n - 46) % 162 == 0
                B = 82 + 288*((2**a*n - 46)//162); U = 9*B - 1
                assert Tn(B, a+6) == 1 + X//4 and Tn(U, a+5) == 3*X//2 - 1
                ends = [canon('P', 0, 2, V, w)]
                for h in ch['helpers']:
                    x = F(2**h['p']*(X-1), 3**h['j']) + h['c'] if h['j'] >= 0 else 2**h['p']*(X-1)*3**(-h['j']) + h['c']
                    x = F(x); assert x.denominator == 1; x = int(x)
                    assert rowof(x) == h['row'] and x % 9 == 1 and 0 < x < B, (a, V, h)
                    pair = []
                    for arm, (kind, i, s, st) in ((x, h['lo']), (9*x-1, h['up'])):
                        assert Tn(arm, st) == 3**i*(1 << (V-s))*w + (1 if kind == 'P' else -1)
                        pair.append(canon(kind, i, s, V, w))
                    assert ends[-1] in pair, (a, V, w)
                    ends.append(pair[1] if pair[0] == ends[-1] else pair[0])
                assert ends[-1] == canon('M', 1, 1, V, w)
                tot += 1
    print(f"chain a>={ch['a0']} V>={ch['V0']} ({len(ch['helpers'])} helpers): replay OK on {tot} parents, even a {ch['a0']}..{AHI}, V {ch['V0']}..{ch['V0']+VSPAN}")
