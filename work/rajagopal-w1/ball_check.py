"""Check (a): finite quotient argument of rajagopalnagarajan's 04:11 reply, with exact integers. Stdlib."""
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from w1lib import tag, v2
PREC = 400
L = (pow(9, 2**30, 1 << (PREC+30)) - 1) >> 30          # (9^(2^30)-1)/2^30 : agrees with L mod 2^35
L = ((pow(9, 2**(PREC), 1 << (2*PREC+8)) - 1) >> PREC) % (1 << PREC)   # L mod 2^PREC (quotient stable)
assert v2(L) == 3
rnd = random.Random(5)
def F(w, A, M): return pow(9, w, M) * sum(a*w**i for i, a in enumerate(A)) % M
def G(w, A):
    dA = [i*a for i, a in enumerate(A)][1:] or [0]
    return (sum(a*w**i for i, a in enumerate(dA)) + L*sum(a*w**i for i, a in enumerate(A))) % (1 << PREC)
arms = [(1, 1172), (2, 1148)]         # c=5, j=4 arms (y,l)
tot = {'balls': 0, 'inj': 0, 'form': 0, 'odd': 0, 'gap': 0, 'bad': 0}
M = 1 << 120
for trial in range(40):
    A = [rnd.randint(-6, 6) for _ in range(rnd.randint(1, 4))]
    if A[-1] == 0: A[-1] = 1
    for w0 in [rnd.randrange(0, 4096) for _ in range(6)]:
        g = G(w0, A)
        if g == 0: continue
        l = v2(g)
        if l > 6: continue
        tot['balls'] += 1
        # injectivity: w = w0 + 2^(l+1) u, u < 2^m ; F(w) mod 2^(2l+1+m) distinct and all = F(w0) mod 2^(2l+1)
        ok = True
        for m in range(0, 4):
            vals = set()
            for u in range(2**m):
                w = w0 + (u << (l+1))
                vals.add(F(w, A, M) % 2**(2*l+1+m))
                if (F(w, A, M) - F(w0, A, M)) % 2**(2*l+1) != 0: ok = False
            if len(vals) != 2**m: ok = False
        tot['inj'] += ok
        # affine form after h=2l+1 steps
        h = 2*l+1
        z0 = F(w0, A, M) % 2**h   # any rep of the image ball residue mod 2^h
        # use actual z = z0 + 2^h q with random q
        good = True
        for _ in range(3):
            q = rnd.getrandbits(60)
            outs = []
            for (y, e) in arms:
                x1, o1 = tag(y + 3**e*z0, h)
                x2, o2 = tag(y + 3**e*(z0 + (q << h)), h)
                good &= (o1 == o2 and x2 == x1 + 3**(e+o1)*q)
                outs.append((e+o1, o1))
            tot['odd'] += 1   # slopes 3^(e+o): odd by construction
            g0 = abs(arms[0][1]-arms[1][1]); g1 = abs(outs[0][0]-outs[1][0])
            tot['gap'] += (g1 <= g0 + h)
            if g1 > g0 + h: good = False
        tot['form'] += good
print(tot)
print("balls", tot['balls'], "injectivity+uniform-image OK", tot['inj'], "affine form OK", tot['form'], "gap<=orig+h count", tot['gap'], "of", tot['odd'])

# (b) fee check from the landed Lean statements: Y=244+288k, not 2^19 | 56+72k => W Y = residueRank Y = (128 if k%12=9 else 81)*Y
for c, sh, cst, want in ((5, 5, 236, 278320), (8, 4, 172, 51776)):
    ok = True
    for res in [want]:
        # (Y-20)/4 = 56+72k  (since 72k=(Y-244)/4)
        k_ok = res % 2**19 != 0
        print("c", c, "(Y-20)/4 mod 2^19 =", res, "-> not divisible by 2^19:", k_ok, "; 56+72k=(Y-20)/4 identity:", all(56+72*k == (244+288*k-20)//4 for k in range(1000)))
    # numeric margin: 128000*Y < 81000*B with Y=(2^(a+sh)-cst)/81, B=2^a-12
    for a in (1406, 2000, 10**5):
        Y = (2**(a+sh) - cst)//81; B = 2**a - 12
        assert 128000*Y < 81000*B, (c, a)
    print("  128000Y < 81000B holds (a=1406,2000,1e5); asymptotic ratio 128000*2^sh/81 /81000 =", 128000*2**sh/81/81000)
