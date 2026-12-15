#!/usr/bin/env python3
"""Controls for the B01 slice, exact integers, own code (kolpakov package read as DATA).

usage: python3 -I b01_controls.py GRAPH.json FLOOR35.json

1. Reduction: T^33 of the buyer ports B, 9B-1 are 81z+560 and 3z-11; the two donors I (clock 72) and
   C (clock 69) have upper ports 3z-11 and z and a common lower port. Checked as affine identities in j
   (endpoints j=0,1 with the parity word fixed because 2^clock divides the stride) and on random j.
2. Price (arithmetic part only): for all 35 Floor forms D = D0 + D1 j: 0 < D0 < 2^30 B0, 0 < D1 < 2^30 B1,
   D = 2098 mod 2304 for every j.  NOT checked here: that each form is a registered Floor licence
   (guards, Raised classes, live inequalities); that is taken from the package.
3. Graph edges: each Floor form D gives an edge between the normalised images of D and 9D-1 (affine in
   r = (z+2)/3); we recompute both vertices and compare with GRAPH.json, then recompute the components.
"""
import sys, json, random
B0, B1 = 127132253902162, 507227047723008
Z0, Z1 = 464444146250644, 1853020188851841
def Tk(n, k):
    for _ in range(k):
        n = (3*n+1)//2 if n & 1 else n//2
    return n
def v2(n):
    return (n & -n).bit_length()-1
def image(f0, f1):
    """affine image of j -> f0+f1*j after c = v2(f1) forced steps: returns (c, g0, g1)"""
    c = v2(f1); g0 = Tk(f0, c); g1 = Tk(f0+f1, c)-g0
    for j in (2, 3, 7, 10**6+3, 2**70+12345):
        assert Tk(f0+f1*j, c) == g0+g1*j
    return c, g0, g1
G = json.loads(open(sys.argv[1]).read()); F = json.loads(open(sys.argv[2]).read())
R0, RS = G['r']
assert Z1 == 3**32 and RS == 3**31 and 3*R0-2 == Z0 and B1 == 2**33*3**10
# 1. reduction
cb, lo0, lo1 = image(B0, B1); cb2, up0, up1 = image(9*B0-1, 9*B1)
assert cb == cb2 == 33
print('buyer clock', cb, ' T^33(B) = 81z+560:', (lo0, lo1) == (81*Z0+560, 81*Z1), ' T^33(9B-1) = 3z-11:', (up0, up1) == (3*Z0-11, 3*Z1))
I = (10652598036183380693554, 42501298345826806923264); C = (35952518372119200322354, 143441881917165473366016)
res = {}
for name, D in (('I', I), ('C', C)):
    c, a0, a1 = image(*D); c2, b0, b1 = image(9*D[0]-1, 9*D[1]); assert c == c2
    res[name] = (c, (a0, a1), (b0, b1)); print(name, 'clock', c, 'T^c(D) =', (a0, a1), 'T^c(9D-1) =', (b0, b1))
def is_form(p, a, b): return p == (a*Z0+b, a*Z1)
okI = is_form(res['I'][1], 3, -11) or is_form(res['I'][2], 3, -11)
okC = is_form(res['C'][1], 1, 0) or is_form(res['C'][2], 1, 0)
lowI = [p for p in res['I'][1:] if not is_form(p, 3, -11)]; lowC = [p for p in res['C'][1:] if not is_form(p, 1, 0)]
print('I has port 3z-11:', okI, ' C has port z:', okC, ' other ports equal:', lowI == lowC and len(lowI) == 1, lowI)
rng = random.Random(1)
for _ in range(200):
    j = rng.randrange(2**80); z = Z0+Z1*j; b = B0+B1*j
    assert {Tk(b, 33), Tk(9*b-1, 33)} == {3*z-11, 81*z+560}
    i = I[0]+I[1]*j; c = C[0]+C[1]*j
    si = {Tk(i, 72), Tk(9*i-1, 72)}; sc = {Tk(c, 69), Tk(9*c-1, 69)}
    assert 3*z-11 in si and z in sc and (si-{3*z-11}) == (sc-{z})
print('reduction Q(P,B) <-> (P(81z+560) <-> P(z)): port identities hold on 200 random j < 2^80 and as affine forms')
# 2. price
bad = 0
for (D0, D1), tick in F:
    if not (0 < D0 < 2**30*B0 and 0 < D1 < 2**30*B1 and D0 % 2304 == 2098 and D1 % 2304 == 0): bad += 1
print('35 Floor forms: D0 < 2^30 B0, D1 < 2^30 B1, D = 2098 mod 2304 for all j:', 'all pass' if bad == 0 else '%d FAIL' % bad,
      ' max D0/(2^30 B0) = %.3e' % max(D0/(2**30*B0) for (D0, D1), t in F), ' max D1/(2^30 B1) = %.3e' % max(D1/(2**30*B1) for (D0, D1), t in F))
# 3. edges
def norm(g0, g1):
    a, rem = divmod(g1, RS); assert rem == 0
    return [a, g0-a*R0]
V = [tuple(x) for x in G['left']+G['right']]; par = {v: v for v in V}
def find(v):
    while par[v] != v: v = par[v]
    return v
mism = 0
for k, ((D0, D1), tick) in enumerate(F):
    c, a0, a1 = image(D0, D1); c2, b0, b1 = image(9*D0-1, 9*D1); assert c == c2
    e = sorted([norm(a0, a1), norm(b0, b1)]); ge = G['edges'][k]
    if sorted(ge[1:]) != e or ge[0] != tick or tuple(e[0]) not in par or tuple(e[1]) not in par: mism += 1
    else: par[find(tuple(e[0]))] = find(tuple(e[1]))
# the buyer's own two ports are NOT an edge (that is the comparison to prove); the forms 243r+398, 9r-17, 3r-2 are G['xyz']
comps = {}
for v in V: comps.setdefault(find(v), []).append(v)
sizes = sorted(len(c) for c in comps.values())
L = set(map(tuple, G['left'])); Rt = set(map(tuple, G['right']))
print('35 edges recomputed from FLOOR35 (clock = v2 of stride):', 'all match GRAPH.json' if mism == 0 else '%d MISMATCH' % mism,
      ' components', sizes, ' left/right are exactly the two components:', sorted(map(set, comps.values()), key=len) == [L, Rt])
print('xyz', G['xyz'], ' 243r+398 in left:', (243, 398) in L, ' 9r-17, 3r-2 in right:', (9, -17) in Rt and (3, -2) in Rt)
