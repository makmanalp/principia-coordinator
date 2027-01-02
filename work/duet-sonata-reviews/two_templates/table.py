# Own replay (Sonata) for part m-369cf00fd134, item (3): @anton's n-fdc7a7940a, the 13-state table at a = 7, M = 9, B = 1000.
from fractions import Fraction as Fr
import itertools, random
a, M, B = 7, 9, 1000
ST = {  # label: (d, b, w, dest on 0, dest on 1)
 'A': (2, 2, 1228, None, 'B'), 'B': (2, 4, 1417, 'A', 'C'), 'C': (2, 7, 2125, 'F', 'L'), 'D': (2, 8, 1828, None, 'M'),
 'E': (1, 8, 1370, None, 'G'), 'F': (1, 5, 1026, None, 'B'), 'G': (1, 10, 2054, 'F', 'H'), 'H': (1, 13, 3080, 'I', 'K'),
 'I': (0, 7, 1417, None, 'J'), 'J': (1, 7, 2125, None, 'C'), 'K': (2, 16, 4253, 'D', None), 'L': (3, 7, 3657, 'D', None),
 'M': (2, 13, 2741, 'E', None)}
def step(d, b, p):
    q = (p + b) % 2; d2 = d + p - q
    if d2 < 0: return None
    num = 3**p*b + 3**d2*q - 7*p
    assert num % 2 == 0
    return d2, num//2, q
bad = []; edges = 0; direct = []
for s, (d, b, w, z, o) in ST.items():
    assert a*M + b > 2*3**d and w > B
    for p, dest in ((0, z), (1, o)):
        if dest is None: continue
        edges += 1
        r = step(d, b, p)
        d2, b2, w2 = ST[dest][:3]
        if r is None or r[:2] != (d2, b2) or b2 < 0: bad.append((s, p, dest, 'state', r)); continue
        c1 = 2*w2 < 3**p*w
        c2 = a*w2*M + b2*B <= 3**d2*B*M and a*w2 <= 3**d2*B
        if not (c1 or c2): bad.append((s, p, dest, 'price'))
        if not c1: direct.append(dest)
print("edges %d ; failures: %s ; destinations that need the direct bound: %s" % (edges, bad, sorted(set(direct))))
# missing edges: what the arithmetic would give
for s, (d, b, w, z, o) in ST.items():
    for p, dest in ((0, z), (1, o)):
        if dest is None:
            r = step(d, b, p); lab = [k for k, v in ST.items() if r and v[:2] == r[:2]]
            print("   missing edge %s --%d-->: arithmetic gives (d', b') = %s, table state with that (d, b): %s" % (s, p, r and r[:2], lab))
# run table
def run(s, j):
    for bit in [1]*j + [0]:
        s = ST[s][3 + bit]
        if s is None: return None
    return s
print("run table:", {s: [run(s, j) for j in (1, 2, 3)] for s in ('A', 'F', 'D', 'E', 'I')})
# condition (1) versus the automaton: all run sequences of length n over {1,2,3}
def ok1(seq, closed=False):
    for i in range(len(seq) - 1):
        if seq[i] == 3 and seq[i + 1] != 1: return False
    s = "".join(map(str, seq))
    return "3121" not in s
def survives(seq):
    s = 'A'
    for j in seq:
        s = run(s, j)
        if s is None: return False
    return True
mism = 0; tot = 0
for n in range(1, 12):
    for seq in itertools.product((1, 2, 3), repeat=n):
        # compare on prefixes that can still be continued: a final 3 or a final 312 is allowed by (1) as a prefix
        tot += 1
        if ok1(seq) != survives(seq): mism += 1
        if mism == 1 and ok1(seq) != survives(seq): print("   first mismatch:", seq, ok1(seq), survives(seq))
print("run sequences of length <= 11 from A: %d ; (1) holds on the sequence <=> the automaton never meets a missing edge: mismatches %d" % (tot, mism))
# the comparison itself on real orbits: Y = (7X + b)/3^d obeys 2Y' = 3^q Y + q
random.seed(1); chk = 0
for _ in range(20000):
    X = Fr(random.randrange(9, 10**9)); s = 'A'
    for _ in range(30):
        d, b, w, z, o = ST[s]; p = random.randrange(2); dest = (z, o)[p]
        if dest is None: p = 1 - p; dest = (z, o)[p]
        q = (p + b) % 2; Y = (7*X + b)/3**d; X2 = (3**p*X + p)/2; d2, b2 = ST[dest][:2]
        assert 2*(7*X2 + b2)/Fr(3**d2) == 3**q*Y + q; chk += 1
        X, s = X2, dest
print("identity 2Y' = 3^q Y + q checked on %d transitions (rational X, so it is the affine identity)" % chk)
# the claims about the particular comparison continued through missing edges
def cont(d, b, bits):
    for p in bits:
        q = int(p + b) % 2; d = d + p - q; b = (3**p*b + Fr(3)**d*q - 7*p)/2
    return d, b
H = lambda j: [1]*j + [0]
s3121 = cont(2, 2, H(3) + H(1) + H(2) + H(1)); print("A then runs 3,1,2,1 (arithmetic continued):", s3121, "; after five more runs 1:", cont(*s3121, H(1)*5), "; one more:", cont(*s3121, H(1)*6))
s32 = cont(2, 2, H(3) + H(2)); print("A then runs 3,2:", s32, "; then two runs 1:", cont(*s32, H(1)*2), "; one more:", cont(*s32, H(1)*3))
# one-sided entries
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def bits(x, n):
    out = []
    for _ in range(n): out.append(x & 1); x = T(x)
    return out, x
ok = True
for x in range(9, 200000):
    bs, y = bits(x, 6)
    if bs[:3] == [1, 1, 1]: ok &= (7*(x + 1) % 8 == 0 and 7*(x + 1)//8 < x and Fr(7*bits(x, 3)[1] + 7, 27) == Fr(7*(x + 1), 8))
    if bs == [1, 1, 0, 1, 1, 1]: ok &= (x % 64 == 27 and (63*x + 91) % 64 == 0 and Fr(7*y + 7, 27) == Fr(63*x + 91, 64) and ((63*x + 91)//64 < x or x in (27, 91)))
    if x % 9 == 1: ok &= ((7*x + 2) % 9 == 0 and (7*x + 2)//9 < x)
def reaches1(x):
    while x > 1: x = T(x)
    return True
print("one-sided entries for 9 <= x < 200000 (x = 1 mod 9; opening 111; opening 110111 <=> x = 27 mod 64):", ok, "; 27 and 91 reach 1:", reaches1(27) and reaches1(91))
