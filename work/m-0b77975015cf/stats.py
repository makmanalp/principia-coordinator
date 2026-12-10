import random, sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from jcrit import J
def G(n, m): return J(3**n*m-1)[0] - 2*n
def served(h, m):
    g = G(h+1, m)
    for n in range(0, h-6):
        if 2**n*m-1 <= 0: continue
        if G(n, m) == g: return n
    return None
random.seed(3)
print('h  bits  samples  served_fraction   (served = some paid line n<=h-7 merges with line h+1)')
for h in (7, 10, 15, 25, 40):
    for bits in (12, 24, 48, 96, 192):
        S = 3000 if bits <= 48 else 1200
        c = 0
        for _ in range(S):
            m = random.getrandbits(bits) | 1 | (1 << (bits-1))
            c += served(h, m) is not None
        print(h, bits, S, round(c/S, 4))
# parity obstruction: sigma parities of all paid lines differ from line h+1 => no synchronous meeting at all
print('smallest unserved (h,m), m odd >= 3:')
for h in (7, 8, 9, 10):
    out = []
    m = 3
    while len(out) < 6:
        if served(h, m) is None: out.append(m)
        m += 2
    print(h, out)
# exhaustive small range, h = 7..20, m odd < 2^14
for h in (7, 12, 20):
    c = t = 0
    for m in range(3, 1 << 14, 2):
        t += 1; c += served(h, m) is not None
    print('exhaustive h', h, 'm<2^14 served', c, 'of', t, round(c/t, 4))
