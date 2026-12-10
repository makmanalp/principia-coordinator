# Actual instances of row (2;2,4): v = 3*2^h*m - 1, m odd, 2^h*m = 169 (mod 243)  [<=> 81u = 1+4v, (4u)%9 = 1]
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from jcrit import J
def G(n, m): return J(3**n*m-1)[0] - 2*n
def served(h, m):
    g = G(h+1, m)
    for n in range(0, h-6):
        if 2**n*m-1 > 0 and G(n, m) == g: return n
    return None
def base(h):
    c = 169*pow(2**h, -1, 243) % 243
    return c if c & 1 else c + 243          # m = base (mod 486)
def check_instance(h, m):
    v = 3*2**h*m - 1; u, rem = divmod(4*v+1, 81)
    assert rem == 0 and u & 1 and v & 1 and (4*u) % 9 == 1
random.seed(5)
for h in (7, 12, 20, 40):
    b = base(h); c = 0; first_s = []; first_u = []
    for j in range(8192):
        m = b + 486*j
        if j < 3: check_instance(h, m)
        s = served(h, m)
        if s is None:
            if len(first_u) < 3: first_u.append(m)
        else:
            c += 1
            if len(first_s) < 3: first_s.append((m, s))
    print('h', h, 'first 8192 instances (m < %d): served %d = %.4f' % (b+486*8192, c, c/8192), 'first unserved m', first_u, 'first served (m, line n)', first_s)
print('random instances: h, bits of m, samples, served fraction')
for h in (7, 12, 20, 40):
    b = base(h)
    for bits in (32, 64, 128, 256):
        S = 1500; c = 0
        for _ in range(S):
            m = b + 486*random.getrandbits(bits-9)
            c += served(h, m) is not None
        print(h, bits, S, round(c/S, 3))
