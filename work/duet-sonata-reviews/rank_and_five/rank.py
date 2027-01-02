# Own replay (Sonata), part m-aff7975e0eb6, item (1): @anton's n-eab9ddb6d3 sections 1-3.
# For odd m with r = floor((ceil(log2 m) - 1)/18) >= 1 and b = 18 r + floor(log2 m) + 1: if the matrix (D_{j+i}), j < b + 4r, i <= r,
# D_i = 2^(s_i), is column-rank deficient over Q, then 2 T^j m < m for some j <= 10 r.  Exact arithmetic.
from fractions import Fraction as Fr
import random, sys
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def clocks(m, count):
    s = [0]; x = m
    while len(s) < count:
        y = 3*x + 1; e = (y & -y).bit_length() - 1; x = y >> e; s.append(s[-1] + e)
    return s
def rank(rows):
    rows = [list(r) for r in rows]; rk = 0; ncol = len(rows[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(rows)) if rows[i][c] != 0), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]; pr = rows[rk]
        for i in range(rk + 1, len(rows)):
            if rows[i][c] != 0:
                f = Fr(rows[i][c], pr[c]); rows[i] = [a - f*b for a, b in zip(rows[i], pr)]
        rk += 1
    return rk
def test(m, rr=None):
    L = m.bit_length()                      # ceil(log2 m) for m not a power of two; floor(log2 m) = L - 1
    r = (L - 1)//18 if rr is None else rr
    if r < 1 or not (2**(18*r) < m): return None
    b = 18*r + (L - 1) + 1
    assert 2**(18*r)*m < 2**b
    s = clocks(m, b + 5*r + 2)
    rows = [[2**(s[j + i] - s[j]) for i in range(r + 1)] for j in range(b + 4*r)]   # row j divided by D_j
    full = rank(rows) == r + 1
    x = m; drop = None
    for j in range(1, 10*r + 1):
        x = T(x)
        if 2*x < m: drop = j; break
    return r, full, drop
random.seed(11); starts = []
for bits in (20, 24, 30, 37, 40, 55, 60, 75, 90, 110, 130, 160, 200):
    for _ in range(90): starts.append(("random", random.getrandbits(bits) | (1 << (bits - 1)) | 1))
for k in range(20, 201, 3): starts.append(("2^k-1", 2**k - 1))
for k in range(10, 100, 2): starts.append(("(4^k-1)/3", (4**k - 1)//3))
for per in ("10", "110", "1110", "100", "1100", "10110", "1101"):
    for rep in range(6, 60, 4):
        w = (per*rep); v = int(w, 2) | 1
        if v.bit_length() >= 20: starts.append(("periodic binary", v))
# planted relations: starts that reach 1 after few odd steps (then e = 2 forever, so D_{i+1} = 4 D_i from there on)
def back(x, depth, out, lim):
    if depth == 0: return
    for e in range(1, 400):
        num = x*2**e - 1
        if num % 3 == 0:
            y = num//3
            if y > 1 and y % 2 == 1 and y.bit_length() <= lim and y % 3 != 0 or (num % 3 == 0 and depth == 1 and (num//3) % 2 == 1 and (num//3).bit_length() <= lim and num//3 > 1):
                y = num//3
                if y.bit_length() >= 20: out.append(y)
                if y % 3: back(y, depth - 1, out, lim)
        if (x*2**e).bit_length() > lim + 2: break
pl = []; back(1, 3, pl, 150)
random.shuffle(pl)
for y in pl[:500]: starts.append(("reaches 1 in <= 3 odd steps", y))
cnt = {}; viol = []; defects = {}
for kind, m in starts:
    res = test(m)
    if res is None: continue
    r, full, drop = res
    c = cnt.setdefault(kind, [0, 0, 0]); c[0] += 1; c[1] += (not full); c[2] += (drop is not None)
    if not full:
        defects[kind] = defects.get(kind, 0) + 1
        if drop is None: viol.append((kind, m))
tot = sum(c[0] for c in cnt.values())
print("starts tested: %d ; rank defects: %d ; rank defect without a drop by 10 r (would contradict the theorem): %d" % (tot, sum(c[1] for c in cnt.values()), len(viol)))
for k, c in cnt.items(): print("   %-30s tested %4d, rank defects %3d, drops within 10 r %4d" % (k, c[0], c[1], c[2]))
# every admissible smaller r as well, on the planted family
extra = bad = 0
for kind, m in starts:
    if kind.startswith("reaches") or kind.startswith("(4"):
        L = m.bit_length()
        for rr in range(1, (L - 1)//18 + 1):
            res = test(m, rr)
            if res is None: continue
            extra += 1
            if not res[1] and res[2] is None: bad += 1
print("planted families, every admissible r: %d tests, contradictions %d" % (extra, bad))
