# fcr2.py (Dingus84, part m-1f8c308ee18f) stdlib, exact integers: the small facts used in the note.
import random
from math import log2
def T(n, d=1): return (3 * n + d) // 2 if n & 1 else n // 2
random.seed(84)
# 1. identity transfer: T^j(2^j u + r) = 3^i u + s  (world 1)  =>  T_d^j(2^j u' + d r) = 3^i u' + d s  (world d), all integers u'
nchk = 0
for _ in range(400):
    j = random.randint(1, 14); r = random.randrange(1 << j)
    x = r; i = 0
    for _k in range(j):
        i += x & 1; x = T(x)
    s = x                                    # T^j(r) = s, so T^j(2^j u + r) = 3^i u + s
    for u in (0, 1, 2, 7, 1000, -1, -3, -1000):
        y = (1 << j) * u + r
        for _k in range(j): y = T(y)
        assert y == 3 ** i * u + s
    for d in (-1, 5, 7, -5, 13):
        for u in (-1000, -7, -1, 0, 1, 2, 9, 1000):
            y = (1 << j) * u + d * r
            for _k in range(j): y = T(y, d)
            assert y == 3 ** i * u + d * s
            nchk += 1
print("1. identity transfer r->d*r, s->d*s: %d instances OK (d = -1, 5, 7, -5, 13; u' of both signs)" % nchk)
# 2. where +d is visible: 2^h T_d^h(n) - 3^i n = d * c_v with c_v > 0 depending only on the parity word v
bad = 0
for _ in range(2000):
    n = random.randrange(1, 10 ** 6); h = random.randint(1, 40)
    for d in (1, -1, 5):
        x = d * n; i = 0                     # the world-d orbit of d*n has the parity word of the world-1 orbit of n
        for _k in range(h):
            i += x & 1; x = T(x, d)
        cd = (1 << h) * x - 3 ** i * (d * n)
        if d == 1: c1 = cd; i1 = i
        else: bad += (cd != d * c1) or i != i1
    bad += c1 < 0
print("2. correction term d*c_v, c_v >= 0, same word: mismatches", bad)
# 3. arrival clocks are past the digit horizon: tau(n) >= log2 n, class of n mod 2^tau has one member below 2^tau
N = 1 << 16; tau = [0] * (N + 1); worst = 1e9
for n in range(2, N + 1):
    x = n; h = 0
    while x >= n and x != 1: x = T(x); h += 1
    while x > N: x = T(x); h += 1
    tau[n] = h + tau[x]
    assert (1 << tau[n]) >= n
    if n & 1 and n > 1: worst = min(worst, tau[n] / log2(n))
print("3. tau(n) >= log2 n for all n <= 2^16; min tau/log2(n) over odd n>1: %.4f" % worst)
# 3b. number of n with tau(n) = H exactly (inverse tree of 1, cycle edge 1<-2 excluded after start)
lvl = {1}; rows = []
for H in range(1, 46):
    nxt = set()
    for m in lvl:
        if 2 * m != 2 or H == 1: nxt.add(2 * m)
        if m % 3 == 2:
            p = (2 * m - 1) // 3
            if p != 1: nxt.add(p)
    lvl = nxt - {1}
    rows.append((H, len(lvl)))
for H, a in rows:
    if H in (10, 20, 30, 40, 45): print("   H=%d: #{n: tau(n)=H} = %d   (4/3)^H = %.0f   log2(count)/H = %.4f" % (H, a, (4 / 3) ** H, log2(a) / H))
print("   so arrivals by clock H number at most 2^(H+1) (trivial) and about (4/3)^H: I^0.8806 arrivals need H >= 0.8806*log2 I, about %.2f log2 I at rate 4/3" % (0.8806 / log2(4 / 3)))
# 4. integer-specific base facts: least start not reaching 1
def reaches1(n, d, cap=10 ** 5):
    seen = set()
    while n != 1 and n not in seen and cap:
        seen.add(n); n = T(n, d); cap -= 1
    return n == 1
for d in (1, -1, 5):
    f = next((n for n in range(1, 10 ** 5) if not reaches1(n, d)), None)
    print("4. world %+d: least n < 10^5 not reaching 1: %s" % (d, f))
print("   label arrived:=visits 5: least n not arrived: 1 (1,2,4,8,16 never visit 5); 3 -> 5 arrives")
assert all(T(5 * m, 5) == 5 * T(m) for m in range(1, 10 ** 5)); print("   T_5(5m) = 5 T_1(m) for m < 10^5: the multiples of 5 in 3x+5 are a copy of 3x+1 that never reaches 1")
assert all(T(-m, 1) == -T(m, -1) for m in range(1, 10 ** 5)); print("   T_1(-m) = -T_{-1}(m): 3x-1 on positives is 3x+1 on negatives")
# 5. spine units y_j = (4^j-1)/3, j not divisible by 3: T(y_j) = 2^(2j-1); pairwise disjoint trees, each a planted-unit control
ys = [(4 ** j - 1) // 3 for j in range(2, 12) if j % 3]
assert all(y % 2 == 1 and y % 3 != 0 and T(y) == 2 ** (2 * j - 1) for y, j in zip(ys, [j for j in range(2, 12) if j % 3]))
print("5. spine units:", ys)
# 6. planted unit y: tau_y consistent at every n != y (checked n <= 2*10^5, y = 341, 5)
for y in (341, 5):
    def intree(n):
        while n != 1:
            if n == y: return True
            n = T(n)
        return False
    defects = [n for n in range(2, 2 * 10 ** 5) if intree(n) != intree(T(n))]
    print("6. planted unit %d: label defects (n in tree but T(n) not, or reverse) at n =" % y, defects)
