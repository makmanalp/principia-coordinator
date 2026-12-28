# Own checks (Sonata) of the finite claims in F. Franz's mirror table n-bc73f651b2 (part m-db81346e1ea1).
# Controls from the part text (A. Rossi): U_j = T with the outputs at a = 265 + 324 j and b = 313 + 384 j swapped; z = 235 + 288 j.
# V: seed y0 = 3 mod 6, y0 > 12; at each y_i, V(y_i) = T(y_i) + 1 if T(y_i) is even, else T(y_i) - 2; y_{i+1} = V(y_i); elsewhere V = T.
# Lean statements read from the ledger files:
#   StrictCarry.strict:  1 <= oddCount l z  ->  3^oddCount * z < 2^l * T^l z
#   CarryMin.carry_ge:   3^K z + 3^K <= 2^l T^l z + 2^K            (K = oddCount l z)
#   StrictCarry.cycle_pow: T^p x = x, K >= 1 -> 3^K < 2^p
#   CycleBounds.cycle_freq: cycle with all sites >= N: K >= 1, 3^K < 2^p, 2^p <= (3 + 1/N)^K
import math
from fractions import Fraction as Fr
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
def Tn(x, n):
    for _ in range(n): x = T(x)
    return x
def mkU(j):
    a, b = 265 + 324*j, 313 + 384*j
    return (lambda x: T(b) if x == a else T(a) if x == b else T(x)), a, b, 235 + 288*j
def mkV(y0, depth=400):
    ys = {}; y = y0
    for _ in range(depth):
        t = T(y); ny = t + 1 if t % 2 == 0 else t - 2; ys[y] = ny; y = ny
    return (lambda x: ys.get(x, T(x))), ys
def run(M, x, n):
    K = 0
    for _ in range(n): K += x & 1; x = M(x)
    return K, x
bad = []
# 1. arithmetic of U_j
for j in range(0, 20000):
    U, a, b, z = mkU(j)
    ok = Tn(z, 3) == a and T(b) == 2*z and Tn(b, 5) == a and 5*a == 27*(b - a) + 29 and a % 3 == 1 and b % 3 == 1 and b % 16 == 9
    orbit = [z]; 
    for _ in range(5): orbit.append(U(orbit[-1]))
    ok = ok and orbit[5] == z and orbit[:5] == [z, T(z), Tn(z, 2), a, 2*z] and sum(v & 1 for v in orbit[:5]) == 3 and min(orbit) == z
    ok = ok and 27 < 32 and Fr(32) > (3 + Fr(1, z))**3 and 2*U(b) - 3*b == 1 - 3*(b - a) < 0
    if not ok: bad.append(j)
print("1. U_j for j < 20000: T^3 z = a, T b = 2z, T^5 b = a, 5a = 27(b-a)+29, a = b = 1 mod 3, b = 9 mod 16, the 5-cycle z,Tz,T^2z,a,2z with 3 odd inputs and minimum z, 32 > (3+1/z)^3, carry at b = 1 - 3(b-a) < 0: failures", len(bad))
x, n = 313, 0
while x != 1: x = T(x); n += 1
print("   T^n(313) = 1 first at n =", n, "(note: 83)")
# 2. the four short Lean rows on U_j and V
def rows(M, starts, L):
    strict = carry = True
    for x0 in starts:
        x, K = x0, 0
        for l in range(1, L + 1):
            K += x & 1; x = M(x)
            if K >= 1 and not 3**K * x0 < 2**l * x: strict = False
            if not 3**K * x0 + 3**K <= 2**l * x + 2**K: carry = False
    return strict, carry
for j in (0, 1, 2, 3, 7):
    U, a, b, z = mkU(j)
    s, c = rows(U, [b], 1); K, e = run(U, z, 5)
    print("2. U_%d: strict at (l=1, z=b): %s ; carry_ge at (1, b): %s ; cycle_pow on the 5-cycle (3^3 < 2^5): %s ; cycle_freq upper part with N = z: %s" % (j, s, c, 3**K < 2**5, Fr(2)**5 <= (3 + Fr(1, z))**K))
for y0 in (15, 21, 27, 33, 39, 99, 1005):
    V, ys = mkV(y0)
    seq = [y0]
    for _ in range(60): seq.append(V(seq[-1]))
    grow = all(seq[i + 1]*4 >= 5*seq[i] for i in range(60)); m3 = all(v % 6 == 3 for v in seq)
    kinds = ["+1" if ys[v] == T(v) + 1 else "-2" for v in seq[:60]]
    firstm = next(i for i, k in enumerate(kinds) if k == "-2"); firstp = next(i for i, k in enumerate(kinds) if k == "+1")
    ym = seq[firstm]; yp = seq[firstp]
    print("   V from %d: 60 steps all = 3 mod 6: %s, growth >= 5/4: %s ; first -2 edit at y_%d (carry 2V-3y = %d: strict %s, carry_ge %s) ; first +1 edit at y_%d (carry %d: strict %s, carry_ge %s)" % (
        y0, m3, grow, firstm, 2*V(ym) - 3*ym, *rows(V, [ym], 1), firstp, 2*V(yp) - 3*yp, *rows(V, [yp], 1)))
# 3. section 2: rerouted branches
bad = 0; cnt = 0
for j in range(0, 200000):
    a, b = 265 + 324*j, 313 + 384*j
    assert 3*(4*a + 1) + 1 == 4*(3*a + 1)                                  # u(a) = 4a+1 descends to 3a+1 = 2 U(b)
    if (a - 5) % 16 == 0 and ((a - 5)//16) % 3 != 1:                       # u(x) = a
        x = (a - 5)//16; cnt += 1
        if not (j % 4 == 3 and x >= 77 and b < 20*x and 4*a + 1 < 65*x and 3*a + 1 == 16*(3*x + 1) and Fr(1, b) + Fr(1, 4*a + 1) >= Fr(1, 17*x)): bad += 1
    if (a - 1) % 4 == 0 and ((a - 1)//4) % 3 == 1: bad += 1               # u(x) = a through 4x+1 would need a = 2 mod 3
    if ((b - 1) % 4 == 0 and ((b - 1)//4) % 3 == 1) or ((b - 5) % 16 == 0 and ((b - 5)//16) % 3 != 1): bad += 1   # u(x) = b impossible
print("3. j < 200000: cases u(x) = a: %d (all with j = 3 mod 4, x >= 77, b < 20x, 4a+1 < 65x, 3a+1 = 16(3x+1), 1/b + 1/(4a+1) >= 1/(17x)); u(x) = b never; failures: %d" % (cnt, bad))
# 4. section 5: a power 2^h 3^r strictly between a and b with h >= s+1
lst = [18,54,96,128,162,192,216,256,288,324,384,384,432,486,486,512,576,576,648,648,768,768,768,768]
bad = 0; seen = set(); listbad = 0
def smooth(n):
    while n % 2 == 0: n //= 2
    while n % 3 == 0: n //= 3
    return n == 1
for j in range(0, 300000):
    a, b = 265 + 324*j, 313 + 384*j; s = ((b - a) & -(b - a)).bit_length() - 1; d = (b - a) >> s
    if not (s >= 2 and d % 6 == 3): bad += 1
    found = False; r = 0
    while 3**r < b and not found:
        h = max(s + 1, (a // 3**r).bit_length() - 1)
        for hh in (h, h + 1):
            if hh >= s + 1 and a < 2**hh * 3**r < b: found = True
        r += 1
    bad += not found
    if d <= 141:
        v = lst[(d - 3)//6]; seen.add(d)
        if not (smooth(v) and v % 2 == 0 and a < v * 2**s < b): listbad += 1
gaps = [768,864,972,1024,1152,1296,1458,1536]
print("4. j < 300000: s >= 2, d = 3 mod 6, and some 2^h 3^r (h >= s+1) strictly between a and b: failures %d ; the note's list for d <= 141: %d distinct d met, failures %d ; ratios in 768..1536 at most 9/8: %s ; 147 * 27/5 = %.1f >= 768: %s" % (
    bad, len(seen), listbad, all(Fr(y, x) <= Fr(9, 8) and smooth(x) for x, y in zip(gaps, gaps[1:])), 147*27/5, 147*27/5 >= 768))
# 5. section 4: the double sum
tot = Fr(0)
for t in range(68, 301):
    tot += Fr(sum(math.comb(t - 1, i - 1) * 3**(t - i) * max(0, 25*3**i - 4*2**t) for i in range(1, t + 1)), 25*6**t)
q = sum(Fr(1, k) for k in range(8, 14))
tail = 2.5*30*(29/30)**301
S = 1.5*float(q)*(float(tot) + 3/1000)
print("5. double sum for 68 <= t <= 300 = %.6f (< 431/1000: %s) ; sum_{q=8..13} 1/q = %.6f ; tail bound (5/2) 30 (29/30)^301 = %.6f (< 3/1000: %s) ; S <= %.5f (< 2/5: %s) ; S/3 = %.5f < log(32/27) = %.5f: %s" % (
    float(tot), tot < Fr(431, 1000), float(q), tail, tail < .003, S, S < .4, S/3, math.log(32/27), S/3 < math.log(32/27)))
# 6. section 5: at most three T-preimages in two steps
mx = 0
for x in range(1, 200000):
    p1 = [2*x] + ([(2*x - 1)//3] if (2*x - 1) % 3 == 0 else [])
    p2 = [w for y in p1 for w in ([2*y] + ([(2*y - 1)//3] if (2*y - 1) % 3 == 0 else []))]
    mx = max(mx, len(p2))
print("6. largest number of T-preimages in two steps, x < 200000:", mx, "(note: at most three)")
# 7. V at t = 1 changes the count of odd outputs on a window containing a +1 edit
V, ys = mkV(15); yp = next(v for v in sorted(ys) if ys[v] == T(v) + 1)
W = 1 << (yp.bit_length() + 1)
print("7. V from 15, first +1 edit at %d: odd outputs of T on [0, %d): %d, of V: %d" % (yp, W, sum(T(x) & 1 for x in range(W)), sum(V(x) & 1 for x in range(W))))
# 8. the note's list for every d = 3, 9, ..., 141 and every s >= 2 (whether or not some j realises the pair): a = (27 d 2^s + 29)/5
bad = 0
for i, d in enumerate(range(3, 142, 6)):
    for s in range(2, 80):
        lo = Fr(27*d * 2**s + 29, 5 * 2**s); hi = lo + d
        if not lo < lst[i] < hi: bad += 1
print("8. list entry strictly between a/2^s and b/2^s for all 24 values of d and 2 <= s < 80: failures", bad)
