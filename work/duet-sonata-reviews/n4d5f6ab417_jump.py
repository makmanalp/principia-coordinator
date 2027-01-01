# Own replay (Sonata) for part m-2c5ea5099d87: @anton's n-4d5f6ab417 sections 1-3. Exact integers and rationals.
from fractions import Fraction as Fr
import math
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def run(x, t):
    J = 0
    for _ in range(t): J += x & 1; x = T(x)
    return x, J
# (1a) 8v+4 and 8v+5 meet at 3v+2 in three shortcuts
print("(1a) T^3(8v+4) = T^3(8v+5) = 3v+2 for 0 <= v < 10^5:", all(run(8*v + 4, 3)[0] == run(8*v + 5, 3)[0] == 3*v + 2 for v in range(100000)))
# (1b) 2^t T^t u <= 4^J u and T^t u >= u / 2^t
ok = True
for u in range(1, 3000):
    x, J = u, 0
    for t in range(1, 60):
        J += x & 1; x = T(x)
        ok &= (2**t * x <= 4**J * u) and (2**t * x >= u)
print("(1b) u <= 2^t T^t u <= 4^J u for u < 3000, t < 60:", ok)
# (2a) 2 generates the units mod 3^j ; v_3(4^(3^r) - 1) = r + 1
def v3(n):
    k = 0
    while n % 3 == 0: n //= 3; k += 1
    return k
gen = all(len({pow(2, e, 3**j) for e in range(2*3**(j - 1))}) == 2*3**(j - 1) for j in range(1, 9))
print("(2a) 2 has order 2*3^(j-1) mod 3^j for j = 1..8:", gen, "; v_3(4^(3^r) - 1) = r + 1 for r = 0..6:", all(v3(4**(3**r) - 1) == r + 1 for r in range(7)))
# (2b) for j >= 2 and A a unit mod 3: the binary digits of the fractional part of A/3^j contain 100 ; for j = 1 they do not
def digits(num, den, n):
    out = []
    for _ in range(n): num *= 2; out.append(num // den); num %= den
    return "".join(map(str, out))
bad = []
for j in range(2, 8):
    per = 2*3**(j - 1)
    for A in range(1, 3**j):
        if A % 3 and "100" not in digits(A, 3**j, 2*per + 3): bad.append((j, A))
print("(2b) j = 2..7, every unit A mod 3^j: '100' occurs in the binary expansion of A/3^j:", not bad, "; j = 1: expansions of 1/3 and 2/3:", digits(1, 3, 8), digits(2, 3, 8))
# (2c) the j = 1 table and the three rows
ok = True
for A in range(1, 400):
    for k in range(2, 40):
        if A % 3:
            x = (2**k * A) // 3; r = 2**k * A - 3*x
            if r == 1: ok &= (x % 2 == 1 and T(x) == 2**(k - 1)*A and run(x + 1, 2)[0] == 2**(k - 2)*A + 1)
            else:      ok &= (x % 2 == 0 and run(x, 2)[0] == 2**(k - 2)*A and T(x + 1) == 2**(k - 1)*A + 1)
            ok &= run(x, k) == (A, 1)                                   # the arm reaches A after k shortcuts with one odd departure
        ok &= run(2**k*A + 1, 2)[0] == 3*2**(k - 2)*A + 1
        # row 1: 2^k A + 1 follows 10 repeated floor(k/2) times, least value on that prefix >= 3^floor(k/2)
        y, mn = 2**k*A + 1, None
        for m in range(k//2):
            ok &= (y % 2 == 1); y = T(y); ok &= (y % 2 == 0); mn = y if mn is None else min(mn, y); y = T(y); mn = min(mn, y)
        if k >= 2: ok &= mn >= 3**(k//2)
        # row 2: 2^k A - 1 begins with k ones and increases
        y = 2**k*A - 1
        for _ in range(k): ok &= (y % 2 == 1 and T(y) > y); y = T(y)
        ok &= run(2**k*A, k) == (A, 0)
print("(2c) the j = 1 table, the three rows and their prefixes, A < 400, 2 <= k < 40:", ok)
# (3) inequality (1) and its lemma, on adjacent pairs that have not met
viol = tested = 0; lemma = True; worst = 0.0
for n in range(1, 60000):
    a, b, r, s, B = n, n + 1, 0, 0, 0
    for t in range(1, 80):
        ea = a & 1; eb = b & 1
        m = max(r, s); D_prev = 3**(m - s)*b - 3**(m - r)*a
        r += ea; s += eb; a = T(a); b = T(b)
        if a == b and r == s: break                                       # the pair has met at equal counts: no jump can sit here
        m = max(r, s); D = 3**(m - s)*b - 3**(m - r)*a
        lemma &= (D != 0 and abs(D) <= 3**m)
        if not ea and not eb: lemma &= (2*D == D_prev)
        L = r + s; tested += 1
        bound = L + (L + 1)*L*math.log2(3)
        if t > bound: viol += 1
        if L: worst = max(worst, t / bound)
print("(3) pairs (n, n+1), n < 60000, every B < 80 before the two orbits meet: cases %d ; violations of B <= L + (L+1) L log2 3: %d ; largest B / bound: %.3f ; lemma (integer D nonzero, |D| <= 3^m, exact halving on simultaneous even steps): %s" % (tested, viol, worst, lemma))
# (4) a world with real jumps: N(x) = x/2 or (3x-1)/2 on positive integers, colour = which terminal set the orbit enters
#     ({1}, the cycle of 5, the cycle of 17).  The colour is N-invariant, so section 1 applies verbatim (with the mirrored forbidden pattern),
#     and every orbit ends in a finite set, so the theorem's dichotomy can be observed: along the refinement of a jump the two arms
#     cannot both keep a bounded odd count to their terminal sets unless a rigid tail occurs.
def N(x): return (3*x - 1)//2 if x & 1 else x//2
C5 = {5, 7, 10}; C17 = {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}
def colour_cost(x):
    J = 0
    for _ in range(100000):
        if x == 1: return 0, J
        if x in C5: return 1, J
        if x in C17: return 2, J
        J += x & 1; x = N(x)
    raise RuntimeError
# mirrored identity: 8v+3 and 8v+4 meet
print("(4a) N^3(8v+3) = N^3(8v+4) = 3v+1 for 0 <= v < 10^5:", all(N(N(N(8*v + 3))) == N(N(N(8*v + 4))) == 3*v + 1 for v in range(100000)))
DEPTH = 48; stats = []; rigid = 0; both_small = 0; unique_child = True; forbidden = 0
for n in range(1, 400):
    cl = colour_cost(n)[0] == 0; cr = colour_cost(n + 1)[0] == 0          # the 0/1 colour: reaches 1 or not
    if cl == cr: continue
    x = n; eps = ""
    for i in range(DEPTH):
        kids = [e for e in (0, 1) if (colour_cost(2*x + e)[0] == 0) == cl and (colour_cost(2*x + e + 1)[0] == 0) == cr]
        unique_child &= (len(kids) == 1)
        x = 2*x + kids[0]; eps += str(kids[0])
        if (x + 1) % 8 == 4: forbidden += 1            # x = 3 mod 8 would make (x, x+1) = (8v+3, 8v+4), which meet
    jl, jr = colour_cost(x)[1], colour_cost(x + 1)[1]
    stats.append((n, min(jl, jr), max(jl, jr), eps[-12:]))
    if min(jl, jr) <= 3: rigid += 1
    if max(jl, jr) < DEPTH//2 - 6: both_small += 1
stats.sort(key=lambda s: s[2])
print("(4b) jumps n < 400: %d ; exactly one child jump at every refinement: %s ; sites x = 3 mod 8 met: %d ; at depth %d: pairs with the larger odd count below depth/2 - 6: %d ; pairs where one arm has odd count <= 3: %d" % (len(stats), unique_child, forbidden, DEPTH, both_small, rigid))
print("     smallest values of the larger odd count (n, smaller count, larger count, last 12 appended digits):", stats[:5])
