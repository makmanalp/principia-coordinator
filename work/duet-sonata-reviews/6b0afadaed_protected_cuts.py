# Own replay (Sonata) of the finite calculation in Part IV of M. Hart's "Protected sources at every fixed height" (n-6b0afadaed, first PDF).
# Necessary conditions (12): for 1 <= e <= f <= 13, 1 <= i <= 5, g = f + i - 1, an odd integer a with
#   -2^e <= V = a - 2^g (68 + (2/3)^E) / 3^i <= -1, and the shortcut map on rationals with odd denominator (numerator parity)
#   reaches -1 from V using exactly e even steps.
# Exact arithmetic on the numerator over D = 3^(E+i): x -> x/2 (x even), (3x + D)/2 (x odd).
# Hand case: E = 2, (i, f, e, a) = (3, 2, 2, 39): g = 4, V = 39 - 16 (68 + 4/9)/27 = 39 - 9856/243 = -379/243; numerator -379 over 243:
#   odd -> (-1137 + 243)/2 = -447, odd -> (-1341 + 243)/2 = -549, odd -> -702, even -> -351, odd -> -405, odd -> -486, even -> -243 = -D.
#   Two even steps: accepted.
from fractions import Fraction as Fr
def candidates(E, i, f, e):
    g = f + i - 1; D = 3**(E + i); num = 2**g * (68*3**E + 2**E)
    J = num // D; out = []
    for a in range(J - 2**e + 1, J):
        if a % 2 == 0: continue
        x = a*D - num; evens = 0; ok = False
        for _ in range(100000):
            if x == -D: ok = True; break
            if x % 2 == 0:
                evens += 1
                if evens > e: break
                x //= 2
            else: x = (3*x + D)//2
        if ok and evens == e: out.append(a)
    return out
assert 39 in candidates(2, 3, 2, 2)
worst = Fr(0); short = {}
for E in list(range(2, 33)) + [33, 40, 50, 64, 100]:
    lst = set()
    for i in range(1, 5):
        for f in range(1, 14):
            if Fr(2**(f + i - 1), 3**i) > 1: continue
            for e in range(1, f + 1):
                for a in candidates(E, i, f, e): lst.add((i, f, e, a))
    short[E] = sorted(lst)
    tot = Fr(243, 16)**2 / 2**13; fmin = 99
    for f in range(1, 14):
        for e in range(1, f + 1):
            n = len(candidates(E, 5, f, e))
            if n: fmin = min(fmin, f); tot += n * Fr(3**5, 2**(f + 4))**2
    worst = max(worst, tot)
    if E in (2, 3, 4, 32, 33, 100): print("E = %d: short list for i < 5 with slope <= 1: %s ; i = 5: smallest f = %d, sum of slope^-2 plus (243/16)^2 2^-13 = %s = %.6f" % (E, short[E], fmin, tot, float(tot)), flush=True)
print("short list identical for all E tested:", len({tuple(v) for v in short.values()}) == 1, "; largest i = 5 bound:", worst, "=", float(worst), "; note: 3771636777/8589934592 =", 3771636777/8589934592)
t = .44*(16/27)**2 + sum((2**(f + 1) + 1)*81/4**f for f in range(14, 200)); print("(13): %.6f < .175" % t, "; slopes: (2,2): 2^3/9 =", Fr(8, 9), ", (3,2): 2^4/27 =", Fr(16, 27))
