# Check of the positive expansion V_k(y) = h_k(y)/y = sum over odd x with U^k x = y of p_k(x)/x  (n-5a2070065a), own code, exact rationals.
# h_k(y) = 3^k Pr(Z_k = y mod 3^k) from the recursion h_k(y) = sum_g 3 2^-g h_{k-1}((2^g y - 1)/3), h_0 = 1.
# Hand value: h_1(1) = sum over even g of 3/2^g = 1 = 3 * Pr(Z_1 = 1) with Pr = 1/3.
from fractions import Fraction as F
def h(k, y, memo={}):
    y %= 3**k
    if k == 0: return F(1)
    if y % 3 == 0: return F(0)
    if (k, y) in memo: return memo[(k, y)]
    per = 2*3**(k - 1)                    # order of 2 mod 3^k
    tot = F(0)
    for g in range(1, per + 1):
        if (pow(2, g, 3)*y - 1) % 3 == 0:
            tot += F(3, 2**g) * h(k - 1, (2**g*y - 1)//3) / (1 - F(1, 2**per))
    memo[(k, y)] = tot; return tot
print("7 h_2(1..8):", [7*h(2, y) for y in range(1, 9)], "(known: 8, 16, 0, 11, 4, 0, 2, 22)")
# truncated positive series: all inverse odd paths of k steps with every gap <= G
def series(k, y, G):
    if k == 0: return F(1, y)
    tot = F(0)
    for g in range(1, G + 1):
        if (2**g*y - 1) % 3 == 0:
            x = (2**g*y - 1)//3
            tot += F(3*x, 3*x + 1) * series(k - 1, x, G) * F(1)   # p factor at x times the series below x
    return tot
for (k, y) in ((1, 1), (2, 1), (2, 5), (3, 7), (3, 17)):
    exact = h(k, y)/y
    print("k=%d y=%d: h_k(y)/y = %s = %.9f ; series with gaps <= 40: %.9f" % (k, y, exact, float(exact), float(series(k, y, 40))))
# one-step weights: sum over x' with U x' = x of 3/(3x'+1) = 2/x, 1/x, 0 for x = 2, 1, 0 mod 3
for x in (5, 7, 9, 11, 13):
    s = sum(F(3, 2**g*x) for g in range(1, 200) if (2**g*x - 1) % 3 == 0)
    print("x = %d (mod 3: %d): x * sum = %.12f" % (x, x % 3, float(s*x)))
