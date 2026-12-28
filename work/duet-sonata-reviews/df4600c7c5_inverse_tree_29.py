# Own replay (Sonata) of the recursion (29) described in M. Hart's n-df4600c7c5 ("A separate inverse-tree implication").
# Edges e = 1..14 from an odd unit: y -> (2^e y - 1)/3; cost c_e = max(1/4, e - 1.58); weight w_1 = 6/5, w_e = sqrt(3 / 2^e) otherwise;
# v_e = floor(10^7 w_e 2^(-c_e/5)). H_0(a) = [3 does not divide a] mod 729; 32 rounds of
#   H_{i+1}(a) = min over z in {a, a + 729, a + 1458} of sum over e with 2^e z = 1 mod 3 of v_e H_i((2^e z - 1)/3 mod 729).
# Hand value: v_1 = floor(10^7 * 1.2 * 2^(-0.05)) = floor(12 * 965936.3289...) = 11591235 (2^-0.05 = 0.9659363289...).
from decimal import Decimal, getcontext
getcontext().prec = 60
two = Decimal(2)
def v(e):
    c = max(Decimal("0.25"), Decimal(e) - Decimal("1.58"))
    w = Decimal("1.2") if e == 1 else (Decimal(3) / two**e).sqrt()
    x = Decimal(10)**7 * w * two**(-c/5)
    assert abs(x - x.to_integral_value()) > Decimal("1e-20")
    return int(x)
V = {e: v(e) for e in range(1, 15)}
print("v_e:", V)
assert V[1] == 11591235
H = [1 if a % 3 else 0 for a in range(729)]
for _ in range(32):
    new = []
    for a in range(729):
        best = None
        for z in (a, a + 729, a + 1458):
            s = 0
            for e in range(1, 15):
                if (2**e * z) % 3 == 1: s += V[e] * H[((2**e * z - 1)//3) % 729]
            best = s if best is None else min(best, s)
        new.append(best)
    H = new
units = [a for a in range(729) if a % 3]
m = min(H[a] for a in units); arg = [a for a in units if H[a] == m]
print("min over units of H_32 / 10^224 =", Decimal(m) / Decimal(10)**224, "attained at", arg, "(note: 1.0104817461398006..., uniquely at 565)")
