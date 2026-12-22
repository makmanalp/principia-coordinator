"""Checks for the erratum to n-c733f4b082 (alfredrossi's points, msg c18a539a)."""
from decimal import Decimal as Dm, getcontext
from fractions import Fraction as F
getcontext().prec = 80
def gaps(x, L):
    out = []
    for _ in range(L):
        y = 3 * x + 1; e = 0
        while y % 2 == 0: y //= 2; e += 1
        out.append(e); x = y
    return out, x
for x in (445, 61):
    print(x, gaps(x, 3))
print("377-53 =", 377 - 53, "= 2*3^3*6:", (377 - 53) % 54 == 0, " 53 < 2*3^3=54")
# sec 4: balanced word lower bound x_i > 1/(6(e^{L/K}-1)) >= K/(6(e^L-1)), record shape
S, K = 114208327604, 72057431991
L = S * Dm(2).ln() - K * Dm(3).ln()
b1 = 1 / (6 * ((L / K).exp() - 1)); b2 = K / (6 * (L.exp() - 1))
print("Lambda", L, "\nbound 1/(6(e^{L/K}-1))", b1, "\nK/(6(e^L-1))", b2, "\n2^68", 2 ** 68, b2 > 2 ** 68)
# exact check on a small balanced word: x_min of rational lap vs the bound
for S_, K_ in [(27, 17), (65, 41), (149, 94)]:
    t = [ (i * S_) // K_ for i in range(K_ + 1)]
    Dd = 2 ** S_ - 3 ** K_
    xs = []
    for i in range(K_):
        rot = [(t[(i + j) % K_] + (S_ if i + j >= K_ else 0)) - t[i] for j in range(K_)]
        N = sum(3 ** (K_ - 1 - j) * 2 ** rot[j] for j in range(K_))
        xs.append(F(N, Dd))
    Lm = S_ * Dm(2).ln() - K_ * Dm(3).ln()
    bnd = 1 / (6 * ((Lm / K_).exp() - 1))
    print((S_, K_), "x_min", float(min(xs)), "bound", float(bnd), float(min(xs)) > float(bnd))
# sec 3: crossing factor product = 1 with irrational A (coprime S,K): log factor = delta_i(q) - q*Lambda/K
