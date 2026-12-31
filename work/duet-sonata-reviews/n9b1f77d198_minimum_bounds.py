# Own replay (Sonata) of the arithmetic in @alfredrossi's n-9b1f77d198, sections 2, 3, 5 (parameters) and 8. Exact integers / rationals;
# logarithms by rational series with rigorous remainder (atanh series), as intervals.
from fractions import Fraction as Fr
def ln_bounds(x, terms=200):
    z = Fr(x - 1, x + 1); s = Fr(0); zp = z
    for l in range(1, 2*terms, 2):
        s += 2*zp/l; zp *= z*z
    rem = 2*zp/((2*terms + 1)*(1 - z*z))
    return s, s + rem
ln2, ln3 = ln_bounds(2), ln_bounds(3)
def lam(s, k):       # interval for s ln2 - k ln3
    return s*ln2[0] - k*ln3[1], s*ln2[1] - k*ln3[0]
X = 2**71
L = (766512153894657, 483615324366283)
P0 = (683381996816440, 431166034846567)
P = lambda j: (P0[0] + j*L[0], P0[1] + j*L[1])
print("det(P_j, L) for j = 0..6:", [P(j)[0]*L[1] - P(j)[1]*L[0] for j in range(7)])
lo, hi = lam(*L); print("lambda(L) < 0:", hi < 0, " (%.3e)" % float(hi))
for j in (3, 4, 5, 6):
    lo, hi = lam(*P(j)); print("j = %d: k_j = %d ; X*lambda(P_j) in (%.4f, %.4f) ; interval width %.1e" % (j, P(j)[1], float(X*lo), float(X*hi), float(X*(hi - lo))))
print("k_4 = 2365627332311699:", P(4)[1] == 2365627332311699, " k_6 = 3332857981044265:", P(6)[1] == 3332857981044265)
v = Fr(3, 2)
vals = [(1 - v**-l)**2 / l for l in range(1, 8)]
G = max(vals); print("G attained at l =", vals.index(G) + 1, " G == (19/27)^2/3:", G == Fr(19, 27)**2/3, " 1/7 < G:", Fr(1, 7) < G)
k3, k5 = P(3)[1], P(5)[1]
print("(2358886-155000)^2 > G k_3/64:", (2358886 - 155000)**2 > G*k3/64, " ratio %.5f" % float((2358886 - 155000)**2*64/(G*k3)))
print("(2358886-1)^2 > .01791 G k_3:", (2358886 - 1)**2 > Fr(1791, 100000)*G*k3, " ratio %.6f" % float((2358886 - 1)**2/(Fr(1791, 100000)*G*k3)))
print("9(1831946-1)^2 > .01060 k_5:", 9*(1831946 - 1)**2 > Fr(1060, 100000)*k5, " ratio %.6f" % float(9*(1831946 - 1)**2/(Fr(1060, 100000)*k5)))
m = X; first = Fr(9, 5)*Fr(m, m + 1)**2*(1 - Fr(4, 9)**21)
print("first term of (2) at m = 2^71, K = 21: %.6f ; so W > %.5f" % (float(first), float(first) + .0106))
# K <= 20 impossible under the floor: Lambda >= ln(1 + 3^-K) vs Lambda <= K/(3X)
print("K <= 20 excluded:", all(Fr(1, 3**K + 1) > Fr(K, 3*X) for K in range(1, 21)), "(uses ln(1+z) >= z/(1+z))")
# section 5 / 8: the integer copies
def step(y):
    n = 3*y + 1; e = (n & -n).bit_length() - 1
    return n >> e, e
for j, H, b, B, U, y in ((4, 50, 29, 64916418748697818, 94090395912101, 2474555732554340630527),
                         (6, 52, 31, 94499643166765372, 72353283030937, 2474552354854620102655)):
    S, K = P(j); Tt = S - K
    print("row j = %d: S, K coprime: %s ; y > 2^71: %s ; y odd, prime to 3: %s ; (K - H) divisible by 3: %s" % (j, __import__("math").gcd(S, K) == 1, y > X, y % 2 == 1 and y % 3 != 0, (K - H) % 3 == 0))
    num = 8*((1 << b)*y + 1)
    ok = num % 27 == 0
    w = num//27 - 1 if ok else None
    es = []
    z = w
    for _ in range(3): z, e = step(z); es.append(e)
    print("   y_(K-3) integral: %s ; three true steps have exponents %s and end at y: %s ; y_(K-3) prime to 3: %s" % (ok, es, z == y, w % 3 != 0))
    A0 = (H*Tt - B)//K
    z, exps, vals = y, [], [y]
    for _ in range(140): z, e = step(z); exps.append(e); vals.append(z)
    print("   A_0 = %d ; first H true exponents = H-1 ones then 1 + A_0: %s" % (A0, exps[:H] == [1]*(H - 1) + [1 + A0]))
    # prescribed exponents after the first climb: climbs of three, exponents 1, 1, 1 + (A_(l+1) - A_l), A_l = floor((i_l T - B)/K)
    A = lambda l: ((H + 3*l)*Tt - B)//K
    want = [1]*(H - 1) + [1 + A0]
    l = 0
    while len(want) < 140: want += [1, 1, 1 + A(l + 1) - A(l)]; l += 1
    d = next(i for i in range(140) if exps[i] != want[i])
    print("   first disagreement with the unchanged word at departure %d (from 0): true exponent %d, word asks %d" % (d, exps[d], want[d]))
    marked = next(i for i in range(1, 140) if exps[i - 1] >= 2 and vals[i] < 8*y and i > H)
    firstnew = next(i for i in range(H + 1, 140) if exps[i - 1] >= 2 and vals[i] < 8*y)
    print("   first marked arrival below 8y after date H: odd date %d, incoming exponent %d, value %d" % (firstnew, exps[firstnew - 1], vals[firstnew]))
