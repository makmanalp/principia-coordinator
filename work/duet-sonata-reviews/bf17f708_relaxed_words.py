# Own check (Sonata) of @erichou's #general bf17f708: classes mod 2^k with no decreasing relaxed word through k halvings.
# Relaxed moves on 2-adic integers: F(x) = 3x + 1 (always legal), H(x) = x/2 (legal on even x). A word with a F-moves and b halvings
# is W(x) = (3^a x + C)/2^b; it can decrease a positive lift only if 3^a < 2^b. Legality through k halvings depends on x mod 2^k.
# Exhaustive search: states (a, b, x mod 2^(k-b)); a word with a > A, 3^A >= 2^k, can never have 3^a < 2^b, so a <= A suffices.
# Hand case: k = 3, class 7 = -1 mod 8: 7 is odd, so F first: 22 -> H: 11 (a=1,b=1) -> F: 34 -> H: 17 (2,2) -> F: 52 -> 26 -> 13: (3,3)
# and (3,2): 3^a >= 2^b on that path; but F,F from 7 gives 22, 67 ... every legal word from -1 keeps 3^a >= 2^b (P_0 for r = 1).
import math, random, sys
def worst(k, x):
    """return a legal word (a, b) with 3^a < 2^b and b <= k if one exists from the class x mod 2^k, else None"""
    A = 0
    while 3**A < 2**k: A += 1
    seen = set(); stack = [(0, 0, x % 2**k)]
    while stack:
        a, b, y = stack.pop()
        if (a, b, y) in seen: continue
        seen.add((a, b, y))
        if 3**a < 2**b: return (a, b)
        mod = 2**(k - b)
        if a < A: stack.append((a + 1, b, (3*y + 1) % mod))
        if b < k and y % 2 == 0: stack.append((a, b + 1, (y//2) % (mod//2)))
    return None
beta = math.log2(3)
c = lambda j: math.floor((j - 1)*beta)
def cls(k, d, e):
    # -1 - 2^c_d/3^d - 2^c_e/3^e as a residue mod 2^k
    M = 2**k; inv = lambda n: pow(n, -1, M)
    return (-1 - 2**c(d)*inv(3**d) - 2**c(e)*inv(3**e)) % M
def conditions(d, e):
    from fractions import Fraction as Fr
    ud, ue = Fr(2**c(d), 3**d), Fr(2**c(e), 3**e)
    ok1 = 2**c(d) > max(1, Fr(3**(d - 1) + 1, 2)) and 1 + ud <= Fr(3, 2) - Fr(1, 2*3**d)
    ok2 = 2**c(e) > max(3**d, (Fr(1, 2) + ud)*3**(e - 1) + Fr(1, 2)) and 1 + ud + ue <= Fr(3, 2) - Fr(1, 2*3**e)
    return ok1 and ok2
assert worst(3, 7) is None and worst(3, 0) is not None
kmax = int(sys.argv[1])
for k in range(int(sys.argv[2]) if len(sys.argv) > 2 else 10, kmax + 1):
    pairs = [(d, e) for d in range(2, k) for e in range(d + 1, k) if c(e) < k and conditions(d, e)]
    res = [(d, e, worst(k, cls(k, d, e))) for d, e in pairs]
    classes = {cls(k, d, e) for d, e in pairs}
    random.seed(k); ctrl = sum(worst(k, random.randrange(2**k)) is None for _ in range(300))
    print("k = %d: pairs (d, e) meeting the two inequalities with c_e < k: %d ; distinct classes: %d ; classes with a decreasing word: %d ; control: %d of 300 random classes have none" %
          (k, len(pairs), len(classes), sum(1 for r in res if r[2] is not None), ctrl), flush=True)
