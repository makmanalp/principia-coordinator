"""3x+5 replay of the slope census: T5(x) = (3x+5)/2 (odd), x/2 (even); C5(v) = 2^67 v - 85 (the -85 = 5*(-17) cycle).
Neighbours: preimages 2y and (2y-5)/3 (when y = 1 mod 3). Same slopes, same theta. Inputs with 3 | v and 5 not dividing v
(so C5(v) is not a multiple of 5 and the map is NOT conjugate to 3x+1 there)."""
import random, sys
from fractions import Fraction
THETA = Fraction(1184256, 2**27)
def T5(x): return x // 2 if x % 2 == 0 else (3 * x + 5) // 2
def census5(v, L, theta=THETA):
    Cv = 2**67 * v - 85
    z, a = [Cv], [0]
    for _ in range(L):
        x = z[-1]; z.append(T5(x)); a.append(a[-1] + x % 2)
    bad = 0
    for i in range(L + 1):
        skip = z[i - 1] if i > 0 else None
        stack = [(z[i], 0, 0)]
        while stack:
            y, j, b = stack.pop()
            s = Fraction(2**j * 3**a[i], 2**i * 3**b)
            if j and s < theta: bad += 1
            if j == L or s * Fraction(2**(L - j), 3**(L - j)) > theta: continue
            preds = [(2 * y, 0)]
            if y % 3 == 1: preds.append(((2 * y - 5) // 3, 1))
            for q, odd in preds:
                if j == 0 and q == skip: continue
                stack.append((q, j + 1, b + odd))
    return bad
if __name__ == "__main__":
    L, trials = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(9); nb = 0
    for _ in range(trials):
        u = rng.getrandbits(4 * L + 40) | 1
        while u % 3 == 0 or u % 5 == 0: u += 2
        v = 3**rng.randrange(1, 7) * u
        nb += census5(v, L) > 0
    print(f"3x+5 L={L} trials={trials} classes_with_small_contact={nb}")
    # broken input: theta x 300 must fire
    print("broken (theta*300) fires:", census5(3 * (2**200 + 7), 20, THETA * 300) > 0)
