# Own exact check (Sonata) of the constructions on p. 2 of supplement E: whenever D_5(W) = D_s(V) with (s, V) != (5, W) and
# (s = 1 or p <= 0), p = J(W) - J(V), the stated start y is a positive integer below m whose orbit reaches T^t X.
# m = 8^q u - 5, X = 9^q u - 5 = T^(3q) m, W = the next t decisions from X.
#   s = 1: y = 2^(2q+p) u - 1, 2q+p odd steps to z = 3^(2q+p) u - 1, then V. Claim 16 y < m.
#   s = 5, 7, 10 and p <= 0: follow the signed period backwards from -s through exactly 2q+p odd inverses, stopping on the last one;
#   if that takes L steps and ends at -b, then y = 2^L u - b reaches z = 3^(2q+p) u - s. Claim: 16 y < m if p <= -3 or (s = 10, p <= -2).
import itertools, random
def T(x): return x >> 1 if x % 2 == 0 else (3*x + 1) >> 1
def Tn(x, n):
    for _ in range(n): x = T(x)
    return x
def BD(word):
    J = B = 0
    for i, ch in enumerate(word):
        if ch == "O": B = 3*B + (1 << i); J += 1
    return J, B
def signed_back(s, k):
    # magnitudes: forward rule U(z) = z/2 (even), (3z-1)/2 (odd); the period is 5 -> 7 -> 10 -> 5. Go backwards from s inside the
    # period through exactly k odd inverses, stopping right after the k-th; return (L, b).
    prev = {7: 5, 10: 7, 5: 10}; z = s; L = 0; odd = 0
    while odd < k:
        z = prev[z]; L += 1; odd += z & 1
    return L, z
rng = random.Random(3); tested = 0; bad = 0; bad16 = 0; counts = {}
for q in (8, 11, 14):
    for t in range(1, min(q - 4, 9) + 1):
        words = ["".join(w) for w in itertools.product("OE", repeat=t)]
        table = {}
        for V in words:
            v, B = BD(V)
            for s in (1, 5, 7, 10): table.setdefault(B - s*3**v, []).append((s, V, v))
        for W in words:
            j, BW = BD(W)
            # u with X = 9^q u - 5 following W: solve step by step modulo 2^t
            u0 = 0
            for i in range(t):
                X0 = 9**q * u0 - 5
                want = 1 if W[i] == "O" else 0
                if Tn(X0, i) % 2 != want: u0 += 1 << i
            for (s, V, v) in table.get(BW - 5*3**j, []):
                if (s, V) == (5, W): continue
                p = j - v
                if not (s == 1 or p <= 0): continue
                for _ in range(2):
                    u = u0 + (rng.randrange(1, 2**20) << t)
                    m = 8**q * u - 5; X = 9**q * u - 5
                    assert Tn(m, 3*q) == X and all((Tn(X, i) % 2 == 1) == (W[i] == "O") for i in range(t))
                    if s == 1: y = 2**(2*q + p) * u - 1; steps = 2*q + p + t; need16 = True
                    else:
                        L, b = signed_back(s, 2*q + p); y = 2**L * u - b; steps = L + t; need16 = (p <= -3) or (s == 10 and p <= -2)
                    ok = 0 < y < m and Tn(y, steps) == Tn(X, t) and Tn(y, steps - t) == 3**(2*q + p) * u - s
                    tested += 1; bad += not ok; counts[s] = counts.get(s, 0) + 1
                    if need16 and not 16*y < m: bad16 += 1
print("constructions tested: %d (by s: %s) ; failures of 0 < y < m or of reaching z and then T^t X: %d ; failures of 16 y < m where it is claimed: %d" % (tested, sorted(counts.items()), bad, bad16))
print("p = 0 starts: s = 5, 7, 10 give", [("2^%d u - %d" % signed_back(s, 2*5)) for s in (5, 7, 10)], "at q = 5 (claimed m = 2^15 u - 5, m - 2, 2^14 u - 5)")
