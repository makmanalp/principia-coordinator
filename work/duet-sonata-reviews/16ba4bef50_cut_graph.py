# Own replay (Sonata) of the checks in F. Franz's n-16ba4bef50. Literal paths, stdlib.
# Ordinary arrows F(x) = x/2 (even), 3x + w (odd) on 1..N, each path ended on first exit or repetition; c_y = number of starts whose
# path visits y (once per path), zero outside the box. D = T^(2r)([1, N]) for the unrestricted shortcut T. For odd 1 < m <= N,
# z = 3m + w and L_m = (c_m + c_{2z} - c_z)_+.
# Hand case N = 16 (w = +1): paths 3 -> 10 -> 5 -> 16 -> 8 -> 4 -> 2 -> 1 -> 4 (repeat). c_5: starts 5, 10, 3, 6, 12, 13 -> also 13 -> 40 exits
# at once, so not 13: starts 5, 10, 3, 6, 12 give c_5 = 5. z = 16: c_16 = 1 (16) + 5 = 6, 2z = 32 is outside. L_5 = (5 + 0 - 6)_+ = 0.
import sys
def run(r, w):
    N = 4**r
    F = lambda x: x//2 if x % 2 == 0 else 3*x + w
    T = lambda x: x//2 if x % 2 == 0 else (3*x + w)//2
    c = [0]*(N + 1)
    for s in range(1, N + 1):
        x = s; seen = set()
        while 1 <= x <= N and x not in seen:
            seen.add(x); c[x] += 1; x = F(x)
    D = set()
    for s in range(1, N + 1):
        x = s
        for _ in range(2*r): x = T(x)
        D.add(x)
    cc = lambda y: c[y] if y <= N else 0
    full = kept = omitted = total = interior = 0; elig = 0
    for m in range(3, N + 1, 2):
        z = 3*m + w; L = max(0, c[m] + cc(2*z) - cc(z))
        total += L*L; full = max(full, L)
        if z <= N: interior += L*L
        if m in D: kept = max(kept, L); elig += 1
        else: omitted += L*L
    return N, c, len(D), elig, kept, full, omitted, total, interior
if __name__ == "__main__":
    N, c, *_ = run(2, 1)
    assert c[5] == 5 and c[16] == 6
    for r, w in ((3, 1), (9, 1), (9, -1)):
        N, c, d, elig, kept, full, om, tot, inter = run(r, w)
        print("N = %d, sign %+d: |D| = %d, odd labels m > 1 in D and in the box = %d, retained maximum = %d, full maximum = %d, omitted square = %d of %d, interior square = %d ; d^3 <= 16 (1 + sqrt 3)^(4r): %s"
              % (N, w, d, elig, kept, full, om, tot, inter, d**3 <= 16*(1 + 3**.5)**(4*r)), flush=True)
