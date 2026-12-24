"""Small-train check of the integer visitor (7x-1)/8 on hosts (1^L 8)*, and the world control
(CONTROLS row 49): the 5x+1 itinerary of 7 and the 7x+1 itinerary of 3 are not in any family (1^L a)*.
python3 -I extra.py"""
from fractions import Fraction as F
def v2(n): return (n & -n).bit_length() - 1
def r_of(word):
    p, t, r = len(word), 0, 0
    for m, e in enumerate(word):
        r += 3 ** (p - 1 - m) * (1 << t); t += e
    return r, t
def orbit(q, n):
    xs, gs = [q], []
    for _ in range(n):
        m = 3 * q + 1; g = v2(m.numerator); q = m / (1 << g); xs.append(q); gs.append(g)
    return xs, gs
for L in range(1, 9):
    word = ([1] * L + [8]) * 5; r, t = r_of(word); x = F(r, (1 << t) - 3 ** len(word))
    xs, gx = orbit(x, len(word)); y = (7 * x - 1) / 8
    ok = y.numerator % 2 == 1 and gx == word
    ys, gy = orbit(y, len(word)) if ok else ([], [])
    rel = ok and all(any(8 * (ys[j] + 1) == 7 * (xs[j] + 1) for j in range(i, i + L)) for i in range(0, len(word), L + 1))
    print(f"L={L}: visitor odd {ok}; 8(y+1)=7(x+1) recurs in every train: {rel}; visitor word {''.join(map(str, gy[:2 * L + 8]))}")
for q, x0 in ((5, 7), (7, 3)):
    x, gaps = x0, []
    for _ in range(10000):
        n = q * x + 1; g = v2(n); x = n >> g; gaps.append(g)
    best = (0, 0, 0)
    for a in range(2, 12):
        i = 0
        while i < len(gaps):
            j, k = i, 0
            while True:
                l = j
                while l < len(gaps) and gaps[l] == 1: l += 1
                if l > j and l < len(gaps) and gaps[l] == a: j, k = l + 1, k + 1
                else: break
            best = max(best, (k, a, i)); i = max(j, i + 1)
    print(f"{q}x+1 from {x0}: longest stretch of the form (1^+ a)^k with constant a: k={best[0]} (a={best[1]}, at gap {best[2]})")
