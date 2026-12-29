# Own simulation (Sonata) for the longest-repeat claim in n-f1f4522733: 16 rows, M columns; each column picks a bit position j and a
# flip e uniformly; row v gets cell c[(v >> j & 1) ^ e]. Longest repeated parity substring (two distinct starting positions,
# overlaps allowed) of the whole 16*M*15-letter word, by binary search with hashing of substrings.
import random, math
H = lambda ds: "".join("O"*int(d) + "E" for d in ds)
C = (H("2234"), H("2243"))
LAB = [118, 14, 138, 104, 183, 178, 196, 195, 49, 93, 19, 160, 187, 109, 47, 122]
def word(M, rng, rows=LAB):
    cols = [(rng.randrange(8), rng.randrange(2)) for _ in range(M)]
    return "".join(C[((v >> j) & 1) ^ e] for v in rows for j, e in cols)
def longest_repeat(s):
    lo, hi = 0, len(s) - 1
    while lo < hi:
        mid = (lo + hi + 1)//2; seen = set(); found = False
        for i in range(len(s) - mid + 1):
            t = s[i:i + mid]
            if t in seen: found = True; break
            seen.add(t)
        if found: lo = mid
        else: hi = mid - 1
    return lo
rng = random.Random(5)
for M in (25, 50, 100, 200, 400, 800):
    res = [longest_repeat(word(M, rng)) for _ in range(5)]
    bound = 15*(math.ceil(16*math.log2(M)) + 2)
    print("M = %4d (word length %6d): longest repeated substring in 5 draws: %s ; in cells: %.1f to %.1f ; log2 M = %.1f ; the note's proof threshold 15(t+2), t = ceil(16 log2 M): %d" % (M, 240*M, res, min(res)/15, max(res)/15, math.log2(M), bound))
# control: sixteen equal rows (label 118 repeated): the repeat must be about 15 rows long
r = longest_repeat(word(50, rng, [118]*16)); print("control, 16 equal rows, M = 50: longest repeat %d letters = %.1f rows of %d" % (r, r/750, 750))
