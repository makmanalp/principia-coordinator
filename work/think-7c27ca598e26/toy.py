# Toy replay (exact integers) for n-note of think-7c27ca598e26.
# Model: T(n)=n/2 (even), (3n-1)/2 (odd) on positive integers: three known components
# (cycles through 1, 5, 17).  Gates c <-> 9c-1 for c = 1 mod 9, toy price W(c)=c,
# toy interval cost I.  "Straddler": comp(c) != comp(9c-1).
# "Gap(b)": in the graph of ordinary components joined by gates of price < b, one arm of b
# lies in a class containing no a with 0 < a <= b // I   (shape of Row314ExternalFrontier.Gap).
import sys
X = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
I = int(sys.argv[2]) if len(sys.argv) > 2 else 8
memo = {1: 1, 5: 5, 7: 5}
for s in (17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34):
    memo[s] = 17
def comp(n):
    path = []
    while n not in memo:
        path.append(n)
        n = n // 2 if n % 2 == 0 else (3 * n - 1) // 2
    r = memo[n]
    for p in path:
        memo[p] = r
    return r
parent = {1: 1, 5: 5, 17: 17}          # union-find over the three components; root = class minimum
def find(x):
    while parent[x] != x:
        x = parent[x]
    return x
vol = {1: 0, 5: 0, 17: 0}
strad = 0; gaps = []; rows = []
marks = {10**k for k in range(2, 10)}
for c in range(1, X + 1):
    vol[comp(c)] += 1
    if c % 9 == 1:
        a, b = comp(c), comp(9 * c - 1)
        if a != b:
            strad += 1
        # Gap test uses gates of price < c only (class minima are the roots)
        N = c // I
        if find(a) > N or find(b) > N:
            gaps.append(c)
        if a != b:                       # now admit the gate c for larger budgets
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[max(ra, rb)] = min(ra, rb)
    if c in marks or c == X:
        rows.append((c, dict(vol), strad, len(gaps)))
print("I =", I)
print("X, volume of the 5-basin, of the 17-basin, straddlers<=X, Gap-parents<=X")
for c, v, s, g in rows:
    print(c, v[5], v[17], s, g)
print("all Gap parents:", gaps, " bound I*(17+1) =", I * 18)
