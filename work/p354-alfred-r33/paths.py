"""Pandoro354: height-list count in part 33 section 3, exhaustively on Sturmian windows.
Count lists (h_0..h_n) in {0,1,2}^{n+1} with h_{t+1} <= h_t + b_t - 1, for every window of n consecutive
template gaps b_t = floor((t+1)S/K) - floor(tS/K), all reduced S/K in (1.5, 1.586], K <= KMAX, n <= NMAX."""
from math import gcd
KMAX, NMAX = 160, 40
R = 3 ** 0.709
U, V = 2.753, 4.304
def count(bs: list[int]) -> int:
    v = [1, 1, 1]
    for b in bs:
        v = [sum(v[hp:]) if b == 1 else sum(v[max(0, hp - 1):]) for hp in range(3)]
        # b=1: h' <= h  -> sum over h >= h'; b=2: h' <= h+1 -> sum over h >= h'-1
    return sum(v)
worst, worst2, nwin, bad, bad2 = 0.0, 0.0, 0, 0, 0
seen: set[tuple[int, ...]] = set()
for K in range(2, KMAX + 1):
    for S in range(K * 3 // 2, K * 1586 // 1000 + 1):
        if gcd(S, K) != 1 or not (1.5 < S / K <= 1.586):
            continue
        b = [((i + 1) * S) // K - (i * S) // K for i in range(K)]
        for n in range(1, NMAX + 1):
            for i in range(K):
                w = tuple(b[(i + t) % K] for t in range(n))
                if w in seen:
                    continue
                seen.add(w)
                nwin += 1
                c = count(list(w))
                r1 = c / (9 * R ** n)
                worst = max(worst, r1)
                if c > 9 * R ** n:
                    bad += 1
                # finer bound 2.31(2+f)U^{n-f}(V/U^2)^k, k = number of '12' blocks
                f = 1 if w[-1] == 1 else 0
                ones = sum(1 for x in w if x == 1)
                k = ones - f
                fb = 2.31 * (2 + f) * U ** (n - f) * (V / U**2) ** k
                worst2 = max(worst2, c / fb)
                if c > fb * (1 + 1e-12):
                    bad2 += 1
                if ones < 0.414 * n - 1:
                    print("density violation", S, K, w)
print(f"distinct windows {nwin}; count > 9R^n: {bad}; max count/(9R^n) = {worst:.4f}")
print(f"finer bound violations {bad2}; max count/finer = {worst2:.4f}")
# broken input: drop the isolated-ones restriction (allow '11') -> growth must exceed R
w = [1, 1] * 10
print("negative control: word (11)^10 count", count(w), "vs 9R^20", round(9 * R**20), "(b=1 runs not Sturmian here)")
w = [2] * 30
print("negative control: all-2 word n=30 count", count(w), "vs 9R^30", round(9 * R**30))
