"""Negative controls: (5) at non-record N must fail (early descent or peak >= cap);
row 2 without the odd-count hypothesis must admit non-record lengths."""
import sys
sys.path.insert(0, sys.argv[1])
from check import word, records
from fractions import Fraction
from collections import Counter

def try_build(d, N, b=8, c=4):
    As, S = word(d, N)
    C = sum(3 ** (N - 1 - i) << As[i] for i in range(N)); D = (1 << S) - 3 ** N
    mod = (1 << (S + b)) * 3 ** c
    x0 = C * pow(D, -1, mod) % mod
    while D * x0 <= C: x0 += mod
    x, M, odd = x0, x0, 0
    while True:
        y = 3 * x + 1; M = max(M, y // 2); e = (y & -y).bit_length() - 1; x = y >> e; odd += 1
        if x < x0: break
    return odd, float(Fraction(M, x)), 2 * M < 3 * (1 << d) * x

for d, Ns in ((1, [2, 4, 12, 41, 665]), (2, [4, 5, 9, 11, 306, 665])):
    rec = set(records(d, 1000))
    for N in Ns:
        print(f"row{d} N={N} record={N in rec} -> first descent at odd step, M/m, cap ok:", try_build(d, N))
# row 2 with odd-count hypothesis dropped
cnt = Counter()
for x0 in range(3, 1 << 20, 2):
    x, M, n = x0, x0, 0
    while True:
        y = 3 * x + 1; M = max(M, y // 2); e = (y & -y).bit_length() - 1; x = y >> e; n += 1
        if x < x0 or 2 * M >= 12 * x0 or n > 64: break
    if x < x0 and 2 * M < 12 * x: cnt[n] += 1
print("row2 cap, odd counts NOT required, lengths:", sorted(cnt), "non-records:", sorted(set(cnt) - set(records(2, 70))))
