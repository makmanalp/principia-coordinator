# Own replay (Sonata) of the §6 checks of A. Rossi's n-d617422db2. stdlib, exact.
import math
from math import comb
beta = math.log2(3)
sigma = 2 - 2*math.log2(2 + 3**.5)*(1/beta - .5)
print("sigma = %.8f (note: 1.50247515) ; 1/3 - sigma/5 = %.5f ; log2(1 + v) - (2 + log2(v)/2) = %.2e for v = (2 + sqrt 3)^2" % (sigma, 1/3 - sigma/5, math.log2(1 + (2 + 3**.5)**2) - 2 - math.log2((2 + 3**.5)**2)/2))
# ---- check 1: pairs (U, V) mod 2^b with at least ceil(b/beta) odd decisions among the first b shortcut steps of U + jV + E_j, every j < 2^b
def odd_decisions(x, steps):
    w = 0
    for _ in range(steps):
        if x & 1: w += 1; x = (3*x + 1)//2
        else: x //= 2
    return w
# hand value: three steps from 7: 7 -> 11 -> 17 -> 26, three odd decisions; from 4: 4 -> 2 -> 1 -> 2, one odd decision (the third).
assert odd_decisions(7, 3) == 3 and odd_decisions(4, 3) == 1
total = 0; per = []
for b in range(3, 9):
    M = 2**b; need = math.ceil(b/beta)
    good = [odd_decisions(x, b) >= need for x in range(M)]        # depends only on x mod 2^b
    for name, E in (("0", lambda j: 0), ("2^(b-1) C(j,2)", lambda j: 2**(b - 1)*comb(j, 2)), ("2^(b-2) C(j+1,3)", lambda j: 2**(b - 2)*comb(j + 1, 3))):
        cnt = sum(1 for U in range(M) for V in range(M) if all(good[(U + j*V + E(j)) % M] for j in range(M)))
        total += cnt; per.append(cnt)
print("retained pairs over the 18 lists:", total, "(note: 445) ; by list:", per)
# ---- check 2: six starts U + jV + C(j,2), 1 <= U, V <= 1024
def advances(y, n):
    """shortcut step counts h_0..h_n to the odd part and the next n odd inputs, with those inputs"""
    h = 0
    while y % 2 == 0: y //= 2; h += 1
    hs, xs = [h], [y]
    for _ in range(n):
        y = 3*y + 1
        while y % 2 == 0: y //= 2; h += 1
        hs.append(h); xs.append(y)
    return hs, xs
# hand value: y = 12: odd part 3 after 2 halvings; 3 -> 5 (10/2, one step) -> 1 (16/16, four steps): h = 2, 3, 7.
assert advances(12, 2) == ([2, 3, 7], [3, 5, 1])
classes = {}; arrays = 0
for U in range(1, 1025):
    for V in range(1, 1025):
        cols = [advances(U + j*V + comb(j, 2), 3) for j in range(6)]
        if all(c[0][3] < 8 for c in cols):
            arrays += 1; classes.setdefault((U % 256, V % 256), []).append((U, V, cols))
pairs = matched = slopes = 0
for key, lst in classes.items():
    U0, V0, c0 = lst[0]
    for U1, V1, c1 in lst[1:]:
        pairs += 1
        ok = all(c0[j][0] == c1[j][0] for j in range(6))
        ok = ok and all((c1[j][1][k] << c1[j][0][k]) - (c0[j][1][k] << c0[j][0][k]) == 3**k * ((U1 - U0) + j*(V1 - V0)) for j in range(6) for k in range(4))
        matched += ok; slopes += ok and V1 != V0
print("arrays:", arrays, "(note: 62,048) ; pairs compared with the first in the class:", pairs, "; matching exponents and the tripling rule:", matched, "(note: 58,170) ; of these with different slopes:", slopes, "(note: 46,536)")
