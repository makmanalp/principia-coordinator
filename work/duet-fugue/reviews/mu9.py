"""Theorem 3(a) of 3829325a: least |mu| != 0 with 9^l mu = +-1 mod 8^(l+2). Own code.
mu = +-9^(-l) mod M, M = 2^(3l+6); least |mu| = min(r, M-r) with r = 9^(-l) mod M.
r is carried at full precision 2^(3L+6) and reduced only for reading."""
import sys, math, random
L = int(sys.argv[1])
N = 3*L + 6
FULL = (1 << N) - 1
inv9 = pow(9, -1, 1 << N)
r = 1
w1 = (1e9, None); w3 = (1e9, None); vals = []
for l in range(1, L+1):
    r = (r * inv9) & FULL
    M = 1 << (3*l + 6)
    rl = r & (M - 1)
    m = min(rl, M - rl)
    e1 = math.log2(m) - l
    e3 = math.log2(m) - (3*l + 6)
    vals.append(e3)
    if e1 < w1[0]: w1 = (e1, l, m)
    if e3 < w3[0]: w3 = (e3, l)
for l in random.Random(1).sample(range(1, L+1), 20):      # spot checks by direct pow
    M = 1 << (3*l + 6); rr = pow(9, -l, M); m = min(rr, M - rr)
    assert (pow(9, l, M) * m) % M in (1, M - 1) and abs((math.log2(m) - (3*l+6)) - vals[l-1]) < 1e-9
print('L', L, '| min log2|mu| - l =', round(w1[0], 5), 'at l =', w1[1], 'mu =', w1[2])
print('min log2(|mu|/8^(l+2)) =', round(w3[0], 3), 'at l =', w3[1], '| mean', round(sum(vals)/L, 3), '(uniform: -2.443)')
