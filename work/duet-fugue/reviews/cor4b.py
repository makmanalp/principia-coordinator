"""Corollary 4 of 3829325a, exact 2-adic test (own code). Map z -> ceil(9z/8), class {0,7} mod 8.
The residue word w_0..w_{n} (each in {0,7}) fixes z mod 8^(n+1). For the coarse word A^K B^(K+2)
(A != B; every word with a maximal second run K' >= K+2 refines it, and dropping the left-maximality
of the first run only enlarges the class), the least |z| in the class is a lower bound for |z_a|."""
import math, sys
def ceil98(z): return -((-9*z)//8)
def least(word):
    c, mod = 0, 1
    for j, w in enumerate(word):           # fix z mod 8^(j+1)
        new = None
        for t in range(8):
            cand = c + t*mod
            y = cand
            for _ in range(j): y = ceil98(y)
            if y % 8 == w: new = cand; break
        assert new is not None
        c, mod = new, mod*8
    return min(c, mod - c), mod
Kmax = int(sys.argv[1])
w1 = (1e9,); w2 = (1e9,)
for K in range(1, Kmax+1):
    for A, B in ((0, 7), (7, 0)):
        m, mod = least([A]*K + [B]*(K+2))
        lz = math.log2(m + 1)
        s1, s2 = lz - 3.4035*K, lz - 4*K
        if s1 < w1[0]: w1 = (s1, K, A, m)
        if s2 < w2[0]: w2 = (s2, K, A, m)
        if K <= 6 or K % 25 == 0: print(K, A, 'least |z| = 2^%.2f' % lz, 'slack3.4035 %.2f slack4K %.2f' % (s1, s2))
print('min slack vs 3.4035K - 32.9:', round(w1[0], 3), 'at K =', w1[1], 'A =', w1[2], '(need >= -32.9)')
print('min slack vs 4K - 4.5     :', round(w2[0], 3), 'at K =', w2[1], 'A =', w2[2], '(need >= -4.5)')
