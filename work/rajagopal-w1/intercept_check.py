"""Pandoro101: exact checks of rajagopal b629db58 (b) intercept bound and (a) tail of l.
(b) cleared intercept of an affine arm x = A*X + b under shortcut T, cleared by 2^j:
    T^j(x) = (3^{o_j} A X + b_j)/2^j, b_{j+1} = 3 b_j + 2^j (odd step) or b_j (even step).
Claim: from b_0 = -m, |b_j| <= (m+1)3^j - 2^j, and max_{k<=M} 2^{M-k}|b_k| <= (m+1)3^M.
"""
import sys
def check_b(mmax=20, jmax=16):
    worst = []
    for m in range(0, mmax+1):
        for b0 in (-m, m):
            reach = {b0}
            best_cleared = {}  # M -> max over k<=M of 2^{M-k}|b_k|
            maxabs = [abs(b0)]
            layers = [reach]
            for j in range(jmax):
                nxt = set()
                for b in reach:
                    nxt.add(b); nxt.add(3*b + 2**j)
                reach = nxt; layers.append(reach)
                maxabs.append(max(abs(b) for b in reach))
            for j, mx in enumerate(maxabs):
                bound = (m+1)*3**j - 2**j
                assert mx <= bound, (m, b0, j, mx, bound)
                if b0 == m: assert mx == bound, ("sharp at +m", m, j, mx, bound)
            for M in range(jmax+1):
                c = max(2**(M-k)*maxabs[k] for k in range(M+1))
                assert c <= (m+1)*3**M - 2**M, (m, b0, M, c)
                if b0 == -m and m in (1, 17) and M == jmax:
                    worst.append((m, b0, M, c, (m+1)*3**M, maxabs[M], (m-1)*3**M + 2**M))
    return worst
w = check_b()
print("(b) all words, m<=20, b0=+-m, j,M<=16: |b_j|<=(m+1)3^j-2^j and cleared<= (m+1)3^M-2^M  OK; sharp at b0=+m")
for t in w: print("  m=%d b0=%d M=%d cleared_max=%d bound=%d max|b_M|=%d  (m-1)3^M+2^M=%d" % t)

# (a) toy tail of l = v2(G(w)) for G = L*E'(w)*A + A'(w) style: S = r^2, Q = 1, i = 0..3
# E(w) = (S(4w+i) - j)/4 with j = S(i) mod 4; E'(w) = 2(4w+i); A = 1 so G = L*E', v2(L)=3.
def v2(n):
    if n == 0: return 10**9
    c = 0
    while n % 2 == 0: n //= 2; c += 1
    return c
K = 20
for i in range(4):
    tot = 0; tail = {}
    for w in range(1, 2**K):
        l = 3 + v2(2*(4*w+i))
        tot += 1 + l
    print("(a) toy S=r^2, i=%d: mean(1+l) over w<2^%d = %.4f" % (i, K, tot/(2**K-1)))
