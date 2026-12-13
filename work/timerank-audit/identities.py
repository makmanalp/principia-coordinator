"""Affine identities of n-587ae2061b (own code, Pandoro49)."""
import sys; sys.path.insert(0,'.')
from core import adv, phi, T
# k>=8 lift on W = 256+384t
Wc, Ws = 256, 384
yc, ys = (1024*Wc-64)//3, 1024*Ws//3
assert (1024*Wc-64) % 3 == 0 and (1024*Ws) % 3 == 0
assert yc % 64 == 0 and (yc//64) % 2 == 1 and ys % 128 == 0      # v2(y)=6 for all t -> Phi(y)=0
A = adv(yc, ys, 11); assert (A[0], A[1], A[2]) == (Wc//2, Ws//2, 1) and A[3] > 2
B = adv(9*yc+2, 9*ys, 17); C = adv(Wc-1, Ws, 7)
assert (B[0], B[1]) == (C[0], C[1]) == (3**7*Wc//128-1, 3**7*Ws//128) and B[2] == 6 and C[2] == 7 and min(B[3], C[3]) > 2
print('lift: T^11 y = W/2 (1 odd); T^17(9y+2) = T^7(W-1) = 3^7 W/128 - 1 (6 vs 7 odd); v2(y)=6')
# x=32q+8 copy, q odd: T^6 S(32q+8) = T S(q), equal odd counts
L = adv(40, 64, 6); L1 = adv(1, 2, 1); U = adv(9*40+2, 9*64, 6); U1 = adv(11, 18, 1)
assert (L[:2], U[:2]) == (L1[:2], U1[:2]) and L[2] == L1[2] and U[2] == U1[2]
print('copy 32q+8 -> q: odd counts', L[2], U[2], 'vs', L1[2], U1[2], '; time saved 5')
# neighbour lemma (= WalletBottomFork.adjacent): T^2(W-1)=T^2(3W-1) for W=3 mod 4, T^2(3W-1)=T^2(9W-1) for W=1 mod 4
a = adv(2, 4, 2); b = adv(8, 12, 2); assert a[:2] == b[:2] and a[2]-b[2] == 1
c = adv(2, 12, 2); d = adv(8, 36, 2); assert c[:2] == d[:2] and c[2]-d[2] == 1
print('neighbour merges ok (lower member one extra odd step, equal clocks 2)')
# layer reduction: S(2^j v) ~ (v, 3^{b+1} v) for j=2b+1, (v, 3^{b+2} v + 2) for j=2b  (v odd), pointwise
import random
random.seed(1)
def meets(a, b):
    sa=set(); n=a
    for _ in range(3000): sa.add(n); n=T(n)
    n=b
    for _ in range(3000):
        if n in sa: return n
        n=T(n)
for j in range(0, 12):
    for _ in range(50):
        v = random.getrandbits(40) | 1; x = v << j; bb = j//2
        tgt = 3**(bb+1)*v if j % 2 else 3**(bb+2)*v+2
        # exact forced clocks: upper arm 9x+2 reaches tgt (or T(tgt) for odd j) by forced steps
        u = 9*x+2
        for _ in range(2*bb): u = T(u)
        if j % 2: assert T(T(u)) == T(tgt) and u == 2*3**(bb+2)*v+2
        else: assert u == tgt
print('layer reduction S(2^j v) checked j=0..11')
