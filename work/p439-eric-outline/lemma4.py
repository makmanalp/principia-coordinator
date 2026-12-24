"""Lemma 4 (Chebyshev-type psi bound) and the descent census of Theorem B; float checks with
generous margins (numerical evidence only; the paper argument is checked by hand)."""
import math
from fractions import Fraction as Fr
X = 10 ** 6
# h(t) on [0,30)
def h(t: Fr) -> int:
    return math.floor(t) - math.floor(t / 2) - math.floor(t / 3) - math.floor(t / 5) + math.floor(t / 30)
ones = sorted({j for j in range(30) if h(Fr(j)) == 1})
# h is constant on [j, j+1) for integer j? h only jumps at integers.
print("h >= 0 on 0..59:", all(h(Fr(j)) >= 0 for j in range(60)), " h period 30:", all(h(Fr(j)) == h(Fr(j + 30)) for j in range(60)))
print("h=1 at j in", ones, "matches stated:", ones == [1,2,3,4,5,7,8,9,11,13,14,17,19,23,29])
sieve = bytearray([1]) * (X + 1); sieve[0:2] = b"\x00\x00"
for i in range(2, int(X ** 0.5) + 1):
    if sieve[i]: sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
lam = [0.0] * (X + 1)
for p in range(2, X + 1):
    if sieve[p]:
        q = p
        while q <= X:
            lam[q] = math.log(p); q *= p
c = 7/15*math.log(2) + 3/10*math.log(3) + 1/6*math.log(5)
E = lambda x: 5 * (math.log(x)/math.log(6) + 1) * (math.log(x)/2 + math.log(2) + 1)
psi = 0.0; worst62 = -1e9; worst_ratio = 0.0; worst_at = 0; fail28 = []
for n in range(1, X + 1):
    psi += lam[n]
    if n >= 2:
        worst62 = max(worst62, psi - (1.2 * c * n + E(n)))
    if psi / n > worst_ratio: worst_ratio, worst_at = psi / n, n
    if n >= 16384 and psi >= 1.12 * n: fail28.append(n)
    if n == 16384: print("psi(16384)/16384 =", round(psi / n, 5))
print(f"max over 2<=x<=1e6 of psi(x) - ((6/5)c x + E(x)) = {worst62:.2f} (must be < 0)")
print(f"max psi(n)/n for n<=1e6: {worst_ratio:.5f} at n={worst_at};  failures of psi<28/25 n on [16384,1e6]: {len(fail28)}")
# Stirling-type bound |log floor(y)! - (y log y - y)| <= log(y+1)+1 on a grid
bad = 0
for k in range(1, 200001):
    y = k / 37
    m = math.floor(y)
    lf = math.lgamma(m + 1)
    Fy = y * math.log(y) - y
    if abs(lf - Fy) > math.log(y + 1) + 1 - 1e-9: bad += 1
print("Stirling-type bound violations on grid y=k/37<=5405:", bad)
# descent census for sigma(x)=(3x+1)/2^v
def sig(x):
    x = 3 * x + 1
    while x % 2 == 0: x //= 2
    return x
mx = (0, 0)
for x0 in range(3, 32, 2):
    x, s = x0, 0
    while True:
        x = sig(x); s += 1
        if x < x0: break
    mx = max(mx, (s, x0))
print("descent census odd 3..31: all descend; longest", mx)
