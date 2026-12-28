# Own replay (Sonata) of the finite numbers in F. Franz's n-55c7feadee. Exact rationals for j <= 3, floats (mpmath-free, fsum) for j = 4.
# T(2x) = x, T(2x+1) = 3x+2. f(x) = 0 at even x, 1/(3x+1)^2 at odd x. L = 2^j, b = ceil(L/j), k = 50 b j.
# W_t(x) = prod_{i<t} (1 - 2 f(T^i x)/b), H_t = sum_{x<=2^L} W_t(x)/x, e_t = H_t^{-1} sum W_t(x) f(T^t x)/x, mean = (1/k) sum_{t<k} e_t.
# Hand value: j = 1: L = 2, b = 2, starts 1..4. t = 0: H_0 = 25/12, f(1) = 1/16, f(3) = 1/100, e_0 = (1/16 + 1/300)/(25/12) = 79/2500.
import math, sys
from fractions import Fraction as Fr
def T(x): return x//2 if x % 2 == 0 else 3*(x//2) + 2
def run(j, exact):
    L = 2**j; b = -(-L//j); k = 50*b*j
    xs = list(range(1, 2**L + 1)); cur = xs[:]
    one = Fr(1) if exact else 1.0
    W = [one/x for x in xs]                       # W_t(x)/x
    tot = Fr(0) if exact else 0.0; first = None
    for t in range(k):
        fs = [(Fr(1, (3*y + 1)**2) if exact else 1.0/(3*y + 1)**2) if y & 1 else 0 for y in cur]
        H = sum(W) if exact else math.fsum(W)
        num = sum(w*f for w, f in zip(W, fs)) if exact else math.fsum(w*f for w, f in zip(W, fs))
        e = num/H
        if first is None: first = e
        tot += e
        W = [w*(1 - 2*f/b) for w, f in zip(W, fs)]; cur = [T(y) for y in cur]
        if exact and t % 20 == 19:                # keep exact rationals from exploding: stop being exact is not allowed, so just continue
            pass
    Hk = sum(W) if exact else math.fsum(W)
    return L, b, k, first, tot/k, Hk
for j in (1, 2):
    L, b, k, first, mean, Hk = run(j, True)
    print("j=%d L=%d b=%d k=%d: e_0 = %s ; mean = %.8f (exact rational) ; H_k = %.6f ; 3/L = %.4f" % (j, L, b, k, first, float(mean), float(Hk), 3/L), flush=True)
for j in (3, 4):
    L, b, k, first, mean, Hk = run(j, False)
    print("j=%d L=%d b=%d k=%d: e_0 = %.8f ; mean = %.8f (floating point) ; H_k = %.6f ; 3/L = %.4f" % (j, L, b, k, first, mean, Hk, 3/L), flush=True)
# constants
print("(1 - 1/(32 b))^(5 b) <= 32/37 for b = 2..200:", all((1 - Fr(1, 32*b))**(5*b) <= Fr(32, 37) for b in range(2, 201)), "; (32/37)^10 < 1/4:", Fr(32, 37)**10 < Fr(1, 4))
lap = Fr(1, 706**2) + Fr(1, 1060**2) + Fr(29, 188)**2
print("planted lap cost = %.7f < 3/125: %s ; d at 265 with output 470 = %s ; 1 - 100/484 = %s" % (float(lap), lap < Fr(3, 125), 1 - Fr(3*265, 2*470), 1 - Fr(100, 484)))
jmin = next(j for j in range(1, 2000) if Fr(13, 25)**j/235 > Fr(3, 2**j)); print("(13/25)^j / 235 > 3 / 2^j from j =", jmin)
rho = (1 + 3**.5)/(2*2**.5); print("rho = %.6f ; 600 rho^L + 15 (121/192)^j at j = 4..8:" % rho, ["%.3g" % (600*rho**(2**j) + 15*(121/192)**j) for j in range(4, 9)])
