# Own checks (Sonata) for the referee of Anton's n-ac6db6c973 (part m-3d02c84d1c3f).
# Maps: "c" 3x+1 shortcut; "m" 3x-1 shortcut; "u" ceil(3x/2) (every step multiplies by 3/2 and adds 0 or 1/2).
import math, random
from fractions import Fraction as Fr
def step(x, kind):
    if kind == "u": return (3*x + (x & 1))//2, 1
    if x % 2 == 0: return x//2, 0
    return ((3*x + 1)//2 if kind == "c" else (3*x - 1)//2), 1
def v(n, p):
    n = abs(n); k = 0
    while n and n % p == 0: n //= p; k += 1
    return k
def c(y): return 0.0 if y == 0 else math.log2(abs(y)) - v(y, 2) - math.log2(3)*v(y, 3)
def blocks(a, cuts, kind):
    """returns xs at cuts, (ell_i, h_i, A_i), J at cuts, min site."""
    x = a; J = 0; out = []; xs = [a]; Js = [0]; lo = a; t = 0
    for T in cuts:
        x0, J0, t0 = x, J, t
        while t < T:
            x, o = step(x, kind); J += o; t += 1; lo = min(lo, x)
        out.append((T - t0, J - J0, x * 2**(T - t0) - 3**(J - J0) * x0)); xs.append(x); Js.append(J)
    return xs, out, Js, lo
rng = random.Random(11)
# (a) identity (1), the bound 0 <= A <= 3^l - 2^l (sign reversed for 3x-1), and the size of the corrections
for kind, name in (("c", "3x+1"), ("u", "ceil(3x/2)"), ("m", "3x-1")):
    n = 0; ok1 = ok2 = True; worst = 0.0
    for _ in range(4000):
        L = rng.randrange(20, 200); a = rng.getrandbits(L) | (1 << (L - 1)); k = rng.randrange(1, 5)
        cuts = sorted(rng.sample(range(1, 3*L), k)); xs, bl, Js, lo = blocks(a, cuts, kind)
        if lo < a**0.5: continue
        n += 1; tot = Fr(a); t = 0
        for i, (l, h, A) in enumerate(bl):
            M = Fr(2**t, 3**Js[i]); corr = M * Fr(A, 3**h); tot += corr; t += l
            ok2 = ok2 and ((0 <= A <= 3**l - 2**l) if kind != "m" else (-(3**l - 2**l) <= A <= 0))
            worst = max(worst, math.log2(abs(corr) + 1) / L if corr else 0.0)
        ok1 = ok1 and tot == Fr(2**cuts[-1], 3**Js[-1]) * xs[-1]
    print("(a) %-10s %d paths with all sites >= a^(1/2), N < 3L: identity (1) exact: %s ; bound on A_i: %s ; largest log2|M B|/L: %.3f (the start has 1)" % (name, n, ok1, ok2, worst))
# (b) the weak consequence of (2) with I = all blocks: slack = log2 a - log2(3) v3(a) + sum c(A_i) - N - v2(x_N)
for kind, name in (("c", "3x+1"), ("u", "ceil(3x/2)"), ("m", "3x-1")):
    for L in (10, 13, 16):
        for k in (2, 3):
            best = None
            for a in range(1 << (L - 1), 1 << L):
                xs, bl, Js, lo = blocks(a, [L*(i + 1) for i in range(k)], kind)
                if lo < a**0.5: continue
                s = math.log2(a) - math.log2(3)*v(a, 3) + sum(c(A) for _, _, A in bl) - k*L - v(xs[-1], 2)
                if best is None or s < best[0]: best = (s, a)
            if best: print("(b) %-10s L = %2d, k = %d: all L-bit starts staying >= a^(1/2): least slack %.2f (%.2f L) at a = %d" % (name, L, k, best[0], best[0]/L, best[1]))
# (c) the 3x-1 cycle 5 -> 7 -> 10: start fixed, N grows. Y_0 = 5, Y_i = M_(t_(i-1)) B_i.
for n in (4, 8, 16, 32):
    k = 3; l = 3*n; xs, bl, Js, lo = blocks(5, [l*(i + 1) for i in range(k)], "m")
    Y = []; t = 0
    for i, (ll, h, A) in enumerate(bl): Y.append(Fr(2**t, 3**Js[i]) * Fr(A, 3**h)); t += ll
    M = [Fr(2**(l*i), 3**Js[i]) for i in range(k + 1)]
    print("(c) cycle, blocks (OOE)^%d, k = 3, N = %d: A_i all equal to 5(2^l - 3^h): %s ; Y_i = 5(M_i - M_(i-1)): %s ; |Y_1|/|Y_0| = %.6f ; v2(U) = %d ; c(a) = %.2f ; c(A_1) = %.2f" % (
        n, k*l, all(A == 5*(2**l - 3**(2*n)) for _, _, A in bl), all(Y[i] == 5*(M[i + 1] - M[i]) for i in range(k)), float(abs(Y[0])/5), v((5 + sum(Y)).numerator, 2), c(5), c(bl[0][2])))
