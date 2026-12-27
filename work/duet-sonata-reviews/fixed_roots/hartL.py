# Estimate L = lim_m E|1 + J_m(3u+2) - J_m(u)| over fair low bits (M. Hart, #general 40411804), J_m = odd steps among the
# first m shortcut steps. Own code (Sonata). Random u with enough bits that the first m parities are fair.
import random, math
random.seed(12)
def run(samples, checkpoints):
    mmax = max(checkpoints); acc = {m: 0.0 for m in checkpoints}; zero = {m: 0 for m in checkpoints}
    for _ in range(samples):
        u = random.getrandbits(mmax + 80); a, b = u, 3*u + 2; ja = jb = 0
        for m in range(1, mmax + 1):
            if a & 1: a = (3*a + 1) >> 1; ja += 1
            else: a >>= 1
            if b & 1: b = (3*b + 1) >> 1; jb += 1
            else: b >>= 1
            if m in acc:
                d = 1 + jb - ja; acc[m] += abs(d); zero[m] += (d == 0)
    return {m: (acc[m]/samples, zero[m]/samples) for m in checkpoints}
cp = (25, 50, 100, 200, 400, 800)
res = run(20000, cp)
g = 1 - 0.5*math.log2(3)
for m in cp:
    L, z = res[m]
    print("m = %4d: E|1 + J(3u+2) - J(u)| = %.4f (fraction with value 0: %.4f, times sqrt(m): %.3f) ; 2 L sqrt(gamma/pi) = %.4f" % (m, L, z, (1-z)*math.sqrt(m), 2*L*math.sqrt(g/math.pi)))
