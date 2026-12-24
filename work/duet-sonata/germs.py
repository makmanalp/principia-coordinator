# Sanity check for the reduction "all affine pairs follow from integer shifts" (own code, Sonata).
# 2-adic integers are held mod 2^B; T is exact on the low bits for n steps if we keep B-n >= 200 bits.
# Merge test: T^n(x) == T^n(h(x)) mod 2^(B-n) at n = K (then the affine germs agree on a 200-bit cylinder).
import random
B, K, S = 1000, 800, 1500
MOD = 1 << B
inv3 = pow(3, -1, MOD); inv9 = pow(9, -1, MOD)
def T(x): return (3*x+1) >> 1 if x & 1 else x >> 1
def orbit_merge(x, y):
    # returns first n <= K with T^n x == T^n y mod 2^(B-n), else None
    for n in range(K+1):
        m = (1 << (B-n)) - 1
        if (x & m) == (y & m): return n
        x = T(x) & ((1 << (B-n-1)) - 1); y = T(y) & ((1 << (B-n-1)) - 1)
    return None
maps = {
 "x+1":      lambda x: (x+1) % MOD,
 "3x":       lambda x: (3*x) % MOD,
 "3x+1":     lambda x: (3*x+1) % MOD,
 "x+1/3":    lambda x: (x+inv3) % MOD,
 "9x+2/9":   lambda x: (9*x+2*inv9) % MOD,
 "(x-1)/3":  lambda x: ((x-1)*inv3) % MOD,
}
rnd = random.Random(11)
xs = [rnd.getrandbits(B) for _ in range(S)]
for name, h in maps.items():
    ts = [orbit_merge(x, h(x)) for x in xs]
    done = [t for t in ts if t is not None]
    print("%-8s merged by n=%d: %.3f   by 100: %.3f  by 25: %.3f" % (name, K, len(done)/S, sum(t <= 100 for t in done)/S, sum(t <= 25 for t in done)/S))
