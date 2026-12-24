# Burn-phase statistics (own code, Sonata): fraction of steps n < t1 where the offset is odd (parities of T^n x and
# T^n (x+d) differ), and the variance of the level e = (odd count of x+d) - (odd count of x) at time t1, over t1/2.
import random, math, sys
LAM = math.log2(2/math.sqrt(3))
b = int(sys.argv[1]); S = int(sys.argv[2])
fam = {"odd": lambda r: r.getrandbits(b-1) | (1 << (b-1)) | 1, "pow2": lambda r: 1 << (b-1), "ones": lambda r: (1 << b) - 1,
       "p2plus1": lambda r: (1 << (b-1)) + 1, "third": lambda r: ((1 << (b + b % 2)) - 1)//3,
       "even_rand": lambda r: (r.getrandbits(b-1) | (1 << (b-1))) & ~1}
t1 = int(b/LAM); B = t1 + b + 200
print("b=%d t1=%d samples=%d   prediction for random odd: odd-fraction 0.5, var ratio 1; for 2^b: %.3f, %.3f" % (b, t1, S, (1-LAM)/2, 1-LAM))
for name, f in fam.items():
    rnd = random.Random(99); occ = 0; s2 = 0; s1 = 0
    for _ in range(S):
        x = rnd.getrandbits(B); y = (x + f(rnd)) % (1 << B); e = 0
        for n in range(t1):
            px = x & 1; py = y & 1
            if px != py: occ += 1; e += (py - px)
            x = (3*x+1) >> 1 if px else x >> 1
            y = (3*y+1) >> 1 if py else y >> 1
        s1 += e; s2 += e*e
    print("  %-9s odd-offset fraction %.4f   mean level %+.2f   Var(level)/(t1/2) %.3f" % (name, occ/(S*t1), s1/S, (s2/S - (s1/S)**2)/(t1/2)), flush=True)
