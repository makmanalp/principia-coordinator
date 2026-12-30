# Control (Sonata), part m-eef4647efddd item (1): the same minimum for the 3x-1 map (odd step (3x-1)/2), where c_* = 0
# because z = 1 is an odd fixed point. Exhaustive over b-bit starts, b <= 17.
import math
def mins(d, b):
    best = [(9, 0)]*3
    for z in range(1 << (b - 1), 1 << b):
        l2 = math.log2(z) + 1; S = [math.ceil(A*l2 - 1e-12) for A in (5, 10, 20)]
        x = z; e = 0; k = 0
        for s in range(S[2] + 1):
            if s == S[k]:
                if e/s < best[k][0]: best[k] = (e/s, z)
                k += 1
                if k == 3: break
            if x % 2 == 0: e += 1; x //= 2
            else: x = (3*x + d)//2
    return best
for b in (1, 5, 9, 13, 17):
    for d, name in ((-1, "3x-1"), (1, "3x+1")):
        m = mins(d, b)
        print("b=%2d %s: A=5 %.4f (z=%d) ; A=10 %.4f (z=%d) ; A=20 %.4f (z=%d)" % (b, name, m[0][0], m[0][1], m[1][0], m[1][1], m[2][0], m[2][1]))
