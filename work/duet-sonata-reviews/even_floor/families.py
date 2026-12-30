# Own check (Sonata), part m-eef4647efddd item (1): structured starts up to 2^40 that are 2-adically close to -1, -5, -17:
# z = 2^j u + r, r in {-1, -5, -17}, 24 <= j <= 38, odd and even u up to min(2^(40-j), 512). Least e_s/s at s = ceil(A log2(2z)).
import math
def ratios(z):
    l2 = math.log2(z) + 1; S = [math.ceil(A*l2 - 1e-12) for A in (5, 10, 20)]
    x = z; e = 0; out = []; k = 0
    for s in range(S[2] + 1):
        if s == S[k]:
            out.append(e/s); k += 1
            if k == 3: break
        if x % 2 == 0: e += 1; x //= 2
        else: x = (3*x + 1)//2
    return out
for r in (-1, -5, -17):
    best = [(9, 0)]*3; n = 0
    for j in range(24, 39):
        for u in range(1, min(1 << (40 - j), 512) + 1):
            z = (u << j) + r; n += 1
            for a, q in enumerate(ratios(z)):
                if q < best[a][0]: best[a] = (q, z)
    print("z = 2^j u %+d: %d starts ; least ratios A=5: %.4f (z=%d, %d bits) ; A=10: %.4f (z=%d) ; A=20: %.4f (z=%d)" % (r, n, best[0][0], best[0][1], best[0][1].bit_length(), best[1][0], best[1][1], best[2][0], best[2][1]))
# the pure families
for name, f in (("2^k - 1", lambda k: (1 << k) - 1), ("(2^k - 5 mod 2^k class) 2^k - 5", lambda k: (1 << k) - 5), ("2^k - 17", lambda k: (1 << k) - 17)):
    print(name + ": " + " ; ".join("k=%d: %.3f %.3f %.3f" % ((k,) + tuple(ratios(f(k)))) for k in (20, 30, 40, 60, 100)))
