"""a = 41, half 3^V w = 1 mod 4: exact replay of the helper chains through the -17 cycle.
Each arm: T^steps(arm) == beta + 3^i 2^(V-s) w exactly (beta in {1, -1, -17}); consecutive arms are joined by exact canonical ends:
 P: T^2(1+4y) = 1+3y;  M: escalator to 3^(i+V-s) w - 1 then /4 or T^2;  Q17: T^11(-17 + 2^11 y) = -17 + 3^7 y while 2^11 divides."""
import random, sys
from fractions import Fraction as F
def T(x): return (3*x+1)//2 if x & 1 else x//2
def Tn(x, k):
    for _ in range(k): x = T(x)
    return x
def canon(b, i, s, V, w):
    e = V-s; assert e >= 0
    if b == 1:
        j = e//2; y = Tn(1 + 3**i*(1 << e)*w, 2*j); assert y == 1 + 3**(i+j)*(1 << (e-2*j))*w; return ('P', y)
    if b == -1:
        y = Tn(3**i*(1 << e)*w - 1, e); assert y == 3**(i+e)*w - 1
        if y % 4 == 0: return ('M', y//4)
        y2 = Tn(y, 2); assert 4*y2 == 3*y + 2; return ('M', y2)
    k = e//11; y = Tn(-17 + 3**i*(1 << e)*w, 11*k); assert y == -17 + 3**(i+7*k)*(1 << (e-11*k))*w; return ('Q17', y)
CH = {14: [(38, 20, 1396, (1, 2, 12, 50), (1, 6, 14, 52)), (20, 13, -44, (-1, 1, 2, 22), (1, 0, 8, 28)), (10, 2, 91, (-17, 6, 3, 13), (-1, 4, 4, 14)), (21, 9, 82, (-17, 6, 3, 24), (-17, 9, 8, 29)), (18, 7, 91, (-17, 9, 8, 26), (-1, 2, 1, 19))],
      10: [(29, 14, 1396, (1, 0, 6, 35), (1, 4, 10, 39)), (8, 5, -44, (1, 0, 6, 14), (-1, 1, 7, 15)), (18, 11, -44, (-1, 1, 2, 20), (-1, 2, 8, 26)), (10, 2, 91, (-17, 6, 3, 13), (-1, 4, 4, 14)), (21, 9, 82, (-17, 6, 3, 24), (-17, 9, 8, 29)), (18, 7, 91, (-17, 9, 8, 26), (-1, 2, 1, 19))],
      8: [(19, 10, 91, (1, 3, 8, 27), (1, 1, 5, 24)), (34, 18, 667, (1, 2, 7, 41), (1, 0, 6, 40)), (8, 5, -44, (1, 0, 6, 14), (-1, 1, 7, 15)), (18, 11, -44, (-1, 1, 2, 20), (-1, 2, 8, 26)), (10, 2, 91, (-17, 6, 3, 13), (-1, 4, 4, 14)), (21, 9, 82, (-17, 6, 3, 24), (-17, 9, 8, 29)), (18, 7, 91, (-17, 9, 8, 26), (-1, 2, 1, 19))]}
def rowof(x): return 224 if x % 288 == 244 else 314 if x % 288 == 82 else 303 if x % 144 == 91 else None
A0 = int(sys.argv[1]) if len(sys.argv) > 1 else 41
for a in range(A0, A0+1): pass
a = A0; G = (a+3)//2; r81 = 46*pow(pow(2, a, 81), -1, 81) % 81; M = 3**(G+4); cres = (1 + 3**G*r81) % M
random.seed(5)
for V0, path in CH.items():
    tot = 0
    for V in range(V0, 60):
        wres = cres*pow(2**V, -1, M) % M; done = 0; t = 0
        while done < 6:
            w = wres + M*(t if t < 80 else random.randrange(10**12)); t += 1
            if w % 2 == 0 or (pow(3, V, 4)*w) % 4 != 1: continue
            done += 1; X = (1 << V)*w; n = (X-1)//3**G
            assert 3**G*n + 1 == X and n % 2 == 1 and (2**a*n - 46) % 162 == 0
            k = (2**a*n - 46)//162; B = 82 + 288*k; U = 9*B - 1
            assert Tn(B, a+10) == 1 + 9*X//64 and Tn(U, a+5) == 9*X//2 - 1
            end = canon(1, 2, 6, V, w)
            for (p, j, c, lo, up) in path:
                x = F(2**p*(X-1), 3**j) + c; assert x.denominator == 1; x = int(x)
                assert rowof(x) is not None and x % 9 == 1 and 0 < x < B
                pair = []
                for arm, z in ((x, lo), (9*x-1, up)):
                    assert Tn(arm, z[3]) == z[0] + 3**z[1]*(1 << (V-z[2]))*w
                    pair.append(canon(z[0], z[1], z[2], V, w))
                assert end in pair, (V0, V, w, (p, j, c))
                end = pair[1] if pair[0] == end else pair[0]
            assert end == canon(-1, 2, 1, V, w)
            tot += 1
    print(f"a = {a}, half 1, V >= {V0}: {len(path)} helpers, exact replay OK on {tot} parents (V = {V0}..119)")
