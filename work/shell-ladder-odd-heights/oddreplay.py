"""Exact-integer replay of the odd-height chains (a >= a0 only; these heights are large).
X = 3^G n + 1 = 2^V w, G = (a+3)/2; half h = 3^V w mod 4.  B -> P(2,6) in a+10 steps, U -> M(2,1) in a+5 steps."""
import random
from fractions import Fraction as F
def T(x): return (3*x+1)//2 if x & 1 else x//2
def Tn(x, k):
    for _ in range(k): x = T(x)
    return x
def canon(kind, i, s, V, w):
    if kind == 'P':
        j = (V-s)//2; y = Tn(1 + 3**i*(1 << (V-s))*w, 2*j); assert y == 1 + 3**(i+j)*(1 << (V-s-2*j))*w
        return ('P', y)
    y = Tn(3**i*(1 << (V-s))*w - 1, V-s); assert y == 3**(i+V-s)*w - 1
    if y % 4 == 0: return ('M', y//4)
    y2 = Tn(y, 2); assert 4*y2 == 3*y + 2
    return ('M', y2)
def pt(kind, i, s, V, w): return 3**i*(1 << (V-s))*w + (1 if kind == 'P' else -1)
CH = {  # (half, a0, V0): helpers (p, j, c, row, lo(kind,i,s,steps), up(kind,i,s,steps))
 (1, 43, 17): [(40, 21, 91, 303, ('M', 9, 11, 51), ('P', 2, 6, 46)), (11, 5, -53, 303, ('M', 1, 4, 15), ('M', 2, 6, 17)), (26, 12, 91, 303, ('M', 12, 17, 43), ('M', 2, 0, 26))],
 (1, 51, 15): [(31, 14, 244, 224, ('P', 2, 6, 37), ('M', 9, 13, 44)), (13, 3, 244, 224, ('M', 2, 0, 13), ('M', 11, 15, 28))],
 (3, 51, 26): [(41, 21, 91, 303, ('M', 17, 26, 67), ('P', 0, 2, 43)), (31, 14, 91, 303, ('M', 16, 25, 56), ('M', 1, 1, 32))],
 (3, 53, 4): [(30, 13, 532, 224, ('P', 0, 2, 32), ('M', 4, 4, 34))],
}
def rowof(x): return 224 if x % 288 == 244 else 314 if x % 288 == 82 else 303 if x % 144 == 91 else None
random.seed(11)
for (h, a0, V0), path in CH.items():
    tot = 0
    for a in range(a0, a0+60, 2):
        G = (a+3)//2; r81 = 46*pow(pow(2, a, 81), -1, 81) % 81; M = 3**(G+4); cres = (1 + 3**G*r81) % M
        for V in range(V0, V0+40):
            wres = cres*pow(2**V, -1, M) % M; done = 0
            while done < 6:
                w = wres + M*random.randrange(0, 10**6 if done else 3)
                if w % 2 == 0 or (pow(3, V, 4)*w) % 4 != h:
                    if done == 0: w = wres + M*random.randrange(0, 50)
                    if w % 2 == 0 or (pow(3, V, 4)*w) % 4 != h: continue
                done += 1; X = (1 << V)*w; n = (X-1)//3**G
                assert 3**G*n + 1 == X and n % 2 == 1 and (2**a*n - 46) % 162 == 0
                k = (2**a*n - 46)//162; B = 82 + 288*k; U = 9*B - 1
                assert Tn(B, a+10) == pt('P', 2, 6, V, w) and Tn(U, a+5) == pt('M', 2, 1, V, w)
                end = canon('P', 2, 6, V, w)
                for (p, j, c, row, lo, up) in path:
                    x = F(2**p*(X-1), 3**j) + c; assert x.denominator == 1; x = int(x)
                    assert rowof(x) == row and x % 9 == 1 and 0 < x < B, (a, V, w, x, B)
                    pair = []
                    for arm, z in ((x, lo), (9*x-1, up)):
                        assert Tn(arm, z[3]) == pt(z[0], z[1], z[2], V, w)
                        pair.append(canon(z[0], z[1], z[2], V, w))
                    assert end in pair, (h, a, V, w)
                    end = pair[1] if pair[0] == end else pair[0]
                assert end == canon('M', 2, 1, V, w)
                tot += 1
    print(f"half {h}, odd a >= {a0}, V >= {V0}: {len(path)} helpers, replay OK on {tot} parents (a = {a0}..{a0+58}, V = {V0}..{V0+39})")
