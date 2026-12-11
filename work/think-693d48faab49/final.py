import sys
sys.path.insert(0, '.')
import importlib.util
def T(x): return x // 2 if x % 2 == 0 else (3 * x + 1) // 2
def it(x, n):
    for _ in range(n): x = T(x)
    return x
src = open('replay.py').read().split("def val")[0]
exec(src)
bad = 0; n1 = n2 = 0; worst = 0
for z in list(range(1, 3000)) + [3**50 + 1, 2**200 + 7, 10**30 + 9]:
    # Theorem A: C3 cylinder, all z
    C3 = 81 * 2**38 * z - 206; A2 = 81 * 2**34 * z - 44; A1 = 9 * 2**37 * z - 44; G = 9 * 2**39 * z - 53
    ok = (it(C3, 14) == it(A2, 10) and it(9*A2-1, 20) == it(9*A1-1, 23) and it(A1, 10) == it(G, 12)
          and it(9*G-1, 36) == it(9*C3-1, 35))
    ok = ok and C3 % 1152 == 946 and C3 == 82 + 288 * (9 * 2**33 * z - 1)
    ok = ok and A2 % 288 == 244 and A1 % 288 == 244 and G % 144 == 91
    ok = ok and all(W1(h) < W1(C3) for h in (A2, A1, G)) and W1(C3) == 16384000 * C3 and all(W1(h) == 81000 * h for h in (A2, A1, G))
    h = 9 * 2**33 * z - 1
    ok = ok and (46 + 162 * h) % 2**22 != 0 and (56 + 216 * h) % 2**61 != 0 and (3 * C3 - 278) % 4**11 != 0
    worst = max(worst, max(W1(x) for x in (A2, A1, G)) / W1(C3))
    n1 += 1; bad += not ok
    # Theorem B: two-helper bridge (deusalter), m = 8 mod 9
    m = 9 * z - 1
    B = 2**53 * m - 12; H1 = 9 * B + 64; H2 = 8 * B + 20
    ok = it(H1, 7) == it(B, 7) and it(9*H1-1, 22) == it(H2, 25) and it(9*H2-1, 56) == it(9*B-1, 53)
    ok = ok and B % 1152 == 244 and H1 % 288 == 244 and H2 % 288 == 244 and W1(H1) == 9 * W1(B) + 81000*64 and W1(H2) == 8 * W1(B) + 81000 * 20
    n2 += 1; bad += not ok
print("Theorem A instances", n1, "Theorem B instances", n2, "failures", bad, "max W1(helper)/W1(C3) %.6f" % worst)
