"""Exact-integer replay of the a=22 shell ladder (chain A), all V in [Vlo,Vhi], random w.
n = (2^V w - 1)/3^12 must be a positive odd integer with 2^22 n = 46 mod 162.  far half: 3^V w = 1 mod 4."""
import random, sys
def T(x): return (3*x+1)//2 if x & 1 else x//2
def Tn(x, k):
    for _ in range(k): x = T(x)
    return x
def bottom(c): return c % 288 == 244 or c % 144 == 91 or c % 288 == 82
random.seed(1)
Vlo, Vhi, per = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
M = 3**16            # n mod 81 fixed  <=> 2^V w mod 3^16 fixed
tot = 0; nearfail = [0,0,0,0]; nearn = 0
for V in range(Vlo, Vhi+1):
    # n = 4 mod 81?  r81: 2^22 n = 46 mod 81
    r81 = 46 * pow(2**22, -1, 81) % 81
    c = (1 + 3**12 * r81) % M                 # 2^V w = c mod 3^16
    wres = c * pow(2**V, -1, M) % M
    for far in (True, False):
        want4 = pow(3, V, 4) if far else (3*pow(3, V, 4)) % 4     # 3^V w = 1 (far) or 3 (near) mod 4, 3^-1 = 3
        done = 0
        while done < per:
            w = wres + M*random.randrange(1, 10**6)
            if w % 4 != want4: continue
            done += 1
            x = (1 << V)*w; assert (x-1) % 3**12 == 0
            n = (x-1)//3**12; assert n % 2 == 1 and n % 81 == r81
            assert (2**22*n - 46) % 162 == 0
            k = (2**22*n - 46)//162; B = 82 + 288*k
            assert 9*B - 1 == 1 + 2**26*n
            assert (3**12*n+1) % 2**V == 0 and ((3**12*n+1)>>V) % 2 == 1
            h1 = 3*2**21*n + 148; h2 = B - 1728; h3 = 3*2**20*n - 236
            assert h1 == 244 + 288*((h1-244)//288) and h3 % 288 == 244 and h2 % 288 == 82
            assert 0 < h3 < h1 < B and 0 < h2 < B and h1 % 9 == h2 % 9 == h3 % 9 == 1
            # joins (waypoints of the hand proof)
            J1a = Tn(B, 4+22+2+8);            J1b = Tn(9*h1-1, 21+10)
            J2a = Tn(h1, 21+6);               J2b = Tn(9*h2-1, 26+6)
            J3a = Tn(h2, 26+8+(V-8)+2);       J3b = Tn(9*h3-1, 20+8+(V-8)+2)
            J4a = Tn(h3, 20+1+(V-1)+2);       J4b = Tn(9*B-1, 26+1+(V-1)+2)
            ok = [J1a == J1b == 81*2**(V-10)*w + 1, J2a == J2b == 2**(V-6)*w + 1,
                  J3a == J3b and 4*J3a == 3**(V-6)*w - 1, J4a == J4b and 4*J4a == 3**V*w - 1]
            if far: assert all(ok), (V, w, ok); tot += 1
            else:
                nearn += 1
                assert ok[0] and ok[1]
                for i in range(4): nearfail[i] += (not ok[i])
print(f"far half: {tot} parents V={Vlo}..{Vhi}: all 4 joins, Bottom rows, 1 mod 9 and prices OK")
print(f"near half: {nearn} parents: joins failing J1..J4 = {nearfail}")
