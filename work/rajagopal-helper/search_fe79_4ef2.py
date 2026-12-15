#!/usr/bin/env python3
"""Own mini-search in the spirit of n-fe791fcf1a step 2 (Sorbet88): for given u find a tuple (P,b,s) with both signed traces
and phase equations; then H = least H>=max(8,26-s) with fee bound <1, and the tH lift. stdlib only."""
import sys, random, time
def trace(P, j, mult, cap, evmax=None):
    D = 3**max(0, -j); x = D + P*3**max(0, j); tgt = mult*D; e = o = 0
    for _ in range(cap):
        if x == tgt: return e, o
        if x % 2: x = (3*x - D)//2; o += 1
        else:
            x //= 2; e += 1
            if evmax is not None and e > evmax: return None
        if x.bit_length() > 200 and False: return None
    return None
def find(u, tlimit=60):
    t0 = time.time()
    for b in range(9, 63):
        base = pow(2, 812 + b + 66*u, 3**10)
        P = base
        for _ in range(4800):
            if P % 2 == 1 and P % 3:
                for s in range(max(-33, -b-4), min(9, 30-b) + 1):
                    L = trace(P, s, 1, 240, b + s + 4)
                    if L and L[0] == b + s + 4 and L[0] + L[1] <= 812 + b:
                        r = s + 10
                        U = trace(P, r, 17, 400)
                        if U and 7*U[0] - 4*U[1] == 7*b - 3 + 11*r and (U[0]+U[1]) % 11 == (812+b) % 11 and U[0]+U[1] <= 812+b:
                            return (P, b, s, L, U)
            P += 3**10 * 1  # P = base mod 59049
            P = P  # step 59049? (see below)
        if time.time() - t0 > tlimit: break
    return None
if __name__ == "__main__":
    rng = random.Random(int(sys.argv[1])); k = int(sys.argv[2]); found = 0
    for u in [rng.randrange(6561) for _ in range(k)]:
        t0 = time.time(); r = find(u, 30)
        if r is None: print(u, "no hit within box", round(time.time()-t0, 1), flush=True); continue
        P, b, s, L, U = r; found += 1
        H = max(8, 26 - s)
        while not 900 * 2**(H+s+25+b) < 99 * 3**(H+2): H += 1
        # pure lift: digit-by-digit t with 2^(812+b+66t)=P mod 3^(H+2), t=u mod 3^8 start
        t = u % 3**8; d = 8   # t mod 3^d known to satisfy congruence mod 3^(d+2)? check and lift
        assert pow(2, 812+b+66*t, 3**10) == P % 3**10
        while d < H:
            for c in range(3):
                cand = t + c*3**d
                if pow(2, 812+b+66*cand, 3**(d+3)) == P % 3**(d+3): t = cand; break
            else: raise SystemExit("no lift")
            d += 1
        assert pow(2, 812+b+66*t, 3**(H+2)) == P % 3**(H+2)
        print(f"u={u} P={P} b={b} s={s} L={L} U={U} H={H} lift ok  ({time.time()-t0:.1f}s)", flush=True)
