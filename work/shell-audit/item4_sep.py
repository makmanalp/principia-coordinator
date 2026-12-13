#!/usr/bin/env python3
"""Item 4: separation claim of n-7915b335f0 (Pandoro50's own code, from the prose).

Build x per the recipe: N=20+12t, a=5+4t, b=14+9t, 3^(9+5t) = -29 mod 2^D, t>=D,
v = -3^(-a) mod 2^D, ternary digits of x prescribed mod 3^J by CRT, v > 1000*2^(L+D)*3^b, L=N+D.
Enumerate all raw equations V = 2^A 3^k U + c, A,k>=0, c in {-1,0,1,2}, with U on one arm at
clock u<=L and V on the other arm at clock w<=L (both orderings).  Claimed: exactly the 21 hits
U low at u, V high at w, 0<=w<=u<=5, with c=2 at even w and c=1 at odd w; and the part-3 test of
n-bcc7a3e7d5 (count > k*i+delta+1) never fires on them.  Also check the shell payment applies.
usage: item4_sep.py D t_extra seed J  (t = least admissible t >= D, plus t_extra*2^(D-2))
"""
import sys, random, time

def T(n):
    return (3 * n + 1) // 2 if n & 1 else n // 2

def v2(n):
    return (n & -n).bit_length() - 1

def smooth23(q):
    """return (A,k) if q = 2^A 3^k with A,k>=0, else None."""
    if q <= 0:
        return None
    A = v2(q); q >>= A
    k = 0
    while q % 3 == 0:
        q //= 3; k += 1
    return (A, k) if q == 1 else None

def build(D, t_extra=0, seed=0, J=40):
    rnd = random.Random(seed)
    # least t >= 0 with 3^(9+5t) = -29 mod 2^D (search a full period 2^(D-2))
    per = 2**max(0, D - 2)
    t0 = next(t for t in range(per) if pow(3, 9 + 5 * t, 2**D) == (-29) % 2**D)
    t = t0
    while t < D:
        t += per
    t += t_extra * per
    N = 20 + 12 * t; a = 5 + 4 * t; b = 14 + 9 * t; L = N + D
    vD = (-pow(3, -a, 2**D)) % 2**D
    z = rnd.randrange(3**J)            # prescribed ternary digits of x
    # 2^N v = 32 + 11 z mod 11*3^J  <=> v = (32+11z) 2^-N mod 11*3^J
    M3 = 11 * 3**J
    vM = (32 + 11 * z) * pow(2, -N, M3) % M3
    # CRT v mod 2^D * M3
    mod = 2**D * M3
    v = (vD + 2**D * ((vM - vD) * pow(2**D, -1, M3) % M3)) % mod
    lo = 1000 * 2**(L + D) * 3**b
    v += mod * ((lo - v) // mod + 1 + rnd.randrange(1000))
    assert v % 2**D == vD and v % M3 == vM and v & 1 and v > lo
    assert (2**N * v - 32) % 11 == 0
    x = (2**N * v - 32) // 11
    assert x % 3**J == z and v2(11 * x + 32) == N
    return dict(D=D, t=t, N=N, a=a, b=b, L=L, v=v, x=x)

def arms(x, L):
    out = []
    for s in (x, 9 * x + 2):
        labs = []; odds = []; o = 0
        for h in range(L + 1):
            labs.append(s); odds.append(o)
            o += s & 1
            s = T(s)
        out.append((labs, odds))
    return out

def delta(c, A, k, U):
    if c == -1:
        return 0 if (A == 0 and k == 0 and U % 2 == 1) else 1
    if c == 0:
        return 0
    if c == 1:
        return 0 if A + 2 * k >= 1 else None   # excluded case
    if c == 2:
        return 0 if A + 2 * k >= 2 else None

def main():
    D = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    te = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    J = int(sys.argv[4]) if len(sys.argv) > 4 else 40
    ext = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    P = build(D, te, seed, J)
    x, N, L, a, b, v = P['x'], P['N'], P['L'], P['a'], P['b'], P['v']
    print(f"D={D} t={P['t']} N={N} L={L} a={a} b={b} bits(x)={x.bit_length()}", flush=True)
    # numerators at N
    A0 = arms(x, L + ext)
    assert 11 * A0[0][0][N] == 1 + 3**a * v and A0[0][1][N] == a
    assert 11 * A0[1][0][N] == -29 + 3**b * v and A0[1][1][N] == b - 2
    for arm in (0, 1):
        for h in range(N, L):
            assert A0[arm][0][h] % 2 == 0          # D more halvings
    # shell payment applies
    j = (N - 16) // 4
    assert 11 + 3 * j == b and pow(3, b, 256) * v % 256 == 29
    y = (9 * x - 2208) // 256
    ly = y; oy = 0
    for _ in range(8):
        oy += ly & 1; ly = T(ly)
    assert ly == A0[0][0][16] and A0[0][1][16] - oy == 2
    hy = 9 * y + 2; ohy = 0
    for _ in range(N):
        ohy += hy & 1; hy = T(hy)
    xs = 9 * x + 2; ox = 0
    for _ in range(N + 8):
        ox += xs & 1; xs = T(xs)
    assert hy == xs and ox - ohy == 2 and xs > 2 and ly > 2
    print("shell payment applies to this x: OK", flush=True)
    # enumeration
    t0 = time.time()
    hits = []
    for ua in (0, 1):
        va = 1 - ua
        Ulabs, Uodds = A0[ua]
        Vlabs, Vodds = A0[va]
        for u in range(L + ext + 1):
            U = Ulabs[u]
            for w in range(L + ext + 1):
                V = Vlabs[w]
                for c in (-1, 0, 1, 2):
                    q, r = divmod(V - c, U)
                    if r or q <= 0:
                        continue
                    Ak = smooth23(q)
                    if Ak:
                        hits.append((ua, u, w, c, Ak[0], Ak[1]))
    print(f"enumeration {time.time()-t0:.1f}s: {len(hits)} hits", flush=True)
    expect = set()
    for u in range(6):
        for w in range(u + 1):
            expect.add((0, u, w, 2 if w % 2 == 0 else 1))
    if ext:
        beyond = [h for h in hits if max(h[1], h[2]) > L]
        print(f"probe beyond L (clocks up to L+{ext}): {len(beyond)} hits with a clock > L; first few:", sorted(beyond, key=lambda h: max(h[1], h[2]))[:6])
        for ua, u, w, c, A, k in sorted(beyond, key=lambda h: max(h[1], h[2]))[:6]:
            U = A0[ua][0][u]; dl = delta(c, A, k, U)
            if dl is None: print("   guard excluded", (ua,u,w,c,A,k)); continue
            cnt0 = A0[ua][1][u] + 2 * ua; cnt1 = A0[1 - ua][1][w] + 2 * (1 - ua)
            print("   ", (ua,u,w,c,A,k), "U-succ count", cnt0, "thr", dl + 1, "| V-succ count", cnt1, "thr", k + dl + 1)
        hits = [h for h in hits if max(h[1], h[2]) <= L]
    got = set((h[0], h[1], h[2], h[3]) for h in hits)
    print("hits == the 21 immediate ones:", got == expect and len(hits) == 21)
    if got != expect:
        print("extra:", sorted(got - expect)[:20], "missing:", sorted(expect - got)[:20])
    # part-3 test on each hit, both orientations
    fires = 0
    for ua, u, w, c, A, k in hits:
        U = A0[ua][0][u]
        dl = delta(c, A, k, U)
        if dl is None:
            continue
        # i=0: U successful (U on arm ua); count = odds of arm ua to u + 2*ua
        cnt0 = A0[ua][1][u] + 2 * ua
        cnt1 = A0[1 - ua][1][w] + 2 * (1 - ua)
        f0 = cnt0 > 0 * k + dl + 1
        f1 = cnt1 > 1 * k + dl + 1
        fires += f0 + f1
    print(f"part-3 strict test fires on {fires} (hit, orientation) pairs; 3-unit U among hits:",
          sum(A0[h[0]][0][h[1]] % 3 != 0 for h in hits))
    for h in hits[:3]:
        print("  sample hit (U arm, u, w, c, A, k):", h)

if __name__ == "__main__":
    main()
