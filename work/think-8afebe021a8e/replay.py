#!/usr/bin/env python3
"""Exact-integer replay for think-8afebe021a8e (lower inverse routes on C2).
T = shortcut map, K = 196609.  sl(B) = search B (log2 B + 1) B, via
OriginalInverseCandidateIntervals.search_iff_intervals: for each clock j the unique odd count a
with 3^a < 2K 2^j < 3*3^a and the starts y in [q-j, q], q = floor(2^j B / 3^a), K y <= B."""
import random, sys
K = 196609
def T(x): return x >> 1 if x % 2 == 0 else (3 * x + 1) >> 1
def Tn(x, n):
    for _ in range(n): x = T(x)
    return x
def odd_count(j):
    a = 0
    while 3 ** a * 3 <= 2 * K * 2 ** j: a += 1   # smallest a with 2K2^j < 3*3^a
    return a if 3 ** a < 2 * K * 2 ** j else None
def routes(B, n=None):
    """all (j, a, y) with Candidate B B j a y and T^j y = B, j <= n"""
    n = n or B.bit_length()          # = log2 B + 1
    out = []
    for j in range(1, n + 1):
        a = odd_count(j)
        if a is None or a > j: continue
        q = (2 ** j * B) // 3 ** a
        for y in range(max(1, q - j), q + 1):
            if K * y > B: break
            x, odds, ok = y, 0, True
            for i in range(j):
                if x & 1:
                    odds += 1
                    if odds > a: ok = False; break
                    x = (3 * x + 1) >> 1
                else: x >>= 1
            if ok and x == B: out.append((j, a, y))
    return out
def brute(B, n):
    """inverse BFS: is there y with K y <= B and T^j y = B, 1<=... j <= n (j=0 impossible)"""
    level = {B}
    for j in range(1, n + 1):
        nxt = set()
        for z in level:
            nxt.add(2 * z)
            if (2 * z - 1) % 3 == 0: nxt.add((2 * z - 1) // 3)
        level = nxt
        if any(K * y <= B and y > 0 for y in level): return True
    return False
def notFl(B):
    x = B
    for i in range(B.bit_length() + 1):
        if K * x <= B: return False
        x = T(x)
    return True
def floor_len(y, cap):
    x = y
    for i in range(cap + 1):
        if x < y: return i - 1
        x = T(x)
    return cap
M2, R2, M3, R3 = 4096, 1370, 3 ** 46, 4420194274843909107949
def crt(r1, m1, r2, m2):
    return (r1 + m1 * ((r2 - r1) * pow(m1, -1, m2) % m2)) % (m1 * m2)
C2 = crt(R2, M2, R3, M3); MOD = M2 * M3
def c2_member(L, rng, D):
    """B in C2 with 2^L <= B < 2^(L+1); the D parity bits after the 12 fixed ones follow the
    rising word (18 odds per 23) so that notFl holds; the rest is uniform."""
    block = [1]*5 + [0] + [1]*4 + [0] + [1]*3 + [0] + [1]*3 + [0] + [1]*3 + [0]   # 18 odds / 23
    r, m = C2, MOD                    # B = r mod m ; refine binary digits of t
    x_bits = 12
    # choose t bit by bit: B = r + m*t; parity of T^i(B) for i>=12 is affine in the next bit of t
    for i in range(D):
        want = block[i % 23]
        if Tn(r, x_bits + i) % 2 != want: r += m
        m *= 2
    lo, hi = 2 ** L, 2 ** (L + 1)
    t0 = (lo - r + m - 1) // m; t1 = (hi - 1 - r) // m
    if t1 < t0: return None
    return r + m * rng.randint(t0, t1)
if __name__ == "__main__":
    rng = random.Random(8)
    # (1) planted positives and random negatives: interval test == brute force
    agree = 0
    for a in (31, 32, 33):
        for u in (2 ** 10 + 1, 2 ** 12 + 7, 3 ** 8):
            B = 3 ** a * u - 1
            A = bool(routes(B)); Bf = brute(B, B.bit_length())
            assert A == Bf == True, (a, u); agree += 1
    for _ in range(12):
        B = rng.randrange(2 ** 45, 2 ** 46)
        assert bool(routes(B)) == brute(B, 46) ; agree += 1   # brute capped at 46 = log2+1
    print("cross-check interval test vs inverse BFS: agree on", agree, "cases")
    # (2) C2 members with a rising lower prefix
    for L in [int(s) for s in sys.argv[1:]] or [150, 180]:
        D = (47 * L) // 100
        got = nf = hit = 0; clocks = []
        while nf < 24 and got < 400:
            B = c2_member(L, rng, D)
            if B is None: break
            got += 1
            assert B % M2 == R2 and B % M3 == R3 and B.bit_length() == L + 1
            if not notFl(B): continue
            nf += 1
            rs = routes(B)
            for (j, a, y) in rs:
                hit += 1; clocks.append((j, a))
                # stopping-time transfer: y stays >= y for j + L + 1 steps
                assert floor_len(max(yy for (jj, aa, yy) in rs if jj >= j), j + L + 1) >= 0
        print(f"L={L} D={D}: sampled {got}, notFl {nf}, members with a paid lower route {hit}, clocks {clocks[:5]}", flush=True)
