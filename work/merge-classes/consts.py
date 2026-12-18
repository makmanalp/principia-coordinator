#!/usr/bin/env python3
"""Pandoro157: constants for the four arm-merge classes of n-f51c51e64e §4 (cells 7, 9, 10, 15)."""
def T(n): return n >> 1 if n % 2 == 0 else (3*n+1) >> 1
def run(h, a, d):
    for _ in range(h):
        if d % 2: return None
        a, d = (a//2, d//2) if a % 2 == 0 else ((3*a+1)//2, 3*(d//2))
    return a, d
CLS = [(7, 15077155, 24), (9, 16210123, 24), (10, 13908171, 24), (15, 62793962168989, 52)]
for h, R, s in CLS:
    m = (h-2)//2; a = 3**m; M = 2**s
    inv = pow(a, -1, M); wr = inv*R % M
    N = 2**h; NM = N*M
    c = (N*wr - 17) * pow(243, -1, NM) % NM
    assert (243*c+17) % NM == N*wr % NM
    n = h+4+s
    r1 = run(n, 10+144*c, 144*NM); r2 = run(n, 89+1296*c, 1296*NM)
    print(f"h={h} m={m} s={s} n={n} R={R} inv={inv} wr={wr} c={c} r1={r1} r2={r2} merge={r1==r2 and r1 is not None}")
    # replay on members: w ≡ wr mod 2^s, 2^h w ≡ 17 mod 243
    cnt = 0; w = wr
    while cnt < 5:
        if (N*w - 17) % 243 == 0 and w > 0:
            k = (N*w-17)//243; B = 10+144*k; x, y = B, 9*B-1
            for _ in range(n): x, y = T(x), T(y)
            assert x == y and k % NM == c and (a*w) % M == R, (h, w)
            cnt += 1
        w += M
    print("  replay 5 members OK")
