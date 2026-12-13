#!/usr/bin/env python3
"""Exact share of depth-d classes of row (2,k) whose lower arm B (R=324) / upper arm 9B-1 (R=2916) has not formally
dropped within L = 6+k+d steps.  The first 6+k parity bits are fixed by the row (B = A0 mod 2^(6+k)); the next d bits
range over all 2^d words as r runs mod 2^d (bijection), so a DP over (odd count) is exact.  Stdlib, exact integers.
Also: the per-bit ratio N(d+1)/N(d), to compare with 2^H(1/log2 3) = 1.93181."""
RHO = 10224495779
def prefix_state(x, n, R):
    o = 0
    for i in range(1, n + 1):
        if x & 1: o += 1; x = (3*x + 1) >> 1
        else: x >>= 1
        if R * 3**o <= 2**i: return None
    return o
print('# row\tarm\tR\td\tL\tN(d)\tshare N/2^d\tN(d)/N(d-1)')
for k in (1, 2, 3, 4):
    A0, S0 = 82 + 576 * ((RHO + 2**(k-1)) % 2**k), 576 * 2**k; n0 = 6 + k
    for arm, x, R in (('B', A0, 324), ('9B-1', 9*A0 - 1, 2916)):
        o0 = prefix_state(x, n0, R); cur = {o0: 1}; prev = 1
        for d in range(1, 301):
            i = n0 + d; nxt = {}
            for o, c in cur.items():
                for oo in (o, o + 1):
                    if R * 3**oo > 2**i: nxt[oo] = nxt.get(oo, 0) + c
            cur = nxt; N = sum(cur.values())
            if d in (10, 12, 14, 15, 16, 17, 18, 19, 20, 25, 30, 40, 50, 60, 80, 100, 150, 200, 250, 300):
                print('(2,%d)\t%s\t%d\t%d\t%d\t%d\t%.6f\t%.4f' % (k, arm, R, d, i, N, N / 2**d, N / prev))
            prev = N
