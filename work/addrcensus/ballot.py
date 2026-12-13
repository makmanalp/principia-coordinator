#!/usr/bin/env python3
"""Interval rule alone, formal count (Paper + exact integers).  A parity word of length j with o_i odd steps among the
first i formally drops by the factor R at step i when R * 3^(o_i) <= 2^i.  U_R(j) = number of words of length j
that never drop.  Every arm word is equally likely on classes mod 2^j, so on a row the share of classes of forced
length j whose upper arm has not formally dropped by 2916 = 9*324 is U_2916(j)/2^j (lower arm: R = 324).
Prints the share and the growth ratio U(j+1)/U(j); the limit ratio is 2^H(log 2/log 3) = 1.9316."""
import math
for R in (324, 2916):
    cur = {0: 1}; prev = 1; print('# R = %d: j, U(j)/2^j, U(j)/U(j-1)' % R)
    for i in range(1, 401):
        nxt = {}
        for o, c in cur.items():
            for oo in (o, o + 1):
                if R * 3**oo > 2**i: nxt[oo] = nxt.get(oo, 0) + c
        cur = nxt; tot = sum(cur.values())
        if i in (8, 12, 16, 20, 24, 27, 30, 40, 60, 100, 200, 400): print('%d\t%.6f\t%.4f' % (i, tot/2**i, tot/prev))
        prev = tot
t = math.log(2)/math.log(3); print('# limit ratio 2^H(theta), theta = log2/log3: %.4f' % 2**(-(t*math.log2(t) + (1-t)*math.log2(1-t))))
