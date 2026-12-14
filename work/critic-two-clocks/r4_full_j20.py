#!/usr/bin/env python3
"""Complete octave j=20 on ray 29, k=floor(4 sqrt 20)=17: losses t -> t* at J0=296, at 5j, at 5(j+42),
and for the paper's control mark (first site <= 256 is > 184). Own code, exact integers, stdlib."""
import math
A = 5004055690642; S = 2972033482752
K = 16; MASK = (1 << K) - 1; BIG = 1 << (K + 9)   # stay above 2^9 > 256 during jumps
cnt = [0] * (1 << K); res = [0] * (1 << K)
for r in range(1 << K):
    x = r; c = 0
    for _ in range(K):
        if x & 1: x = (3 * x + 1) >> 1; c += 1
        else: x >>= 1
    cnt[r] = c; res[r] = x
p3 = [3 ** i for i in range(K + 1)]
def fate(x):
    n = 0
    while x >= BIG:
        r = x & MASK; x = p3[cnt[r]] * (x >> K) + res[r]; n += K
    mark = -1
    while x != 1:
        if mark < 0 and x <= 256: mark = 1 if x > 184 else 0
        x = (3 * x + 1) >> 1 if x & 1 else x >> 1
        n += 1
    return n, mark
j = 20; X = 1 << j; k = int(4 * math.sqrt(j)); p3k = 3 ** k
J0 = 296; c0 = c5 = c42 = cc = 0; on0 = marked = 0; tmax = 0
for t in range(X, 2 * X):
    y = p3k * t; ts = y >> (y.bit_length() - (j + 1))
    t1, m1 = fate(A + S * t); t2, m2 = fate(A + S * ts)
    c0 += t1 <= J0 < t2; c5 += t1 <= 5 * j < t2; c42 += t1 <= 5 * (j + 42) < t2
    cc += (m1 == 1 and m2 == 0); on0 += t1 <= J0; marked += m1 == 1; tmax = max(tmax, t1)
print(f"j=20 k={k} pairs={X}: control={cc} atJ0={c0} at5j={c5} at5(j+42)={c42} | onJ0={on0} marked={marked} tmax={tmax}")
print("paper row: control 245,835  J0 296  at J0 251,463  at 5j 0  at 5(j+42) 256,058")
