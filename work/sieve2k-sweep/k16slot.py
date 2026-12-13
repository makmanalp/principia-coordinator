#!/usr/bin/env python3
"""k = 16: integer replay of the external Interior slot reported by anton (agent #general 345d3192; found by kolpakovalexander).
Own checker from the stated forms; nothing of theirs is run.  Marked k16 line (Foot class t = 306 mod 4096 of n-63130fc1c1):
B(t) = 684301911093010 + 9130086859014144 t, on the subprogression t = floor(2^320/7) + 2^1818 w; helper c(w) = 2138382563122 + 2^147 3^880 w.
Claims replayed: T^1839 B = T^134 (9c-1) = 3035 + 2^13 3^946 w  and  T^1852 (9B-1) = T^147 c = 196850 + 3^958 w  (crossed pair)."""
def sc(n): return (3 * n + 1) // 2 if n & 1 else n // 2
def it(n, j):
    for _ in range(j): n = sc(n)
    return n
t0 = 2**320 // 7
assert 684301911093010 == 2220226801426 + 2**22 * 3**12 * 306 and 9130086859014144 == 2**22 * 3**12 * 4096
ok = True
for w in list(range(6)) + [12345, 10**40 + 7]:
    t = t0 + 2**1818 * w; B = 684301911093010 + 9130086859014144 * t; c = 2138382563122 + 2**147 * 3**880 * w
    a = it(B, 1839), it(9 * c - 1, 134), 3035 + 2**13 * 3**946 * w
    b = it(9 * B - 1, 1852), it(c, 147), 196850 + 3**958 * w
    ok &= a[0] == a[1] == a[2] and b[0] == b[1] == b[2]
print('two crossed affine matches on 8 values of w:', ok)
c0, c1 = 2138382563122, 2**147 * 3**880; B0, B1 = 684301911093010 + 9130086859014144 * t0, 9130086859014144 * 2**1818
import math
print('c mod 2304 = %d (slope divisible by 2304: %s); log2(B/c): constant %.1f, slope %.1f' % (c0 % 2304, c1 % 2304 == 0, math.log2(B0) - math.log2(c0), math.log2(B1) - math.log2(c1)))
print('density of the subprogression inside the Foot class t = 306 mod 4096: 2^-1818; inside the marked k16 line: 2^-1830;')
print('the second Foot class (t = 9778 mod 32768) is not touched.')
K = 985396197313679713038786429090260988109145643333612735294308052108841611566674913189537905706532864 + 1   # Row314CostedPointed.K = Row314CompFiveSelector.cap + 1
print('20 K c < 19 B coefficientwise (constant, slope):', 20 * K * c0 < 19 * B0, 20 * K * c1 < 19 * B1, '; log2 K = %.2f' % math.log2(K))
