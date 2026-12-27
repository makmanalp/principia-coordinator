"""Coda: independent replay of the 16-digit F-string count in n-19eef40d42 §4 (stdlib)."""
from itertools import product
import math

def count_dp(bs):
    x = y = z = 1  # strings of length 1 ending in F = 1, 2, 4
    for b in bs:   # constraint 2*F_i <= 2^b * F_{i+1}
        x, y, z = (x, x + y, x + y + z) if b == 1 else (x + y, x + y + z, x + y + z)
    return x + y + z

def count_enum(bs):
    tot = 0
    for s in product((1, 2, 4), repeat=len(bs) + 1):
        if all(2 * s[i] <= 2 ** bs[i] * s[i + 1] for i in range(len(bs))):
            tot += 1
    return tot

res = []
for a in range(17):
    bs = [(a + 27 * (j + 1)) // 17 - (a + 27 * j) // 17 for j in range(15)]
    assert set(bs) <= {1, 2}
    res.append(count_dp(bs))
print("max over 17 phases:", max(res), "3^12 =", 3 ** 12, "exponent per digit:", math.log(max(res), 3) / 16)
# enumeration cross-check on two phases (3^16 = 43M strings each is too slow in pure Python; check length 11 instead)
for a in (0, 5):
    bs = [(a + 27 * (j + 1)) // 17 - (a + 27 * j) // 17 for j in range(10)]
    assert count_dp(bs) == count_enum(bs), a
print("dp == enumeration on length-11 strings (phases 0, 5)")
# Farey check
print("19/12 < beta < 8/5:", 19 / 12 < math.log2(3) < 8 / 5, " 8*12-19*5 =", 8 * 12 - 19 * 5)
