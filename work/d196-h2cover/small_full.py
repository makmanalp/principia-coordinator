"""Supplement to census.c: the fast census stops an arm-a orbit once it drops below 665.
A merge u -> v with v > u found after such a dip needs X(v) (or 9X(v)-10) on the orbit of
some n < 665, hence X(v) <= E := max T-orbit value over n < 665.  Here: compute E, then
re-run the census for all donors u < VB := (E-665)//729 + 1 with FULL orbits (until arm a
enters the cycle {1,2}), and report every merge with v >= u.  Stdlib only.
"""
from __future__ import annotations


def T(x: int) -> int:
    return (3 * x + 1) // 2 if x & 1 else x // 2


def orbit_max(n: int) -> int:
    m = n
    while n > 2:
        n = T(n)
        m = max(m, n)
    return m


E = max(orbit_max(n) for n in range(1, 665))
VB = (E - 665) // 729 + 1
print("E =", E, " so only v <", VB, "can be missed by the dip rule")
found = 0
total = 0
for u in range(VB):
    a = 665 + 729 * u
    b = 9 * a - 10
    t = 0
    while a > 2:
        a, b = T(a), T(b)
        t += 1
        v = None
        if b == 9 * a - 10 and a % 729 == 665:
            v = (a - 665) // 729
        elif a == 9 * b - 10 and b % 729 == 665:
            v = (b - 665) // 729
        if v is not None:
            total += 1
            if v >= u:
                found += 1
                print("merge with v>=u:", u, t, v)
print("donors u <", VB, ": merges", total, ", with v >= u:", found)
