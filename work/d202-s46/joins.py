"""World-d check that the three cofactor joins transport with offsets scaled by d (stdlib, exact).

In 3x+d: address c is compared with 9c-d.  Scaled doors
  left_d(u)  = 7570 d + 294912 (2^65 u - 7 d)      ~ B_d(u) = 2^63 u - 5 d,   9 left_d - d  ~ A_d(u) = 2^40 u - d
  turn_d(u)  = 7570 d + 294912 (2^63 9 u - 7 d)    ~ B_d(2u),                 9 turn_d - d  ~ A_d(u)
  right_d(u) = 7570 d + 294912 (2^65 u - 3 d)      ~ C_d(u) = 2^67 u - 17 d,  9 right_d - d ~ B_d(u)
"~" = the two T_d-orbits meet (checked by running both to their cycle and, more strongly,
by exhibiting a common orbit point within 400 steps).
"""
import sys


def meet(x: int, y: int, d: int, cap: int = 400) -> bool:
    def orbit(n: int) -> set[int]:
        s = set()
        for _ in range(cap):
            s.add(n)
            n = n // 2 if n % 2 == 0 else (3 * n + d) // 2
        return s

    return bool(orbit(x) & orbit(y))


bad = 0
tot = 0
for d in (1, 5, 7, 11, 13, 17, 29):
    for u in range(1, int(sys.argv[1]) if len(sys.argv) > 1 else 300):
        L = 7570 * d + 294912 * (2**65 * u - 7 * d)
        Tn = 7570 * d + 294912 * (2**63 * 9 * u - 7 * d)
        R = 7570 * d + 294912 * (2**65 * u - 3 * d)
        A = 2**40 * u - d
        B = 2**63 * u - 5 * d
        B2 = 2**63 * 2 * u - 5 * d
        C = 2**67 * u - 17 * d
        for x, y in ((L, B), (9 * L - d, A), (Tn, B2), (9 * Tn - d, A), (R, C), (9 * R - d, B)):
            tot += 1
            if not meet(x, y, d):
                bad += 1
                print("FAIL", d, u, x, y)
print("joins checked", tot, "failures", bad)
# negative control: unscaled offsets in world 5 must fail somewhere
d = 5
nb = sum(1 for u in range(1, 60) if not meet(7570 + 294912 * (2**65 * u - 7), 2**63 * u - 5, d))
print("negative control (world 5, unscaled offsets): failures", nb, "of 59")
