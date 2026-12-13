"""Pair-automaton state of the two buyer arms along a branch: with y = T^(c+d)(B), z = T^(c+d)(9B-1) as labels
x + 3^k w on the class, print m = k_z - k_y and delta = x_z - 3^m x_y (so z = 3^m y + delta when m >= 0), per depth.
Usage: python3 -I pairstate.py A S RESIDUE DEPTH   (buyer B = A + S R)."""
import sys
A, S, RES, DEPTH = map(int, sys.argv[1:5])
def norm(a, s):
    c = 0
    while s % 2 == 0:
        if a % 2: a, s = 3*a+1, 3*s
        a //= 2; s //= 2; c += 1
    k = 0
    while s % 3 == 0: s //= 3; k += 1
    assert s == 1
    return a, k, c
y = norm(A, S); z = norm(9*A-1, 9*S)
print("clock0", y[2], z[2])
y = y[:2]; z = z[:2]
def step(l, bit):
    x, k = l; v = x + 3**k if bit else x
    return ((3*v+1) >> 1, k+1, 1) if v & 1 else (v >> 1, k, 0)
for d in range(DEPTH + 1):
    m = z[1] - y[1]
    if m >= 0: dl = z[0] - 3**m * y[0]; s = "z = 3^%d y %+d" % (m, dl)
    else: dl = y[0] - 3**(-m) * z[0]; s = "y = 3^%d z %+d" % (-m, dl)
    print("depth %2d  ky=%d kz=%d  %s   (y const mod 64 = %d)" % (d, y[1], z[1], s if abs(dl) < 10**12 else s.split()[0]+" = 3^%d .. + (%d digits)" % (abs(m), len(str(abs(dl)))), y[0] % 64))
    if d == DEPTH: break
    b = (RES >> d) & 1
    y1 = step(y, b); z1 = step(z, b); y, z = y1[:2], z1[:2]
