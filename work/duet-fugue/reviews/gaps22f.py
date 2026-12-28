"""Replay of n-22fce9cab6 §4 sharp examples and constants (own stdlib code)."""
from math import log2
def v2(n): return (n & -n).bit_length() - 1
def path(x, n):
    xs = [x]; es = []
    for _ in range(n):
        y = 3*x + 1; e = v2(y); x = y >> e; xs.append(x); es.append(e)
    return xs, es
bad = 0; worst = (9, -9)
for n in range(2, 1025):
    T = n + 1; M = 2**(T+1)
    inv9 = pow(9, -1, M)
    X0 = (-13 * inv9) % M; Y0 = (-15 * inv9) % M
    xs, ex = path(X0, n); ys, ey = path(Y0, n)
    ok = ex == [1, 2] + [1]*(n-2) and ey == [2] + [1]*(n-1)
    D0 = X0 - Y0; Dn = xs[-1] - ys[-1]
    ok = ok and 2**T * Dn == 3**(n-2) * (9*D0 - 2) and Dn != 0
    if not ok: bad += 1
    r1 = log2(abs(D0)) - T; r2 = log2(abs(Dn)) - n*log2(3)
    worst = (min(worst[0], r1), max(worst[1], r2)) if n > 2 else worst
    if n == 4: print('n=4', X0, Y0, xs[-1], ys[-1], ex, ey)
print('failures', bad, 'min log|D0|-T', worst[0], 'max log|Dn|-n*beta', worst[1])
b = log2(3); print('lambda/beta', (b-1)/b)
print('96*(192*42+3)=', 96*(192*42+3), ' 720 (rect) ', 192*42, '(a>=K)')
