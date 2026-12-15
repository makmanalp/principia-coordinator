"""Replay of the "17 exceptions" block of n-534c0a3749 (Dingus86, independent code)."""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from w1lib import T, tag, hit, v2

FAILS = []


def check(name, ok, extra=''):
    print(('PASS ' if ok else 'FAIL ') + name + (' ' + str(extra) if extra != '' else ''), flush=True)
    if not ok:
        FAILS.append(name)


# ---- direct descents -------------------------------------------------------
for t, steps in ((5, 8941), (8, 11095), (17, 14471), (253, 135264)):
    x = 3 ** (808 + 66 * t) - 1
    k = 0
    while x != 1:
        # blocks of 64 while far from 1
        if x.bit_length() > 200:
            x, _ = tag(x, 64)
            k += 64
        else:
            x = T(x)
            k += 1
    check('E1 L0 reaches 1 at t=%d: first at step %d (note: %d)' % (t, k, steps), k == steps)

# ---- helpers A-D -----------------------------------------------------------
#        e  d   b        res   F   exitY  exitRY
HELP = {'A': (4, 1, -44, 532, 128, ('S', None), ('L', 1)),
        'B': (8, 12, -416533, 523, 81, ('L', 6), ('L', 3)),
        'C': (1, 0, -100, 820, 81, ('L', 3), ('L', 9)),
        'D': (2, 3, -1292, 1108, 81, ('L', 3), ('L', 15))}
USE = {'A': [(667, -1)], 'B': [(34, -2)], 'C': [(145, 2), (167, 2), (477, 2), (165, -4), (215, -4)],
       'D': [(572, 2), (758, 2), (108, -4)]}
TMOD = {'A': 55, 'B': 2219, 'C': 1, 'D': 6}
ROW224 = {'A': 122976, 'C': 349512, 'D': 232976}


def formal_exit(e, d, b, f, a=812):
    """Leading-term bookkeeping: value = (3^X 2^k + N)/3^e.  Returns (X - e, N/3^e) at k = 0."""
    X, N = 2 * f, (b if f == 0 else 9 * b - 3 ** e)
    for _ in range(a + d):
        if N & 1:
            X += 1
            N = 3 * N + 3 ** e
        N //= 2
    assert N % 3 ** e == 0
    return X - e, N // 3 ** e


for name, (e, d, b, res, F, exY, exR) in sorted(HELP.items()):
    # exits at formal t = 0
    got0 = formal_exit(e, d, b, 0)
    got1 = formal_exit(e, d, b, 1)

    def want(ex):
        return (401, 1) if ex[0] == 'S' else (808 - ex[1], -1)
    check('E2 %s formal exits at t=0: Y -> 3^%d%+d, R(Y) -> 3^%d%+d' % (name, got0[0], got0[1], got1[0], got1[1]),
          got0 == want(exY) and got1 == want(exR))
    # 66 more steps: exponent +66 at offset -1, +33 at offset +1, offset preserved
    g0 = formal_exit(e, d, b, 0, 812 + 66)
    g1 = formal_exit(e, d, b, 1, 812 + 66)
    check('E2 %s period: +66 steps adds %d / %d to the exponents, offsets kept' % (name, g0[0] - got0[0], g1[0] - got1[0]),
          g0[1] == got0[1] and g1[1] == got1[1] and g0[0] - got0[0] == (33 if got0[1] == 1 else 66)
          and g1[0] - got1[0] == 66)
    check('E3 %s fee: F*2^d < 81*3^e  (%d < %d)' % (name, F * 2 ** d, 81 * 3 ** e), F * 2 ** d < 81 * 3 ** e)
    for (r, c) in USE[name]:
        t = 2 ** r + c
        ok = t % 3 ** e == TMOD[name]
        m = 3 ** (e + 2)
        ok &= (pow(2, 812 + 66 * t + d, m) + b) % m == 3 ** e      # Y integer and Y = 1 mod 9
        # Y mod 2^23 from b / 3^e (the power of two vanishes), Y mod 9 = 1
        M2 = 1 << 23
        y2 = (b * pow(3 ** e, -1, M2)) % M2
        y1152 = next(v for v in range(y2 % 128, 1152, 128) if v % 9 == 1)
        ok &= y1152 == res
        if name in ROW224:
            ok &= y1152 % 288 == 244 and ((y2 - 20) // 4) % (1 << 19) == ROW224[name] and (y2 - 20) % 4 == 0
            idx4 = (y1152 // 288) % 4
            ok &= (idx4 == 1 and F == 128) or (idx4 in (2, 3) and F == 81) or (idx4 == 0 and F == 81)
        else:
            ok &= y1152 % 144 == 91 and (3 * y2 - 1) % M2 == 5243168 and (y1152 // 144) % 8 != 5
        if name != 'A':
            ok &= hit(808 + 66 * t, 1, 2, 1, 256)
        check('E4 %s at (r,c)=(%d,%+d): t mod 3^e, unit, residue %d, row conditions%s' % (
            name, r, c, res, '' if name == 'A' else ', hit(n,1,2,1,256)'), ok)

# actual-integer run of each helper at the least grade t >= 0 in its class
for name, (e, d, b, res, F, exY, exR) in sorted(HELP.items()):
    m = 3 ** (e + 2)
    t = next(t for t in range(0, 3 ** (e + 2)) if (pow(2, 812 + 66 * t + d, m) + b) % m == 3 ** e)
    a = 812 + 66 * t
    Y = (2 ** (a + d) + b) // 3 ** e
    B = 2 ** a - 12
    n = 808 + 66 * t

    def val(ex):
        return 3 ** (401 + 33 * t) + 1 if ex[0] == 'S' else 3 ** (n - ex[1]) - 1
    ok = Y % 9 == 1 and Y % 1152 == res and 0 < Y and 1000 * F * Y < 81000 * B and 2 ** a > 972 * 3 ** e
    ok &= tag(Y, a + d)[0] == val(exY) and tag(9 * Y - 1, a + d)[0] == val(exR)
    check('E5 %s actual integers at least grade t=%d (a=%d): unit, residue, price bound, both exits at clock a+%d' % (
        name, t, a, d), ok)

K = 196609 * 2097152000 * 152 * 24583 * 2308 * 3073 * 3641 ** 2
check('E6 K(3^401+1) < 81000(2^812-12) and 3^33 < 2^66', K * (3 ** 401 + 1) < 81000 * (2 ** 812 - 12) and 3 ** 33 < 2 ** 66,
      'ratio %.4f' % (K * (3 ** 401 + 1) / (81000 * (2 ** 812 - 12))))
print('FAILS:', FAILS)
sys.exit(1 if FAILS else 0)
