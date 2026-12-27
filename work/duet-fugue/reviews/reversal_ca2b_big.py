import sys, random; sys.path.insert(0, '.')
from reversal_ca2b import *
random.seed(1)
# slope-range claims for n up to 400
for n in (60, 200, 400):
    s = Fr(729, 256); length = 6; prev = None; ok = True
    while length < n:
        assert Fr(9, 4) <= s <= 3, ('right', n, s)
        if s < Fr(64, 27):
            if prev == 'A': ok = False
            s *= Fr(9, 8); length += 2; prev = 'A'
        else:
            s *= Fr(243, 256); length += 5; prev = 'C'
    s = Fr(1024, 243); length = 5; prev = None; cntA = 0
    while length < n:
        if length >= 13: assert Fr(9, 4) <= s <= Fr(8, 3), ('left', n, s)
        if s >= Fr(81, 32):
            if prev == 'A' and length > 13: ok = False
            s *= Fr(8, 9); length += 2; prev = 'A'
        else:
            s *= Fr(256, 243); length += 5; prev = 'C'
    rc, lc = right_choices(n).count('C'), left_choices(n).count('C')
    print('n', n, 'slope ranges ok; no AA after start:', ok, 'free right/left', rc, lc, 'claimed each >=', (n - 13) // 7)
for n in (40, 50, 64):
    rc, lc = right_choices(n).count('C'), left_choices(n).count('C')
    X = 20000 * (n + 1) * 9 ** n
    res = set(); ms = set()
    for _ in range(40):
        rp = [random.choice(['AB', 'BA']) for _ in range(rc)]
        lp = [random.choice(['AB', 'BA']) for _ in range(lc)]
        m, Mod, crop, full = build(n, rp, lp, X)
        res.add(verify(m, crop, n)); ms.add(m)
    print('n', n, 'random 40 combos:', res, 'distinct', len(ms))
