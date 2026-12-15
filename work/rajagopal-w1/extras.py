"""Small extras (Dingus86): c=12 tail by naive iteration; 3-adic grade classes of helpers A-D."""
import sys, random
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from w1lib import tag_naive, hit
rng = random.Random(1)
# (i) grades t = 12 mod 2^14: L0 and L4 meet at clock 17 (naive tag, actual integers for small t, residues for big t)
ok = hit(808 + 66 * 12, 1, 4, 1, 17, tag_naive) and not hit(808 + 66 * 12, 1, 4, 1, 16, tag_naive)
for m in list(range(0, 3)) + [rng.randrange(1 << 200) for _ in range(20)]:
    t = 12 + (m << 14)
    if m < 3:
        n = 808 + 66 * t
        ok &= tag_naive(3 ** n - 1, 17)[0] == tag_naive(3 ** (n - 4) - 1, 17)[0]
    ok &= hit(808 + 66 * t, 1, 4, 1, 17, tag_naive)
print('c=12: L0, L4 meet at clock 17 for t = 12 mod 2^14 (first clock 17):', ok)
print('  not for t = 12 + 2^13:', hit(808 + 66 * (12 + 2 ** 13), 1, 4, 1, 17, tag_naive))
# (ii) grade classes on which each extra helper is an integer unit (Y = 1 mod 9)
for name, (e, d, b) in (('A', (4, 1, -44)), ('B', (8, 12, -416533)), ('C', (1, 0, -100)), ('D', (2, 3, -1292))):
    m = 3 ** (e + 2)
    per = 3 ** (e + 1)
    cls = [t for t in range(per) if (pow(2, 812 + 66 * t + d, m) + b) % m == 3 ** e]
    step = cls[1] - cls[0] if len(cls) > 1 else per
    print('helper %s: unit exactly for t = %d mod %d  (density 1/%d of grades)' % (name, cls[0], step, step),
          'consistent' if all((x - cls[0]) % step == 0 for x in cls) and len(cls) == per // step else 'CHECK')
