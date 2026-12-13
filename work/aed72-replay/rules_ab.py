"""Part A: the height rule on 14 mod 16 and the strict-gain rule 23 mod 32 of n-aed72f122e.
Exact integers, stdlib. Usage: python3 -I rules_ab.py [seed]"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import T, Tk, first_hit

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 44
rng = random.Random(seed)
cnt = {'height_merge': 0, 'height_reverse': 0, 'height_clock': 0, 'gain': 0, 'gain_clock': 0}


def height(m, q, clocks=False):
    """x = 16*2^m*q - 2, q odd, V = 9*3^m*q."""
    assert q % 2 == 1 and q > 0
    x = 16 * 2 ** m * q - 2
    V = 9 * 3 ** m * q
    a, b = Tk(x, 4 + m), Tk(9 * x + 2, 4 + m)
    assert (a, b) == (3 * V - 1, V - 1), (m, q)
    a2, b2 = T(T(a)), T(T(b))
    if V % 4 == 3:
        assert a2 == b2
        cnt['height_merge'] += 1
    else:
        y = (V - 1) // 4
        assert y >= 2 and (a2, b2) == (9 * y + 2, y), (m, q)
        cnt['height_reverse'] += 1
        if clocks:
            # clock drop m+6 on both arms (contacts > 2), on actual first-hit times
            if y > 2:
                assert first_hit(x) - first_hit(9 * y + 2) == m + 6
                assert first_hit(9 * x + 2) - first_hit(y) == m + 6
                cnt['height_clock'] += 1
            else:  # y = 2: S(2) = (2, 20) both reach 1, so S(x) agrees too
                first_hit(x); first_hit(9 * x + 2)
    return x


# every x = 14 mod 16 has exactly one (m, q): checked on 14..14+16*5000
for x in range(14, 14 + 16 * 5000, 16):
    k = (x + 2) // 16
    m = (k & -k).bit_length() - 1
    q = k >> m
    assert 16 * 2 ** m * q - 2 == x
    height(m, q, clocks=(x < 200000))
for m in range(0, 120):
    for q in list(range(1, 400, 2)) + [rng.getrandbits(200) | 1 for _ in range(40)]:
        height(m, q, clocks=(m < 12 and q < 60))

# negative controls: wrong order / wrong depth / wrong V must fail
def fails(f):
    try:
        f(); return False
    except AssertionError:
        return True

neg = 0
def bad_order(m, q):
    x = 16 * 2 ** m * q - 2; V = 9 * 3 ** m * q
    assert (Tk(x, 4 + m), Tk(9 * x + 2, 4 + m)) == (V - 1, 3 * V - 1)
def bad_depth(m, q):
    x = 16 * 2 ** m * q - 2; V = 9 * 3 ** m * q
    assert (Tk(x, 3 + m), Tk(9 * x + 2, 3 + m)) == (3 * V - 1, V - 1)
def bad_rev(m, q):  # claim the forward order (y, 9y+2) instead of the reverse
    x = 16 * 2 ** m * q - 2; V = 9 * 3 ** m * q
    if V % 4 == 3: raise AssertionError
    y = (V - 1) // 4
    assert (Tk(x, m + 6), Tk(9 * x + 2, m + 6)) == (y, 9 * y + 2)
for m in range(0, 30):
    for q in (1, 3, 5, 7, rng.getrandbits(200) | 1):
        for f in (bad_order, bad_depth, bad_rev):
            assert fails(lambda: f(m, q)); neg += 1

# strict gain: x = 23+32t, y = 26+36t; T^5 S(x) = T^2 S(y) = (20+27t, 59+81t)
def gain(t, clocks=False):
    x, y = 23 + 32 * t, 26 + 36 * t
    P = (Tk(x, 5), Tk(9 * x + 2, 5))
    Q = (Tk(y, 2), Tk(9 * y + 2, 2))
    assert P == Q == (20 + 27 * t, 59 + 81 * t) and y > x
    cnt['gain'] += 1
    if clocks:
        assert first_hit(x) - first_hit(y) == 3
        assert first_hit(9 * x + 2) - first_hit(9 * y + 2) == 3
        cnt['gain_clock'] += 1

for t in range(0, 20000):
    gain(t, clocks=(t < 3000))
for _ in range(2000):
    gain(rng.getrandbits(200))
for t in range(0, 50):  # controls: 22+32t and y=27+36t must fail
    assert not (Tk(22 + 32 * t, 5) == Tk(26 + 36 * t, 2) and Tk(9 * (22 + 32 * t) + 2, 5) == Tk(9 * (26 + 36 * t) + 2, 2))
    assert Tk(27 + 36 * t, 2) != 20 + 27 * t or Tk(9 * (27 + 36 * t) + 2, 2) != 59 + 81 * t
    neg += 2
fh = {n: first_hit(n) for n in (87, 785, 98, 884)}
print('clocks', fh)
assert (fh[87], fh[785], fh[98], fh[884]) == (21, 78, 18, 75)
print('counts', cnt, 'negative controls failed as expected:', neg)
print('PART A OK')
