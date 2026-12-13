#!/usr/bin/env python3
"""Item 1: the N=16+4j shell payment of n-7915b335f0 (Pandoro50's own code, from the prose).

T = shortcut map. 11x+32 = 2^N v, N = 16+4j, v odd > 0, b = 11+3j,
guard 3^b v = 29 mod 256, y = (9x-2208)/256.
Claimed: T^16 x = T^8 y (5 vs 3 odds) and T^(N+8)(9x+2) = T^N(9y+2) (b-2 vs b-4 odds),
all contacts > 2, Phi(x)=Phi(y)=0, hence strict drop at (o+2i+Phi, Phi, h, x) in either orientation.

Part A (paper, symbolic): affine-numerator identities valid for every v (and every j by induction).
Part B (computed): exhaustive over j <= JMAX and the first VCOUNT admissible v per j, plus random big x,
by direct iteration of the actual integer orbits.
Part C: the 157 guard of n-0c3664b061 row n=16 translated to the b=11+3j convention; disjointness.
"""
import random, sys

def T(n):
    return (3 * n + 1) // 2 if n & 1 else n // 2

def orbit_to(n, k):
    """value after k shortcut steps, odd count, min value seen at steps 0..k."""
    odd = 0
    for _ in range(k):
        if n & 1:
            odd += 1
        n = T(n)
    return n, odd

def first_one(n, cap=10**6):
    """steps and odd count before first 1 (None if not reached within cap)."""
    h = o = 0
    while n != 1:
        if n & 1:
            o += 1
        n = T(n)
        h += 1
        if h > cap:
            return None
    return h, o

def phi(x):
    return int(x % 4 != 0 or x % 64 == 40)

def v2(n):
    return (n & -n).bit_length() - 1

# ---------- Part A: affine identities (numerator a, slope s, denominator D) ----------
def aff(a, s, k, D):
    """Advance value (a + s*u)/D by k shortcut steps for symbolic u; s must stay even.
    parity of (a+s*u)/D equals parity of a since D odd and s even."""
    c = 0
    for _ in range(k):
        assert s % 2 == 0, "slope odd: step not forced"
        if a % 2:
            a, s, c = 3 * a + D, 3 * s, c + 1
        assert a % 2 == 0 and s % 2 == 0
        a //= 2; s //= 2
    return a, s, c

def partA():
    out = []
    # low arm of x: 11x = -32 + 2^N v ; take u = 2^(N-16) v, slope 2^16
    out.append(("low x 16 steps", aff(-32, 1 << 16, 16, 11), (16, 243, 5)))
    # low arm of y: 11y = -96 + 9*2^(N-8) v ; u = 2^(N-16) v, slope 9*2^8
    out.append(("low y 8 steps", aff(-96, 9 << 8, 8, 11), (16, 243, 3)))
    # high arm x: 11(9x+2) = -266 + 9*2^N v
    out.append(("high x 16 steps", aff(-266, 9 << 16, 16, 11), (-29, 3**11, 9)))
    # high arm y: 11(9y+2) = -842 + 81*2^(N-8) v
    out.append(("high y 8 steps", aff(-842, 81 << 8, 8, 11), (-29, 3**6, 2)))
    # 4-step block at -29
    out.append(("block -29", aff(-29, 16, 4, 11), (-29, 27, 3)))
    # final stretch: H=256w at denominator 1 -> w in 8 halvings; other (256w-638)/243 -> w
    out.append(("tail other", aff(-638, 256, 8, 243), (0, 243, 5)))
    ok = True
    for name, got, want in out:
        print(f"A {name}: {got} want {want} {'OK' if got == want else 'FAIL'}")
        ok &= got == want
    # algebra of y: 11y = (9(2^N v -32) - 11*2208)/256 = 9*2^(N-8) v - 96
    assert 9 * 32 + 11 * 2208 == 96 * 256
    # high y label in terms of H: 3^b v = 11H+29 => (3^(b-5) v - 29)/11 = (H-638)/243
    assert 29 - 29 * 243 == -638 * 11
    # w > 2 : (3^11 - 29)/11 > 2*256  (smallest v=1, j=0)
    assert 3**11 - 29 > 22 * 256
    print("A algebra OK")
    return ok

# ---------- Part B: integer orbits ----------
def admissible_v(N, b, count, start=1):
    """odd v with 2^N v = 32 mod 11 (x integer) and 3^b v = 29 mod 256."""
    inv = pow(3, -b, 256)
    v0 = 29 * inv % 256  # v mod 256 (odd automatically)
    res = []
    v = v0 if v0 >= start else v0
    # need v = v0 mod 256 and 2^N v = 32 mod 11
    r11 = 32 * pow(2, -N, 11) % 11
    # CRT mod 2816
    for t in range(11):
        cand = v0 + 256 * t
        if cand % 11 == r11:
            base = cand
            break
    k = max(0, (start - base + 2815) // 2816)
    v = base + 2816 * k
    while len(res) < count:
        res.append(v)
        v += 2816
    return res

def check_x(x, N, report):
    """All shell claims on the actual integer x. Returns True/False."""
    j, rem = divmod(N - 16, 4)
    assert rem == 0 and j >= 0
    b = 11 + 3 * j
    m = 11 * x + 32
    assert v2(m) == N, (x, N)
    v = m >> N
    assert pow(3, b, 256) * v % 256 == 29
    assert (9 * x - 2208) % 256 == 0
    y = (9 * x - 2208) // 256
    assert y > 0
    assert x % 2048 == 928 and y % 64 == 32 and phi(x) == 0 and phi(y) == 0
    # low contact
    lx, ox = orbit_to(x, 16)
    ly, oy = orbit_to(y, 8)
    assert lx == ly and (ox, oy) == (5, 3), (x, lx, ly, ox, oy)
    assert lx == (16 + 243 * 2**(N - 16) * v) // 11 and lx > 2
    # high contact
    hx, oxh = orbit_to(9 * x + 2, N + 8)
    hy, oyh = orbit_to(9 * y + 2, N)
    assert hx == hy and (oxh, oyh) == (b - 2, b - 4), (x, oxh, oyh, b)
    H = (3**b * v - 29) // 11
    assert H % 256 == 0 and hx == H // 256 and hx > 2
    # intermediate labels stated in the note
    assert orbit_to(9 * x + 2, N) == ((3**b * v - 29) // 11, b - 2)
    assert orbit_to(9 * y + 2, N - 8) == ((3**(b - 5) * v - 29) // 11, b - 9)
    # strict rank drop in both orientations, with actual tails when cheap
    if report is not None:
        for arm, (xs, ys, cx, cy, tx, ty) in enumerate([(x, y, lx, ly, 16, 8),
                                                         (9 * x + 2, 9 * y + 2, hx, hy, N + 8, N)]):
            # weighted saving 2, Phi both 0 -> first coordinate drops by 2, whatever the tail
            sx = (ox if arm == 0 else oxh) + 2 * arm
            sy = (oy if arm == 0 else oyh) + 2 * arm
            assert sx - sy == 2 and tx - ty == 8
        report.append((N, v.bit_length()))
    return True

def partB(JMAX=12, VCOUNT=60, NRAND=400, seed=20261213):
    rnd = random.Random(seed)
    n = 0
    rep = []
    for j in range(JMAX + 1):
        N = 16 + 4 * j
        b = 11 + 3 * j
        for v in admissible_v(N, b, VCOUNT):
            x = (2**N * v - 32) // 11
            check_x(x, N, rep); n += 1
    print(f"B exhaustive: j=0..{JMAX}, first {VCOUNT} admissible v each: {n} inputs OK")
    # random big x: random j up to 60, random large v
    for _ in range(NRAND):
        j = rnd.randrange(0, 61)
        N = 16 + 4 * j; b = 11 + 3 * j
        start = rnd.getrandbits(rnd.choice([40, 120, 400, 1000]))
        v = admissible_v(N, b, 1, start=start)[0]
        x = (2**N * v - 32) // 11
        check_x(x, N, rep); n += 1
    print(f"B random: {NRAND} more inputs (j<=60, v up to ~1000 bits) OK; total {n}")
    # sanity: actual first-1 data on a few small ones where orbit is cheap, both arms reach 1
    cnt = 0
    for j in range(0, 3):
        N = 16 + 4 * j; b = 11 + 3 * j
        for v in admissible_v(N, b, 5):
            x = (2**N * v - 32) // 11
            y = (9 * x - 2208) // 256
            for arm in (0, 1):
                X = x if arm == 0 else 9 * x + 2
                Y = y if arm == 0 else 9 * y + 2
                hX, oX = first_one(X); hY, oY = first_one(Y)
                assert oX + 2 * arm - (oY + 2 * arm) == 2 and hX - hY == 8
                cnt += 1
    print(f"B actual first-1 (o,h) differences (2,8) on {cnt} arm checks OK")

def partC():
    # n-0c3664b061 row n=16: Z = 3^(8+3j) v = 167 mod 2^8; in b=11+3j convention 3^b v = 27 Z
    g = 27 * 167 % 256
    print(f"C 157 guard: 27*167 mod 256 = {g}  {'OK' if g == 157 else 'FAIL'}; disjoint from 29: {g != 29}")
    # also the row's x is still x=928 mod 2048 shell N=16+4j; check classes mod 2^(N+8) disjoint for j=0..5
    for j in range(6):
        N = 16 + 4 * j; b = 11 + 3 * j
        A = set(); B = set()
        for v in range(1, 2**8 * 11 * 2, 2):
            if (2**N * v - 32) % 11:
                continue
            g3 = pow(3, b, 256) * v % 256
            x = (2**N * v - 32) // 11 % 2**(N + 8)
            if g3 == 29: A.add(x)
            if g3 == 157: B.add(x)
        assert A and B and not (A & B)
    print("C x-classes mod 2^(N+8) for guards 29 and 157 are nonempty and disjoint, j=0..5 OK")

if __name__ == "__main__":
    okA = partA()
    partB()
    partC()
    print("ITEM1", "HOLDS" if okA else "FAIL")
