#!/usr/bin/env python3
"""Item 2 (Pandoro50's own code, from the prose of n-0c3664b061).

(a) finite and numeric ingredients of the pointwise lower bound through N = v2(11x+32);
(b) a bounded direct search for strict two-arm returns with source clocks e_i <= N, target
    clocks f_i <= FMAX (any permutation), on actual integers x with v > 45(3^b+2);
(c) y = (x-32)/16 on the stated subclass of every shell N >= 13 (rows n=13..16, N=n+4j),
    by direct iteration of the integer orbits.
"""
import math, random, sys
from fractions import Fraction as Fr

def Tg(n, D=1):
    return (3 * n + D) // 2 if n % 2 else n // 2

def T(n):
    return (3 * n + 1) // 2 if n & 1 else n // 2

def v2(n):
    return (n & -n).bit_length() - 1

def phi(x):
    return int(x % 4 != 0 or x % 64 == 40)

def adv(n, k, D=1):
    o = 0
    for _ in range(k):
        o += n % 2
        n = Tg(n, D)
    return n, o

def hit(n, D=11):
    """steps/odds of numerator n (units 1/11) until -38 or 1, or the first repeat."""
    seen = set(); t = o = 0
    while n not in (-38, 1) and n not in seen:
        seen.add(n); t += 1; o += n % 2; n = Tg(n, D)
    return n, t, o

def part_a():
    assert hit(-32) == (1, 8, 1)
    assert hit(-266) == (-38, 13, 7)
    # cycles
    assert [adv(1, k, 11)[0] for k in range(7)] == [1, 7, 16, 8, 4, 2, 1] and adv(1, 6, 11)[1] == 2
    assert [adv(-38, k, 11)[0] for k in range(5)] == [-38, -19, -23, -29, -38] and adv(-38, 4, 11)[1] == 3
    # |A_i| <= 38 and a <= b at every N in 13..400 (numerators of x-arms reflected at X=-32/11)
    for N in range(13, 401):
        A0, a = adv(-32, N, 11)
        A1, b = adv(-266, N, 11)
        b += 2
        assert abs(A0) <= 38 and abs(A1) <= 38 and a <= b, N
    print("a: hit(-32)=(1,8,1), hit(-266)=(-38,13,7); |A_i|<=38 and a<=b for N=13..400 OK")
    # finite enumeration n=1..63
    Q = []
    for n in range(1, 64):
        P = [hit(-n), hit(22 - 9 * n)]
        for i in (0, 1):
            e1, t, o = P[i]; e2, u, w = P[1 - i]
            if (e1, e2) != (-38, 1):
                continue
            Cm = 3 * t - 4 * (o + 2 * i)
            Cp = 2 * u - 6 * (w + 2 * (1 - i))
            if 3 * Cp - 2 * Cm >= 24:
                Q.append((n, i, Cm, Cp))
    print("a: n=1..63 candidates with score>=24:", Q)
    assert Q == [(32, 1, 3, 10)]
    # telescoping inequalities, checked on all starts up to MLIM
    MLIM = 200000
    worst_m = None; worst_l = None; small = []
    for M in range(1, MLIM + 1):
        e, t, o = hit(-M)
        if e == -38:
            if M < 24:
                small.append((M, 3 * t - 4 * o))
            # 3t-4o >= 3 log2(M/38)  <=>  2^(3t-4o) >= (M/38)^3
            lhs = Fr(2) ** (3 * t - 4 * o); rhs = Fr(M, 38) ** 3
            assert lhs >= rhs, M
        elif e == 1:
            # 2t-6o <= 2 log2 L  <=> 2^(2t-6o) <= L^2
            assert Fr(2) ** (2 * t - 6 * o) <= Fr(M) ** 2, M
    print(f"a: for all M<={MLIM}: -M reaching -38 has 3t-4o>=3log2(M/38); -M reaching 1 has 2t-6o<=2log2 M. small starts reaching -38:", small)
    # constants
    assert Fr(61, 24) ** 3 > 16
    assert 6 * math.log2(38 * 9) - 36 < 24 and 16 + 6 * math.log2(38 * 32 / 266) < 34
    assert 38 ** 3 * 2 ** 11 < 483 ** 3 and (483 + 22) / 9 < 64
    assert 38 + Fr(22, 9) + Fr(11, 3) < 45
    print("a: constants OK ((61/24)^3>16, score bounds 14.5<24 and 29.2<34, 38^3*2^11<483^3, 38+22/9+11/3<45)")

def preimages(z, depth, cap=400000):
    """all n with T^depth(n)=z (shortcut map), as a list (bounded)."""
    lev = [z]
    for _ in range(depth):
        nxt = []
        for m in lev:
            nxt.append(2 * m)
            if m % 3 == 2:
                nxt.append((2 * m - 1) // 3)
        lev = nxt
        if len(lev) > cap:
            return None
    return lev

def part_b(FMAX=24, NS=range(13, 19), per=3, seed=3):
    """bounded search for strict two-arm returns with e_i <= N, f_i <= FMAX."""
    rnd = random.Random(seed)
    tested = 0; contacts = 0; strict = 0
    for N in NS:
        b = adv(-266, N, 11)[1] + 2
        r11 = 32 * pow(2, -N, 11) % 11
        cnt = 0
        v = 45 * (3**b + 2) + rnd.randrange(10**6)
        while cnt < per:
            v += 1
            if v % 2 == 0 or v % 11 != r11:
                continue
            x = (2**N * v - 32) // 11
            cnt += 1; tested += 1
            xs = [x, 9 * x + 2]
            # x arm labels by clock, with weighted odd counts
            lab = []
            for i in (0, 1):
                s = xs[i]; o = 2 * i; L = {}
                for e in range(N + 1):
                    L.setdefault(s, (e, o))
                    o += s & 1; s = T(s)
                lab.append(L)
            # candidate y: from a contact of x-arm i at clock e<=N with y-arm j at clock f<=FMAX
            cands = set()
            for i in (0, 1):
                for zval, (e, o) in lab[i].items():
                    for f in range(FMAX + 1):
                        pre = preimages(zval, f)
                        if pre is None:
                            break
                        for Y in pre:
                            if Y > 0:
                                cands.add(Y)
                                if Y % 9 == 2 and Y > 2:
                                    cands.add((Y - 2) // 9)
            cands.discard(x)
            for y in cands:
                ys = [y, 9 * y + 2]
                # first contact of y-arm j with the label set of x-arm i, within FMAX steps
                def contact(i, j):
                    s = ys[j]; o = 2 * j
                    for f in range(FMAX + 1):
                        if s in lab[i]:
                            e, ox = lab[i][s]
                            return e, ox, f, o, s
                        o += s & 1; s = T(s)
                    return None
                for perm in ((0, 1), (1, 0)):
                    c0 = contact(0, perm[0]); c1 = contact(1, perm[1])
                    if not (c0 and c1):
                        continue
                    contacts += 1
                    ok = True
                    for (e, ox, f, oy, s) in (c0, c1):
                        p = ox - oy
                        if s <= 2:
                            ok = False; break
                        first = p + phi(x) - phi(y)
                        if first > 0:
                            continue
                        if first == 0 and phi(y) == phi(x) and (e - f > 0 or (e == f and y < x)):
                            continue
                        ok = False; break
                    if ok:
                        strict += 1
                        print("  STRICT RETURN FOUND", N, x, y, perm, c0, c1)
    print(f"b: {tested} inputs (N=13..18, v>45(3^b+2)), all y with a contact e<=N, f<=FMAX={FMAX}: "
          f"{contacts} two-arm contact pairs, {strict} strict returns")
    return strict

ROWS = [(13, -38, -23, 6, 3, 15, 7395), (14, -19, -29, 7, 2, 5, 27),
        (15, -23, -38, 8, 2, 6, 61), (16, -29, -19, 8, 3, 8, 167)]

def part_c(NMAX=120, per=8, nbig=200, seed=5):
    rnd = random.Random(seed)
    done = 0
    for N in range(13, NMAX + 1):
        n = 13 + (N - 13) % 4
        j = (N - n) // 4
        _, A, C, b, d, k, s = ROWS[n - 13]
        B = b + 3 * j
        # v odd, 2^N v = 32 mod 11, 3^B v = s mod 2^k
        vk = s * pow(3, -B, 2**k) % 2**k
        r11 = 32 * pow(2, -N, 11) % 11
        mod = 11 * 2**k
        base = next(vk + 2**k * t for t in range(11) if (vk + 2**k * t) % 11 == r11)
        vs = [base + mod * t for t in range(per)] + [base + mod * rnd.getrandbits(300) for _ in range(2)]
        for v in vs:
            assert v & 1
            x = (2**N * v - 32) // 11
            assert v2(11 * x + 32) == N and x % 2048 == 928
            y = (x - 32) // 16
            assert y > 0 and y % 64 == 56 and phi(y) == 0 and phi(x) == 0
            lx, ox = adv(x, 8); ly, oy = adv(y, 4)
            assert lx == ly and ox == oy == 1 and lx > 2, (N, v)
            hx, ohx = adv(9 * x + 2, N + k); hy, ohy = adv(9 * y + 2, N - 4 + k)
            assert hx == hy and ohx == ohy and hx > 2, (N, v, hx, hy, ohx, ohy)
            # stated intermediate numerators
            Z = 3**B * v
            assert 11 * adv(9 * x + 2, N)[0] == A + 3**d * Z
            assert 11 * adv(9 * y + 2, N - 4)[0] == C + Z
            done += 1
    print(f"c: y=(x-32)/16 pays (low 8/4 steps one odd each, high N+k/N-4+k equal odds, contacts>2, "
          f"Phi(x)=Phi(y)=0, 4 steps saved on both arms) on {done} inputs, N=13..{NMAX}")

if __name__ == "__main__":
    part_a()
    part_c()
    part_b(FMAX=int(sys.argv[1]) if len(sys.argv) > 1 else 22)
