"""Exact finite checks on the Hydra-function family (Antihydra = seed 8).

H(h) = floor(3h/2) = h + (h >> 1) on all of Z.  Counter rule "AH": +2 at even h, -1 at odd h,
halt when the counter reaches -1.  tau(n) = number of steps to halt from seed n (None if not
within the horizon).  Everything here is exact integer / Fraction arithmetic, stdlib only.
Statements checked are restated from: bbchallenge wiki (Antihydra, Hydra function), and
M. Slitni, "Two cousins of the Collatz problem" (Zenodo 10.5281/zenodo.24537682), Section 15.
Their code was not run.  Usage: python3 -I family.py
"""
from __future__ import annotations

import math
from fractions import Fraction


def H(h: int) -> int:
    return h + (h >> 1)  # Python >> floors, so this is floor(3h/2) for negative h too


def tau(n: int, horizon: int, up: int = 2, down: int = 1, flip: bool = False) -> int | None:
    """Steps until the counter hits -1.  flip=False: +up at even, -down at odd (Antihydra rule).
    flip=True: +up at odd, -down at even (Hydra rule)."""
    c = 0
    h = n
    for t in range(1, horizon + 1):
        even = (h & 1) == 0
        if even != flip:
            c += up
        else:
            c -= down
            if c < 0:
                return t
        h = H(h)
    return None


def parity_word(n: int, J: int) -> tuple[int, ...]:
    out = []
    h = n
    for _ in range(J):
        out.append(h & 1)
        h = H(h)
    return tuple(out)


def p_walk(J: int) -> list[Fraction]:
    """p_j = P(fair walk with steps +2,-1 from 0 reaches -1 within j steps), j = 0..J."""
    dist = {0: Fraction(1)}
    dead = Fraction(0)
    out = [dead]
    for _ in range(J):
        nd: dict[int, Fraction] = {}
        for c, w in dist.items():
            nd[c + 2] = nd.get(c + 2, 0) + w / 2
            if c == 0:
                dead += w / 2
            else:
                nd[c - 1] = nd.get(c - 1, 0) + w / 2
        dist = nd
        out.append(dead)
    return out


def main() -> None:
    # 1. reflection: H(1-h) = 1 - H(h), parity flips.
    assert all(H(1 - h) == 1 - H(h) for h in range(-20000, 20001))
    print("1. reflection H(1-h) = 1-H(h) on |h| <= 20000: OK (so seed 1-n has the complemented parity word of seed n)")
    # consequence: Hydra (seed 3, Hydra rule) == Antihydra rule at seed -2; Antihydra == Hydra rule at seed -7
    for n in list(range(-300, 301)):
        assert tau(n, 400, flip=False) == tau(1 - n, 400, flip=True)
    assert parity_word(-2, 2000) == tuple(1 - p for p in parity_word(3, 2000))
    assert parity_word(-7, 2000) == tuple(1 - p for p in parity_word(8, 2000))
    print("   tau_AH(n) == tau_Hydra-rule(1-n) for |n| <= 300 (horizon 400); words of -2 vs 3 and -7 vs 8 complementary on 2000 terms: OK")
    # Hydra wiki trajectory C(3,0) -> C(6,2) -> C(12,1) -> C(21,0) -> C(33,2) -> C(51,4) -> C(78,6):
    # in H-coordinates b_n = a_n/3 + 2: 3,4,6,9,13,19,28 ; counter 0,2,1,0,2,4,6
    h, c, hs, cs = 3, 0, [], []
    for _ in range(7):
        hs.append(h); cs.append(c)
        c += 2 if h & 1 else -1
        h = H(h)
    assert [3 * (x - 2) for x in hs] == [3, 6, 12, 21, 33, 51, 78] and cs == [0, 2, 1, 0, 2, 4, 6], (hs, cs)
    print("   Hydra wiki trajectory C(3,0)..C(78,6) reproduced from seed 3 with a = 3(h-2): OK")

    # 2. parity bijection mod 2^J and shift law h_t(n + 2^J m) = h_t(n) + 3^t 2^(J-t) m
    for J in range(1, 15):
        words = {parity_word(n, J) for n in range(2**J)}
        assert len(words) == 2**J
    for n in range(0, 50):
        for J in (3, 7, 12):
            for m in (-3, 1, 5):
                h1, h2 = n, n + 2**J * m
                for t in range(J + 1):
                    assert h2 - h1 == 3**t * 2 ** (J - t) * m
                    h1, h2 = H(h1), H(h2)
    print("2. parity bijection Z/2^J -> {0,1}^J for J <= 14, and the shift law: OK")
    # negative control: the map floor(3h/2)+h%2 (= ceil) keeps the bijection; the map 2h+ (h&1) loses it
    bad = {tuple(((2 * n + (n & 1)) >> i) & 1 for i in range(1)) for n in range(4)}
    G = lambda h: h + 2 * (h >> 1)  # multiplier 2 on the quotient: not a bijection on parity words
    def pw(n, J):
        o = []
        for _ in range(J):
            o.append(n & 1); n = G(n)
        return tuple(o)
    assert len({pw(n, 6) for n in range(64)}) < 64
    print("   negative control (h -> h + 2*floor(h/2), even multiplier): bijection fails, as it must")

    # 3. halting densities p_J: walk DP vs exhaustive classes
    p = p_walk(60)
    for J in (6, 12, 18):
        halted = sum(1 for n in range(2**J) if tau(n, J) is not None)
        assert Fraction(halted, 2**J) == p[J], (J, halted)
    r = (math.sqrt(5) - 1) / 2
    print(f"3. halted share of classes mod 2^J equals walk p_J exactly for J = 6, 12, 18; "
          f"p6 = {float(p[6]):.6f}, p18 = {float(p[18]):.6f}, p60 = {float(p[60]):.6f}, limit r = {r:.6f}")
    # gambler's-ruin formula: P(ever reach -1 from counter a) = r^(a+1): check recurrence P(a) = (P(a-1)+P(a+2))/2
    assert abs(r**3 - 2 * r + 1) < 1e-12
    print(f"   r solves r^3 - 2r + 1 = 0 (r = (sqrt5-1)/2); log10 r = {math.log10(r):.9f}")
    for a, src in ((1073720884, "2^31 rule steps, mxdys / Ligocki 2024, arXiv:2509.12337"), (2**37, "'a exceeds 2^37' after 2^38 rule steps, wiki")):
        l = (a + 1) * math.log10(r)
        e = math.floor(l)
        print(f"   r^({a}+1) = {10 ** (l - e):.3f}e{e}   [{src}]")

    # 4. named seeds
    print(f"4. tau(8) > 10^5: {tau(8, 100000) is None};  tau(16) = {tau(16, 100)};  "
          f"small halting seeds n<=40: {[(n, tau(n, 3000)) for n in range(2, 41) if tau(n, 3000) is not None]}")
    alive = [n for n in range(2, 41) if tau(n, 3000) is None]
    print(f"   seeds 2..40 alive after 3000 steps: {alive}")
    pw2 = [m for m in range(1, 41) if tau(2**m, 3000) is not None]
    print(f"   powers 2^m, m<=40, that halt within 3000 steps: m in {pw2}")
    # explicit halting class (Slitni Lemma 15.23): counter a, 2^(a+1) | h-1  => halts after exactly a+1 rules
    for a in range(0, 12):
        for k in range(1, 40):
            h = 1 + 2 ** (a + 1) * k
            c = a
            steps = 0
            while True:
                steps += 1
                if h & 1:
                    c -= 1
                    if c < 0:
                        break
                else:
                    c += 2
                h = H(h)
            assert steps == a + 1
    print("   explicit halting class: counter a and 2^(a+1) | h-1 halts after exactly a+1 rules (a<12, k<40): OK")
    # every progression has a halting seed (Slitni Lemma 15.20), counter 0, small moduli
    for M in range(1, 40):
        for b0 in range(M):
            assert any(tau(b0 + M * m, 200) is not None for m in range(1, 4000)), (M, b0)
    print("   every class b0 mod M (M < 40) contains a halting seed (found with m < 4000, horizon 200): OK")

    # 5. two-place identity: sum e_i (2/3)^i with e_i = [h_i even]; real value 3(K - (n-1)), 2-adic value -3(n-1)
    n = 8
    N = 400
    e = [1 - x for x in parity_word(n, N)]
    real = sum(Fraction(e[i] * 2**i, 3**i) for i in range(N))
    K = (n - 1) + real / 3
    mod = 2**120
    inv3 = pow(3, -1, mod)
    two = sum(e[i] * pow(2, i, mod) * pow(inv3, i, mod) for i in range(N)) % mod
    assert two == (-3 * (n - 1)) % mod
    print(f"5. seed 8: K = {float(K):.15f} (wiki/Slitni 7.864177262056619); sum e_i (2/3)^i = {float(real):.5f} in R and = -21 mod 2^120 in Z_2: OK")
    u = n - 1
    for t in range(300):
        assert u == math.floor(K * Fraction(3, 2) ** t) or t > 200  # K truncated at 400 terms: exact for small t
        u = (3 * u + e[t]) // 2
    # negative control for the 2-adic value: flip one early parity bit
    e2 = e[:]; e2[5] ^= 1
    two2 = sum(e2[i] * pow(2, i, mod) * pow(inv3, i, mod) for i in range(N)) % mod
    assert two2 != (-21) % mod
    print("   u_t = floor(K (3/2)^t) for t <= 200: OK; negative control (one parity flipped) breaks the 2-adic identity: OK")

    # 6. rational seeds: world q (seeds p/q, q odd) = map p -> (3p - q*[p odd])/2 ; periodic points P/(3^J-2^J) in [0,1]
    def Hq(pp: int, q: int) -> int:
        return (3 * pp - (q if pp & 1 else 0)) // 2
    assert Hq(2, 5) == 3 and Hq(3, 5) == 2
    cyc = []
    for J in range(1, 9):
        q = 3**J - 2**J
        for word in range(2**J):
            bits = [(word >> i) & 1 for i in range(J)]
            P = sum(bits[i] * 2**i * 3 ** (J - 1 - i) for i in range(J))
            x = P
            for i in range(J):
                assert (x & 1) == bits[i]
                x = Hq(x, q)
            assert x == P and 0 <= P <= q
            cyc.append((J, P, q))
    ints = sorted({Fraction(P, q) for J, P, q in cyc if P % q == 0})
    print(f"6. all {len(cyc)} periodic parity words of length <= 8 give the cycle point P/(3^J-2^J) in [0,1]; "
          f"integer ones: {ints} (so 0 and 1 are the only integer periodic points); 2/5 <-> 3/5 is the alternating 2-cycle (never halts)")


if __name__ == "__main__":
    main()
