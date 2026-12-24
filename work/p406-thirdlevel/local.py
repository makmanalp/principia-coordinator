"""Exhaustive local checks of the sign test in n-25d9732e9b section 2 (stdlib, exact integers).

Written from the statement, not from the note's argument. Bounds fixed in advance:
E in [-200, 200], odd x in [1, 99], letters as stated. Each check prints counts and the first witness.
"""

from itertools import product

LET = (1, 2, 4)
ERANGE = range(-200, 201)


def no_jump_offwrap(letters: tuple[int, ...], c: int = 1) -> list[tuple]:
    """E_j <= -1 and 2^b E_T = 3E + cC, b in {1,2}: witnesses with E_T > 0."""
    bad = []
    for f in product(letters, repeat=3):
        C = f[0] - 2 * f[1] + f[2]
        for E in ERANGE:
            if E > -1:
                continue
            for b in (1, 2):
                num = 3 * E + c * C
                if num % (1 << b) == 0 and num > 0:
                    bad.append((f, E, b, num >> b))
    return bad


def wrap_triples() -> list[tuple[int, int, int]]:
    """Wrap triples: (F_{K-2}, F_{K-1}, 2F_0) and (F_{K-1}, 2F_0, 2F_1). F_0 = 4 (rank 0 is i = 0, height 0);
    F_1 is the letter at RANK 1 (any of 1,2,4, so 2F_1 in {2,4,8}); F_{K-2}, F_{K-1} in {2,4} since J < K-2."""
    out = []
    for p, q in product((2, 4), repeat=2):
        out.append((p, q, 8))  # j = K-2
    for q, r in product((2, 4), (2, 4, 8)):
        out.append((q, 8, r))  # j = K-1
    return out


def no_jump_wrap(b: int) -> list[tuple]:
    """At a wrap triple, Y's even so E even. 2^b E_T = 3E + C. Witnesses E <= -2 (even) with E_T > 0."""
    bad = []
    for f in wrap_triples():
        C = f[0] - 2 * f[1] + f[2]
        for E in ERANGE:
            if E > -1 or E % 2:
                continue
            num = 3 * E + C
            if num % (1 << b) == 0 and num > 0:
                bad.append((f, E, b, num >> b))
    return bad


def regular_three_divides() -> list[tuple]:
    """Regular triples in {2,4}^3 with 3 | C but letters not all equal."""
    return [f for f in product((2, 4), repeat=3) if (f[0] - 2 * f[1] + f[2]) % 3 == 0 and len(set(f)) > 1]


def zero_test(odd_only: bool, c: int = 1) -> list[tuple]:
    """Regular triple letters F in {2,4}^3, Y = F x; E = Y0 - 2Y1 + Y2 = 0; witness if 2^b E_T = cC > 0 for b in {1,2}."""
    xs = range(1, 100, 2) if odd_only else range(1, 100)
    bad = []
    for f in product((2, 4), repeat=3):
        C = f[0] - 2 * f[1] + f[2]
        if c * C <= 0:
            continue
        for x0, x1, x2 in product(xs, repeat=3):
            if f[0] * x0 - 2 * f[1] * x1 + f[2] * x2 == 0:
                for b in (1, 2):
                    if (c * C) % (1 << b) == 0:
                        bad.append((f, (x0, x1, x2), b, (c * C) >> b))
                        break
                if len(bad) > 3:
                    return bad
    return bad


def exceptional_spread(K: int, J: int) -> int:
    """Max circular distance between two exceptional ranks {-2,-1,0..J} mod K."""
    ex = [(-2) % K, (-1) % K] + list(range(J + 1))
    best = 0
    for a in ex:
        for e in ex:
            d = (a - e) % K
            best = max(best, min(d, K - d))
    return best


def main() -> None:
    w = no_jump_offwrap(LET)
    print("O4 no-jump off wrap, letters {1,2,4}, c=1: witnesses", len(w), w[:1])
    Cs = sorted({f[0] - 2 * f[1] + f[2] for f in product(LET, repeat=3)})
    print("   C values over {1,2,4}^3:", Cs)
    print("O5 wrap triples:", wrap_triples())
    print("   wrap C values:", [f[0] - 2 * f[1] + f[2] for f in wrap_triples()])
    w2 = no_jump_wrap(2)
    print("O5 no-jump at wrap with b=2: witnesses", len(w2), w2[:1])
    allw = []
    for f in product((2, 4, 8), repeat=3):
        C = f[0] - 2 * f[1] + f[2]
        allw += [(f, E) for E in ERANGE if E <= -2 and E % 2 == 0 and 3 * E + C > 0 and (3 * E + C) % 4 == 0]
    print("O5' same over all of {2,4,8}^3 with b=2:", len(allw), allw[:1])
    print("O2 regular triples with 3|C, not constant:", regular_three_divides())
    z = zero_test(odd_only=True)
    print("O6 zero test, x odd, c=1: witnesses", len(z), z[:1])
    sp = [exceptional_spread(K, J) for K, J in ((50, 0), (50, 5), (97, 20))]
    print("O3 exceptional spread (expect J+2):", sp)
    print("--- broken inputs (must produce witnesses) ---")
    wb = no_jump_wrap(1)
    print("CTRL wrap with b=1 instead of 2:", len(wb), wb[:2])
    w8 = no_jump_offwrap((1, 2, 4, 8))
    print("CTRL letters {1,2,4,8} off wrap without halving:", len(w8), w8[:1])
    for c in (5, 7, 11, 13):
        wc = no_jump_offwrap(LET, c=c)
        print(f"CTRL 3x+{c} world (C -> cC): no-jump witnesses", len(wc), wc[:1])
    zc = zero_test(odd_only=True, c=5)
    print("   zero test in 3x+5 world (expected still fine):", len(zc))
    zb = zero_test(odd_only=False)
    print("CTRL zero test with x allowed even:", len(zb), zb[:1])


if __name__ == "__main__":
    main()
