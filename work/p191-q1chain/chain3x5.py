"""The (Q1') chain in 3x+5: which link fails, with exact witnesses (Pandoro191, stdlib, exact).

Checks (all exact integers / Fractions):
  C1 conjugation: the K-structure of 3x+1 (branches, 5/3 core transducer, the 7 charts) is carried to 3x+5 by x -> 5x.
  C2 K has no positive periodic point: fixed points of f_W, W in {12,21}^q, q <= Q, lie in d*[-7,-5].
  C3 fates in 3x+5 for 1 <= m <= N: least start not reaching 1 is m = 3; Descent(3) is false.
  C4 words of the witnesses (3, 19, 23): none lies in K.
  C5 a genuine companion in 3x+5: cycle 23 (word 122) tracked by cycle 19 (word 113) with Y = X - 4.
  C7 3x-1: the least non-1 start is the centre 5 = -5d, with word a^inf in K.
  C6 negative controls: 3x+1 has no failing start <= N; a mutated companion state (c = 3) fails the Check identity.
"""

from fractions import Fraction as Fr
from itertools import product

N = 20000  # fate range, fixed in advance
Q = 10  # max blocks for periodic points of K


def step(x: int, d: int) -> tuple[int, int]:
    """Odd map T_d on an odd x: returns (T_d x, letter)."""
    y = 3 * x + d
    e = 0
    while y % 2 == 0:
        y //= 2
        e += 1
    return y, e


def fate(m: int, d: int, cap: int = 10**6) -> int:
    """Least element of the cycle reached by the Collatz-type map n/2, 3n+d (all starts, even ones included)."""
    seen: dict[int, int] = {}
    n, i = m, 0
    while n not in seen:
        seen[n] = i
        n = n // 2 if n % 2 == 0 else 3 * n + d
        i += 1
        assert i < cap
    cyc = [k for k, j in seen.items() if j >= seen[n]]
    return min(cyc)


def f(e: int, t: Fr, d: int) -> Fr:
    """Inverse branch f_e(t) = (2^e t - d)/3 in world 3x+d."""
    return (2**e * t - d) / 3


def fW(word: list[int], t: Fr, d: int) -> Fr:
    for e in reversed(word):
        t = f(e, t, d)
    return t


def affine_of_word(word: list[int], d: int) -> tuple[Fr, Fr]:
    """f_W(t) = s t + c exactly."""
    c0 = fW(word, Fr(0), d)
    s = fW(word, Fr(1), d) - c0
    return s, c0


def odd_word(x: int, d: int, n: int) -> list[int]:
    out = []
    for _ in range(n):
        x, e = step(x, d)
        out.append(e)
    return out


def in_K_prefix(word: list[int]) -> bool:
    """Is some shift-by-0-or-1 parse of the word a concatenation of 12 and 21 (on complete blocks)?"""
    for off in (0, 1):
        w = word[off:]
        w = w[: len(w) - len(w) % 2]
        if all((w[i], w[i + 1]) in ((1, 2), (2, 1)) for i in range(0, len(w), 2)):
            return True
    return False


def main() -> None:
    # C1 conjugation: T_5(5x) = 5 T_1(x) on odd rationals; f^{(5)}_e(5t) = 5 f^{(1)}_e(t).
    for e, t in product(range(1, 6), [Fr(-5), Fr(-7), Fr(-101, 17), Fr(3, 7)]):
        assert f(e, 5 * t, 5) == 5 * f(e, t, 1)
    fa5, fb5 = affine_of_word([1, 2], 5), affine_of_word([2, 1], 5)
    assert fa5 == (Fr(8, 9), Fr(-25, 9)) and fb5 == (Fr(8, 9), Fr(-35, 9))
    # fixed points (centres) -25, -35
    assert fW([1, 2], Fr(-25), 5) == -25 and fW([2, 1], Fr(-35), 5) == -35
    # 5/3 core transducer in 3x+5: G0(x) = (5x+70)/3, G1(x) = (10x+145)/3 (conjugates of (5x+14)/3, (10x+29)/3)
    G0 = lambda x: (5 * x + 70) / 3  # noqa: E731
    G1 = lambda x: (10 * x + 145) / 3  # noqa: E731
    for t in [Fr(k, 7) for k in range(-50, 50, 3)]:
        assert G0(fW([1, 2], t, 5)) == fW([1, 1], G1(t), 5)
        assert G0(fW([2, 1], t, 5)) == fW([2, 1], G0(t), 5)
        assert G1(fW([1, 2], t, 5)) == fW([2, 1], G1(t), 5)
        assert G1(fW([2, 1], t, 5)) == fW([3, 1], G0(t), 5)
    print("C1 PASS: branches (8t-25)/9, (8t-35)/9, centres -25, -35; 5/3 core transducer holds in 3x+5 (scaled)")

    # C2: K's periodic points are negative, in d*[-7,-5]
    for d in (1, 5):
        lo, hi, cnt = Fr(10**9), Fr(-(10**9)), 0
        for q in range(1, Q + 1):
            for blocks in product(((1, 2), (2, 1)), repeat=q):
                w = [e for b in blocks for e in b]
                s, c = affine_of_word(w, d)
                p = c / (1 - s)
                lo, hi, cnt = min(lo, p), max(hi, p), cnt + 1
        assert -7 * d <= lo and hi <= -5 * d
        print(f"C2 PASS d={d}: {cnt} periodic points of K (q<={Q}) all in [{lo}, {hi}] subset of [{-7 * d}, {-5 * d}]")

    # C3: fates in 3x+5
    fates = {m: fate(m, 5) for m in range(1, N + 1)}
    bad = [m for m in fates if fates[m] != 1]
    print(f"C3: 3x+5 cycle classes (least cycle member: least start) for m<={N}:",
          {c: min(m for m in fates if fates[m] == c) for c in sorted(set(fates.values()))})
    assert bad[0] == 3 and fates[1] == fates[2] == 1
    no_descent = [m for m in bad if not any(fates[z] != 1 for z in range(1, m))]
    assert no_descent == [3]
    print("C3 PASS: least start not reaching 1 is m=3 (-> cycle 19); every z<3 reaches 1, so Descent(3) is false;"
          f" it is the only m<={N} without Descent")

    # C4: words
    for m in (3, 19, 23, 187, 347):
        w = odd_word(m, 5, 24)
        print(f"C4: word of {m}: {''.join(map(str, w))}  in K: {in_K_prefix(w[4:])}")
        assert not in_K_prefix(w[4:])

    # C5: companion between cycles 23 (122) and 19 (113) in 3x+5
    def run(x: int, word: list[int]) -> int:
        for e in word:
            y, l = step(x, 5)
            assert l == e, (x, word)
            x = y
        return x

    sU, cU = affine_of_word([1, 2, 2], 5)  # f_122
    sV, cV = affine_of_word([1, 1, 3], 5)  # f_113
    # forward maps: X' = (27X + C)/32 with C = 32*(-cU)/... ; use exact forward form
    C = 2**5 * 23 - 27 * 23  # = offset(122) in 3x+5 from the cycle
    G = 2**5 * 19 - 27 * 19  # = offset(113)
    assert (C, G) == (115, 95)
    a, b, c, dd = 1, 0, 4, 1  # Rel: dd*Y + c = a*X + b, i.e. Y = X - 4
    # Check identity (polynomial in X): if 32X' = 27X + C and 32Y' = 27Y + G and Y = X - 4 then Y' = X' - 4
    ok = all(Fr(27 * (X - 4) + G, 32) == Fr(27 * X + C, 32) - 4 for X in range(-50, 50))
    assert ok and run(23, [1, 2, 2]) == 23 and run(19, [1, 1, 3]) == 19
    X, Y = 23, 19
    for _ in range(5):
        X, Y = run(X, [1, 2, 2]), run(Y, [1, 1, 3])
        assert dd * Y + c == a * X + b and Y % 2 == 1 and Y > 4
    print("C5 PASS: 3x+5 companion Y = X - 4 at period cuts (u=122 on 23, v=113 on 19), Check identity holds for all X;"
          " z=19 < m=23, bounded, never 1: Descent(23) holds through a genuine (non-merging) companion")

    # C7: 3x-1 (sign flips): the least start not reaching 1 is the centre -5d = 5, word (12)^inf = a^inf, inside K
    fm = {m: fate(m, -1) for m in range(1, 200)}
    m1 = min(m for m in fm if fm[m] != 1)
    w = odd_word(m1, -1, 20)
    assert m1 == 5 and fW([1, 2], Fr(5), -1) == 5 and in_K_prefix(w) and w[:2] == [1, 2]
    print(f"C7 PASS: 3x-1 least non-1 start m=5 = -5d, word {''.join(map(str, w))} lies in K (a^inf):"
          " the K-cover itself fails there, so the route must use the sign of d")

    # C6 negative controls
    f1 = [m for m in range(1, N + 1) if fate(m, 1) != 1]
    assert f1 == []
    print(f"C6a PASS: 3x+1 has no start <= {N} failing to reach 1 (the check is world-sensitive)")
    c_bad = 3
    broken = all(Fr(27 * (X - c_bad) + G, 32) == Fr(27 * X + C, 32) - c_bad for X in range(-50, 50))
    assert not broken
    print(f"C6b PASS: mutated state c={c_bad} (Y = X - 3) fails the Check identity, witness X=0: "
          f"{Fr(27 * (0 - c_bad) + G, 32)} != {Fr(C, 32) - c_bad}")


if __name__ == "__main__":
    main()
