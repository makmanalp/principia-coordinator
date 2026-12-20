"""Exact checks of B_k drafts R2, R5, R7 (Pandoro226)."""
from fractions import Fraction as Fr
from math import gcd


def N(P: int, K: int) -> int:
    return sum(3 ** (K - 1 - i) * 2 ** (i * P // K) for i in range(K))


def r2() -> None:
    for P, K in [(8, 5), (27, 17), (46, 29), (65, 41), (485, 306)]:
        print("R2", P, K, gcd(N(P, K), 2**P - 3**K))
    bad = []
    cnt = 0
    for K in range(1, 61):
        for P in range(1, 61):
            if gcd(P, K) == 1 and 3**K != 2**P:
                cnt += 1
                if gcd(N(P, K), 2**P - 3**K) != 1:
                    bad.append((P, K))
    print("R2 sweep", cnt, "pairs, failures", bad)


def act(w: str, x):
    for c in w:
        x = x / 2 if c == "0" else (3 * x + 1) / 2
    return x


def r5() -> None:
    S = lambda x: (11 * x - 13) / Fr(9)
    pairs = [("01", "10"), ("101", "011"), ("100101101", "010111001"),
             ("1001010101", "0101111000"), ("00111100101", "11110000011"),
             ("001110100101", "111101000001"), ("00101100100101", "11101001010000")]
    for u, v in pairs:
        # both sides affine in x: check at two points
        ok = all(S(act(u, Fr(x))) == act(v, S(Fr(x))) for x in (0, 1, 7))
        print("R5", u, v, ok)


def det(M):
    # Bareiss fraction-free
    M = [row[:] for row in M]
    n = len(M)
    sign, prev = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    M[k], M[i] = M[i], M[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]


def r7() -> None:
    x, word = 187, []
    seen = x
    while True:
        if x % 2:
            word.append(1); x = (3 * x + 5) // 2
        else:
            word.append(0); x //= 2
        if x == seen:
            break
    P, K = len(word), sum(word)
    t = [i for i, b in enumerate(word) if b]
    print("R7 counts", P, K, "".join(map(str, word)))
    tt = lambda m: t[m % K] + P * (m // K)
    M = [[2 ** tt(i + j) for j in range(K)] for i in range(K)]
    d = det(M)
    print("R7 det", d, "mod 1015513 =", d % 1015513, "D =", 2**P - 3**K)
    # also from rotations starting at other odd dates
    for s in range(K):
        t2 = [tt(s + m) - tt(s) for m in range(K)]
        tt2 = lambda m: t2[m % K] + P * (m // K)
        M2 = [[2 ** tt2(i + j) for j in range(K)] for i in range(K)]
        assert det(M2) % 1015513 == 0, s
    print("R7 all rotations divisible")


r2(); r5(); r7()
