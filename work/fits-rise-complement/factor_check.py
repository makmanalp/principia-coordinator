"""Independent pointwise check of within-rise contacts on actual Fits N buyers and of the
-1 negative-basin factorisation.  Written from the statements (n-ee51923d36 quantifiers),
not from the author's solver.  Stdlib only."""
import sys
K = 196609

def T(x: int) -> int:
    return (3 * x + 1) // 2 if x % 2 else x // 2

def buyer(N: int, r: int, d: int) -> int:
    H = 4 * N + 102
    M = 3 ** (N + 5)
    w = ((17 + 243 * r) * pow(2, -(H - 2), M)) % M       # 17+243k = 2^(H-2) w  (4N+100 = H-2)
    assert 1 <= w < M
    k = (2 ** (H - 2) * w - 17) // 243
    assert 17 + 243 * k == 2 ** (H - 2) * w and k % 3 ** d == r % 3 ** d
    return k

def contacts(N: int, k: int, mode: str):
    """all first-crossing within-budget contacts T^p y = T^j U, K y <= B, cost max(p,j) or p+j <= P."""
    B = 10 + 144 * k; U = 9 * B - 1
    P = (3 ** (N + 4) // (9 * K)).bit_length() - 1
    out = []
    Z = U
    for j in range(P + 1):
        top = P - j if mode == "sum" else P
        stack = [(Z, 0, "")]
        while stack:
            x, p, word = stack.pop()
            if p > 0 and K * x <= B:
                out.append((j, p, word, x)); continue
            if p == top: continue
            # prune: even all-I cannot reach x <= B/K
            if x * 2 ** (top - p) > (B // K + 1) * 3 ** (top - p): continue
            stack.append((2 * x, p + 1, word + "D"))
            if x % 3 == 2: stack.append(((2 * x - 1) // 3, p + 1, word + "I"))
        Z = T(Z)
    # forward replay of every contact
    for j, p, word, y in out:
        z = y
        for _ in range(p): z = T(z)
        zu = U
        for _ in range(j): zu = T(zu)
        assert z == zu, (j, p)
    return P, out

def factor(N: int, k: int, j: int, word: str, y: int):
    """split word (read backward from Z_j) into W2 (first j-2 I's, -1 basin) and W1."""
    H = 4 * N + 102; B = 10 + 144 * k; X = (27 * B + 2) // 4
    c = j - 2
    if c <= 0: return None
    cnt = 0; v = 0; xact = None; E2 = 0
    for i, L in enumerate(word):
        if L == "D": v = 2 * v - 1; E2 += 1
        else:
            assert v % 3 == 0, "W2 not valid at -1"
            v = 2 * v // 3; cnt += 1
        if cnt == c:
            y2 = v - 1
            # actual integer after i+1 backward letters from Z_j
            zu = 9 * B - 1
            for _ in range(j): zu = T(zu)
            z = zu
            for LL in word[: i + 1]:
                z = 2 * z if LL == "D" else (2 * z - 1) // 3
            assert z == 2 ** E2 * X + y2, "cut point identity fails"
            w1 = word[i + 1:]
            b1 = w1.count("I"); p1 = len(w1)
            price = 27 * K * 2 ** (E2 + p1) <= 4 * 3 ** b1
            return dict(E2=E2, y2=y2, b1=b1, p1=p1, depth=b1 - 5, price=price, Kyb=K * y <= B)
    raise AssertionError("fewer than j-2 I's")

if __name__ == "__main__":
    cases = [(47, 15172161558099567409483, 47, "sum"), (47, 107632307067542027431, 44, "max"),
             (47, 574, 6, "max")]
    for N, r, d, mode in cases:
        k = buyer(N, r, d)
        P, out = contacts(N, k, mode)
        print(f"N={N} r={r} d={d} mode={mode} P={P} contacts={len(out)}")
        for j, p, word, y in sorted(out)[:8]:
            print("  j", j, "p", p, "b", word.count("I"), "word", word[:40] + ("..." if len(word) > 40 else ""),
                  factor(N, k, j, word, y))
