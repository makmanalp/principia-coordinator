"""Sanity check of n-1c29e36b2f at H = 3 (s = 9, m = 7, u = 1, h = 18): source word 1^6 2 1^b 2 1 + no-22 continuation,
x = -1 - 2^(1-s) mod 3^(2s).  Exact inverse trees of X_r: least overrun j with a strictly cheaper start (price 2^F/3^(r+j)
< 2^E/3^r), and the explicit companion y = 2^(2s)(2^s(x+1)+2)/3^(2s) - 1.  Computed, stdlib; nothing Lean-checked."""
from __future__ import annotations
import math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from uc import tree, v2  # noqa: E402

def odd_path(x, n):
    X, e = [x], []
    for _ in range(n):
        t = 3 * X[-1] + 1
        k = v2(t); e.append(k); X.append(t >> k)
    return X, e

H, s = 3, 9
m, h = s - 2, 2 * s
M3 = 3 ** h
c3 = (-1 - pow(2, -(s - 1), M3)) % M3  # -1 - 2^(1-s)
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
for b, cont in ((1, [1, 2, 1, 1, 2, 1]), (2, [1, 1, 2, 1, 2, 1, 1]), (1, [1, 2, 1, 2, 1, 2, 1, 1, 2])):
    word = [1] * (m - 1) + [2] + [1] * b + [2] + cont
    assert not any(p == q == 2 for p, q in zip(word, word[1:])) and word[0] == 1
    E, r = sum(word), len(word)
    M2 = 1 << (E + 1)
    a = 1
    for e in reversed(word):
        a = ((a << e) - 1) * pow(3, -1, M2) % M2
    # CRT: x = a mod 2^(E+1), x = c3 mod 3^h, plus a random lift
    x = (a + M2 * ((c3 - a) * pow(M2, -1, M3) % M3)) % (M2 * M3) + M2 * M3 * rng.randrange(1, 1 << 20)
    X, e = odd_path(x, r)
    assert e == word and x % 27 == 1
    n = m + b + 2
    y = (2 ** h * (2 ** s * (x + 1) + 2)) // 3 ** h - 1
    assert (2 ** h * (2 ** s * (x + 1) + 2)) % 3 ** h == 0
    Yp, fy = odd_path(y, n + h)
    priceok = 2 ** sum(fy) * 3 ** n == 2 ** (sum(word[:n]) + s + h) * 3 ** 0 * 3 ** n // 3 ** 0
    print(f"b={b} word={''.join(map(str, word))} r={r} x~2^{x.bit_length()} y<x: {y < x}  S^(n+h) y = X_n: {Yp[-1] == X[n]}"
          f"  E_(n+h)(y) - E_n(x) = {sum(fy) - sum(word[:n])} (s+h = {s + h})")
    least = None
    found_y = False
    for j in range(1, h + 1):
        bud = math.floor(E + j * math.log2(3) - 1e-12)
        hits = [(F, z) for z, F, fw in tree(X[-1], r + j, bud) if 2 ** F < 2 ** E * 3 ** j]
        if hits and least is None:
            least = (j, len(hits), min(hits)[0] - E)
        if j == h:
            found_y = any(z == y for _, z in hits)
            print(f"   at overrun {h}: {len(hits)} strictly cheaper starts; explicit y among them: {found_y}")
    print(f"   least overrun with a strictly cheaper start: {least} (overrun, count, F-E); none at j <= {H}: {least[0] > H}")
