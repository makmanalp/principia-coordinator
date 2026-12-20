"""Build k whose below-60 event words all have a large peak (k-uniform obstruction).

Word = ascent (Ddet, Adet)^a Ddet  [q = 0, valid for every V0 = 1 mod 3]
       then A1 steps with chosen q_i, each landing on type A, the last one landing below V0.
V_j = (2^T_j V0 - b_j) / 3^Q_j; each step's conditions pin V0 mod 3^(Q_j+1); CRT with
V0 = 328 mod 1152 gives the least k.  The word is then replayed with model.replay (exact).
"""

from __future__ import annotations

import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from model import replay  # noqa: E402

AB = {"A1": (1, lambda q: (2 ** (q + 1), 2**q)), "Ddet": (2, lambda q: (4, 2)),
      "Adet": (4, lambda q: (16, 10)), "A2": (2, lambda q: (2 ** (q + 2), 2 ** (q + 1))),
      "A3": (3, lambda q: (2 ** (q + 3), 7 * 2**q))}
TYPE = {"A1": 2, "Ddet": 1, "Adet": 2, "A2": 2, "A3": 2}  # type V must have to take the move


def least_k(word: list[tuple[str, int]]) -> int | None:
    t = qq = b = 0
    conds: list[tuple[int, int]] = []  # V0 = r mod 3^e
    for j, (name, q) in enumerate(word):
        _, f = AB[name]
        a, bb = f(q)
        b = a * b + bb * 3**qq
        t += AB[name][0] + q
        qq += q
        # type of V_{j+1}: required by the next move (last: require type 1 or 2 -> use 2)
        nxt = TYPE[word[j + 1][0]] if j + 1 < len(word) else 2
        mod = 3 ** (qq + 1)
        r = ((b + nxt * 3**qq) * pow(2**t, -1, mod)) % mod
        conds.append((r, mod))
    r, mod = conds[-1]
    for r2, m2 in conds:
        if r % m2 != r2:
            return None
    if (r - 328) % 9:
        return None
    m = mod // 9
    return ((r - 328) // 9 * pow(128, -1, m)) % m if m > 1 else 0


def build(a: int, qs: list[int], extra: list[tuple[str, int]] = ()):
    word = [("Ddet", 0)]
    for _ in range(a):
        word += [("Adet", 0), ("Ddet", 0)]
    word += list(extra)
    word += [("A1", q) for q in qs]
    k = least_k(word)
    if k is None:
        return None
    vs, peak, fin = replay(k, word)
    v0 = vs[0]
    ok = vs[-1] < v0 and all(x >= v0 for x in vs[1:-1])
    return k, word, ok, float(peak), max(vs) / v0, float(fin)


if __name__ == "__main__":
    import itertools
    extras = [[]] + [[(m, q)] for m in ("A2", "A3") for q in (1, 2)] + [[("A2", 1), ("A2", 1)]]
    for a, ex, q in itertools.product([3, 4, 5, 7, 10], extras, [5, 6, 7, 8, 10]):
        for n in range(1, 50):
            r = build(a, [q] * n, ex)
            if r and r[2]:
                k, word, ok, peak, mx, fin = r
                if peak > 1.28e6 and len(word) <= 60:
                    print(f"a={a} extra={ex} q={q} n={n} len={len(word)} peak={peak:.4g} alpha_end={fin:.4g} k={k}")
                break
