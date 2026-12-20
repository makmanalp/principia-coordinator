"""Forbidden windows: a cheaper-unit certificate that depends only on a window of letters.

For a window w = letters[t..s), 2^D X_s = 3^k X_t + c fixes X_s mod 3^(k+1) (k = s - t), so the inverse tree of X_s to
depth k (and the unit test at the top) is the same for every chain containing w.  realize(w) builds a fresh chain
for w alone (random lift, independent of the model it came from); cheaper(w) searches the tree of X_s with price
cap Hcap and returns the negative-price units at the top phase t.

Usage:
  python3 -I window.py check <comma letters> [Hcap]       # one window, 5 random realizations
  python3 -I window.py scan <model 1|2> <Lmax> [Hcap]     # all minimal forbidden windows of length <= Lmax
  python3 -I window.py sven [Hcap]                        # positive control: svenullrich's n-3a6d7d9727 family
"""

from __future__ import annotations

import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from models import LET, model1, model2  # noqa: E402


def realize(w: list[int], rng: random.Random) -> list[int]:
    for a, b in zip(w, w[1:]):
        assert LET[a][1] == LET[b][0]
    D = sum(LET[c][2] for c in w)
    M = 2 ** (D + 1)
    a = 1
    for c in reversed(w):
        _, _, d, q = LET[c]
        a = (2**d * a + q - 1) * pow(3, -1, M) % M
    while a % 3 != LET[w[0]][0]:
        a += M
    X = [a + 3 * M * rng.randrange(10**6, 10**9)]
    for c in w:
        x3, y3, d, q = LET[c]
        y, r = divmod(3 * X[-1] + 1 - q, 2**d)
        assert r == 0 and y % 2 and y % 3 == y3 and X[-1] % 3 == x3
        X.append(y)
    return X


def tree_top(w: list[int], X: list[int], Hcap: int) -> tuple[list[tuple[int, int]], list[int], int]:
    """Negative-price units at phase 0 of the window; also every negative-price phase seen; and #ties at top."""
    k = len(w)
    level = {X[k]: 0}
    negphases = []
    ties = 0
    for t in range(k - 1, -1, -1):
        d = LET[w[t]][2]
        nxt: dict[int, int] = {}
        for y, p in level.items():
            if y % 3 == 0:
                continue
            e = 1 if y % 3 == 2 else 2
            while p + e - d <= Hcap:
                nxt[((y << e) - 1) // 3] = p + e - d
                e += 2
        if any(p < 0 and x % 3 for x, p in nxt.items()):
            negphases.append(t)
        level = nxt
    top = [(p, x - X[0]) for x, p in level.items() if p < 0 and x % 3]
    ties = sum(1 for x, p in level.items() if p == 0 and x % 3 and x != X[0])
    return top, negphases, ties


def check(w: list[int], Hcap: int, reps: int = 5) -> bool:
    rng = random.Random(1)
    res = set()
    for _ in range(reps):
        X = realize(w, rng)
        top, _, _ = tree_top(w, X, Hcap)
        res.add(tuple(sorted(p for p, _ in top)))
    assert len(res) == 1, ("realization-dependent?!", res)
    return bool(next(iter(res)))


def scan(word: list[int], Lmax: int, Hcap: int) -> None:
    rng = random.Random(2)
    found = []
    n = len(word)
    for s in range(n, 0, -1):
        for t in range(s - 1, max(-1, s - Lmax - 1), -1):
            w = word[t:s]
            X = realize(w, rng)
            top, _, _ = tree_top(w, X, Hcap)
            if top:
                found.append((t, s, min(p for p, _ in top)))  # shortest forbidden window ending at s
                break
    found = [f for f in found if not any(g != f and f[0] <= g[0] and g[1] <= f[1] for g in found)]
    found.sort()
    print(f"minimal forbidden windows (length <= {Lmax}, Hcap {Hcap}): {len(found)}")
    for t, s, p in found:
        print(f"  [{t},{s}) length {s - t}, top price {p}: {','.join(map(str, word[t:s]))}")


def sven_word(pads: list[tuple[int, int]]) -> list[int]:
    A, B = (7, 5, 4), (3, 2, 4, 3, 0)
    return [k for m, n in pads for k in A + (1,) * m + B + (1,) * n]


def main() -> None:
    cmd = sys.argv[1]
    if cmd == "check":
        w = [int(c) for c in sys.argv[2].split(",")]
        H = int(sys.argv[3]) if len(sys.argv) > 3 else 8
        print(w, "forbidden (cheaper unit at top, all 5 realizations):", check(w, H))
    elif cmd == "scan":
        m = model1() if sys.argv[2] == "1" else model2()
        scan(m.word, int(sys.argv[3]), int(sys.argv[4]) if len(sys.argv) > 4 else 8)
    elif cmd == "sven":
        H = int(sys.argv[2]) if len(sys.argv) > 2 else 8
        for pads in ([(12, 12), (13, 14)], [(12, 12)], [(20, 15), (12, 30), (14, 12)]):
            w = sven_word(pads)
            X = realize(w, random.Random(3))
            top, neg, ties = tree_top(w, X, H)
            print(f"sven pads {pads}: length {len(w)}; cheaper units at any phase: {len(neg)} phases {neg[:5]}; top {top}")
        # broken input: mutate B = 3,2,4,3,0 -> 3,2,0,3,0 (letter 4 -> 0 keeps residues: both (1,2,*))
        w = sven_word([(12, 12), (13, 14)])
        i = len((7, 5, 4)) + 12 + 2
        assert w[i] == 4
        w2 = w[:i] + [0] + w[i + 1 :]
        X = realize(w2, random.Random(3))
        top, neg, _ = tree_top(w2, X, H)
        print(f"MUTANT (letter 4 -> 0 at position {i}): cheaper units at phases {neg[:8]} (count {len(neg)})")


if __name__ == "__main__":
    main()
