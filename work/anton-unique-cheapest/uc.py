"""Independent test of n-936ef52c93 (anton): a true odd path whose gaps e_i lie in {1,2} with no two consecutive 2s
is the unique cheapest inverse (fewest halvings) of its terminal at its own odd depth.

Map: q x + 1 (q = 3 Collatz, q = 5 world control).  An odd path X_0..X_r with gaps e_i means 2^{e_i} X_{i+1} = q X_i + 1.
Realization: X_0 is fixed mod 2^(E+1) by reverse 2-adic lifting (E = sum e); a random lift gives a true integer path,
checked forward.  Inverse tree of N = X_r: all odd Y_0 reaching N in exactly r odd steps, cost F = sum f, kept
exhaustively for F <= budget (each remaining step costs >= 1).  Nodes divisible by q have no preimages.
By the window lemma (n-083153ce74) the set of f-words in the tree to depth r depends only on N mod q^r, which the word
fixes, so one realization decides a word exactly; random second lifts are a cross-check.
Computed, stdlib; nothing Lean-checked.
"""

from __future__ import annotations

import random


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def realize(word: list[int], rng: random.Random, q: int = 3, bits: int = 40) -> list[int]:
    """A true odd q x+1 path with exactly these gaps (random lift)."""
    E = sum(word)
    M = 1 << (E + 1)
    a = 1
    qinv = pow(q, -1, M)
    for e in reversed(word):
        a = ((a << e) - 1) * qinv % M
    x0 = a + M * rng.randrange(1, 1 << bits)
    X = [x0]
    for e in word:
        t = q * X[-1] + 1
        assert v2(t) == e, (word, X)
        X.append(t >> e)
    return X


def tree(N: int, r: int, budget: int, q: int = 3) -> list[tuple[int, int, tuple[int, ...]]]:
    """All (Y_0, F, f-word) with Y_0 odd reaching N in exactly r odd steps of q y+1, F <= budget."""
    out: list[tuple[int, int, tuple[int, ...]]] = []
    # inverse: y_prev = (2^f y - 1)/q needs 2^f y = 1 mod q
    stack: list[tuple[int, int, int, tuple[int, ...]]] = [(N, 0, 0, ())]
    order = {}
    while stack:
        y, d, F, fw = stack.pop()
        if d == r:
            out.append((y, F, fw))
            continue
        if y % q == 0:
            continue
        rest = r - d - 1  # steps after this one, each >= 1
        f = 1
        while F + f + rest <= budget:
            t = (y << f) - 1
            if t % q == 0:
                stack.append((t // q, d + 1, F + f, (f,) + fw))
            f += 1
    del order
    return out


def check_word(word: list[int], rng: random.Random, q: int = 3, slack: int = 0) -> dict:
    X = realize(word, rng, q)
    E = sum(word)
    T = tree(X[-1], len(word), E + slack, q)
    starts = [(F, y, fw) for y, F, fw in T]
    starts.sort()
    found_self = any(y == X[0] for _, y, _ in starts)
    assert found_self, "tree must contain the true start"
    rivals = [(F, y, fw) for F, y, fw in starts if y != X[0] and F <= E]
    return {"X": X, "E": E, "rivals": rivals, "starts": starts}


def no22(w: list[int]) -> bool:
    return all(not (a == 2 and b == 2) for a, b in zip(w, w[1:]))


def words(r: int, alphabet: tuple[int, ...], pred) -> list[list[int]]:
    res: list[list[int]] = [[]]
    for _ in range(r):
        res = [w + [a] for w in res for a in alphabet]
    return [w for w in res if pred(w)]
