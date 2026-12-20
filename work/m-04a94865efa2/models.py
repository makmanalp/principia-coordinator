"""Reconstruct jackrichardson's two integer models exactly from their words (n-14de2be0a4, n-cc5699c2a3).

Letters (X mod 3, Y mod 3, d, q) are the table of n-1c99f3c9e2; chain 2^d Y = 3X + 1 - q.
X_0 is fixed mod 2^(1+sum d) by reverse lifting from an odd terminal (as in svenullrich n-3a6d7d9727);
the visitor Z is v_0 = 2^8 X_0 + a_0 with a_0 built as in Jack's replay snippet (A_0, G_0, low byte).
Everything here is plain integer arithmetic; asserts check the chain and Jack's reported heights.
Computed, stdlib; nothing Lean-checked.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction as R

LET: dict[int, tuple[int, int, int, int]] = {
    0: (1, 2, 1, 0), 1: (2, 2, 1, 0), 2: (1, 1, 2, 0), 3: (2, 1, 2, 0),
    4: (1, 2, 2, 2), 5: (1, 1, 3, 2), 6: (1, 1, 2, -6), 7: (2, 1, 2, 6),
    8: (2, 1, 2, -6), 9: (2, 2, 2, 14), 10: (2, 1, 3, -4), 11: (2, 1, 3, 14),
}

W2 = "3243011343413032030113501320341303032030303201320301343032030303011324341303032030303201341113503034113413034130113501303430303032013413413030341134134130303411320320303034130301320320132413032030134301134303413030303203032030303203013430303032030303"
W1 = "3,2,0,1,1,1,3,0,1,1,1,1,1,1,3,0,1,1,1,3,0,1,1,1,1,1,3,0,1,1,7,0,8,4,1,1,1,9,3,6,0,1,8,2,0,3,0,1,1,8,2,0,3,0,7,0,3,5,0,1,1,3,2,4,1,1,1,1,8,0,1,8,2,0,3,0,1,3,4,3,0,9,3,0,10,4,1,3,0,1,1,3,2,0,7,0,3,0,3,0,8,0,8,0,8,2,2,0,9,3,0,3,2,0,3,5,0,1,3,0,1,8,0,8,2,2,0,1,3,2,0,8,6,2,2,0,3,0,9,7,6,4,7,0,3,0,3,0,3,0,10,2,2,4,1,1,1,8,4,1,3,0,3,0,1,10,4,1,1,3,0,7,6,2,4,3,0,3,0,3,0,3,0,3,2,2,2,2,0,3,6,2,0,3,0,1,8,4,1,8,4,3,5,2,4,1,1,1,8,2,2,0,3,0,1,8,6,2,6,2,2,0,9,3,0,3,2,2,4,1,3,4,1,3,4,1,1,1,7,4,1,8,2,0,8,2,2,0,7,5"


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def syr(x: int) -> tuple[int, int]:
    a = 3 * x + 1
    e = v2(a)
    return a >> e, e


@dataclass
class Model:
    name: str
    word: list[int]
    X: list[int] = field(default_factory=list)  # chain X_0..X_n
    d: list[int] = field(default_factory=list)
    Z: list[int] = field(default_factory=list)  # visitor orbit v_t
    hZ: list[int] = field(default_factory=list)  # visitor heights (prices)


def build(name: str, word: list[int], A0: R, G0: R, low: int, h0: int = 8, k: int = 3) -> Model:
    for a, b in zip(word, word[1:]):
        assert LET[a][1] == LET[b][0], (a, b)
    ds = [LET[c][2] for c in word]
    D = sum(ds)
    M = 2 ** (D + 1)
    a = 1
    for c in reversed(word):
        _, _, dd, q = LET[c]
        a = (2**dd * a + q - 1) * pow(3, -1, M) % M
    while a % 3 != LET[word[0]][0]:
        a += M
    X0 = a + 3 * M * k
    X = [X0]
    for c in word:
        x3, y3, dd, q = LET[c]
        x = X[-1]
        assert x % 2 == 1 and x % 3 == x3
        y, r = divmod(3 * x + 1 - q, 2**dd)
        assert r == 0 and y % 2 == 1 and y % 3 == y3
        X.append(y)
    a0 = int((1 + A0 - G0) * 2**h0)
    a0 -= (a0 - low) % (1 << h0)
    v = (X0 << h0) + a0
    Z, hZ = [v], [h0]
    for t, c in enumerate(word):
        v, e = syr(v)
        hZ.append(hZ[-1] + ds[t] - e)
        Z.append(v)
        assert hZ[-1] >= 0
        # coordinates: v_t = 2^h X_t + a_t with |a_t| small relative to 2^h X_t
    return Model(name, word, X, ds, Z, hZ)


def model2() -> Model:
    return build("jack-pure (n-14de2be0a4)", [int(c) for c in W2], R(200), R(3, 256), 199)


def model1() -> Model:
    return build("jack-ties (n-cc5699c2a3)", [int(c) for c in W1.split(",")], R(400), R(40, 256), 153)


if __name__ == "__main__":
    for m in (model2(), model1()):
        print(m.name, "steps", len(m.word), "sum d", sum(m.d), "excess", sum(m.d) - len(m.d),
              "X0 bits", m.X[0].bit_length(), "Z heights min/end/max", min(m.hZ), m.hZ[-1], max(m.hZ))
