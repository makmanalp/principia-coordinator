"""Second all-ones rays by the greedy (unique-length) representation.  Pandoro249, part think-8f30b98da596.

Map u -> (q u + c)/2^e on Q (q odd, c odd, q-2 odd), fixed point f = -c/(q-2) of e = 1.
Lemma (fixed cost): any word from f whose first exponent is >= 2 reaching P = c*m/((q-2)*2^L), m odd, L >= 1,
has total exponent E = L + 1.  Lemma (uniqueness): for each length n there is at most one such word, found greedily
from S = 2^E P / c + q^n/(q-2) = sum_{i<n} q^(n-1-i) 2^(E_i), 0 = E_0 < ... < E_(n-1) < E.
So the cheapest units merging at P differ from the trunk only by length: height gain = n_max(P) - n_trunk(P).
"""
from fractions import Fraction as R
import sys


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def greedy(S: int, n: int, q: int, E: int) -> list[int] | None:
    """exponents e_1..e_n (forward from f) of the unique length-n word, or None."""
    exps = []
    Ecur = 0
    for i in range(n):
        d = S - q ** (n - 1 - i)
        if i == n - 1:
            if d != 0:
                return None
            break
        if d <= 0:
            return None
        e = v2(d)
        S = d >> e
        Ecur += e
        exps.append(e)
    if Ecur >= E or (exps and exps[0] < 2) or (not exps and False):
        return None
    exps.append(E - Ecur)
    if exps[0] < 2:
        return None
    return exps


def forward(word: list[int], q: int, c: int) -> R:
    x = R(-c, q - 2)
    for e in word:
        x = (q * x + c) / 2 ** e
    return x


def words_to(P: R, q: int, c: int, nmin: int = 1) -> list[list[int]]:
    """all words from f (first exponent >= 2) reaching P exactly, by length."""
    y = P * (q - 2) / c                       # = m / 2^L
    L = v2(y.denominator) if y.denominator > 1 else 0
    if y.denominator != 1 << L or L < 1:
        return []
    E = L + 1
    out = []
    for n in range(max(1, nmin), E + 1):
        S = R(2 ** E) * P / c + R(q ** n, q - 2)
        if S.denominator != 1:
            continue
        w = greedy(S.numerator, n, q, E)
        if w is not None:
            assert forward(w, q, c) == P
            out.append(w)
    return out


def trunk_word(spec: list[tuple[int, int]], q: int) -> list[int]:
    """forward exponents after the first launch: excursion gap(s) then the following run."""
    w = []
    for H, k in spec:
        w += ([2, H - 1] if q == 3 else [H + 1]) + [1] * k
    return w


def undercut(spec, q=3, c=1, detail=False):
    """max over trunk points P (after the first step) of n_max(P) - n_trunk(P); returns (gain, t, word)."""
    w = trunk_word(spec, q)
    x = R(-c, q - 2)
    best = (0, None, None)
    for t, e in enumerate(w, 1):
        x = (q * x + c) / 2 ** e
        ws = words_to(x, q, c, nmin=t + 1)
        if ws:
            ww = max(ws, key=len)
            g = len(ww) - t
            if g > best[0]:
                best = (g, t, ww)
    return best


if __name__ == "__main__":
    # usage: greedy.py H1min H1max "k2,H2,k3 ..." [q c]   continuation = run k2 then gap H2 then run k3 ...
    a, b = int(sys.argv[1]), int(sys.argv[2])
    cont = [int(v) for v in sys.argv[3].replace(',', ' ').split()]
    q = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    c = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    for H1 in range(a, b + 1):
        spec = [(H1, cont[0])]
        rest = cont[1:]
        while rest:
            spec.append((rest[0], rest[1] if len(rest) > 1 else 0))
            rest = rest[2:]
        g, t, ww = undercut(spec, q, c)
        print(H1, g, t, ww, flush=True)
