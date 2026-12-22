"""Check the block lemma: center -1, slope p = m*2^v, block w (Terras word ending at -1).
A replacement U (T-orbit of u = -1 - p*eta(w) until -1) exists only if m*3^v*Y_w >= 1,
where eta(w) = -1 - T_w^{-1}(-1) = (2/3)^(lead) * Y_w.  Exhaustive over all A/B blocks
with <= NB letters, p in the grid below.  Stdlib, exact Fractions."""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction as Fr


def inv(word: str, z: Fr) -> Fr:
    for ch in reversed(word):
        z = (2 * z - 1) / 3 if ch == "1" else 2 * z
    return z


def fwd(word: str, z: Fr) -> Fr:
    for ch in word:
        z = (3 * z + 1) / 2 if ch == "1" else z / 2
    return z


def reach(u: Fr, cap: int = 3000) -> str | None:
    z, w = u, []
    for _ in range(cap):
        if z == -1:
            return "".join(w)
        if z > -1:  # (-1, oo) is forward invariant: -1 is never reached
            return None
        w.append("1" if z.numerator % 2 else "0")
        z = (3 * z + 1) / 2 if w[-1] == "1" else z / 2
    return None


def main() -> None:
    nb = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    grid = [(m, v) for v in range(-7, 4) for m in range(1, 2 * 3 ** 7, 2) if Fr(m) * Fr(2) ** v < 8]
    viol = succ = succ_lt1 = tested = 0
    best: dict[int, tuple] = {}
    for n in range(1, nb + 1):
        for letters in itertools.product("AB", repeat=n):
            if letters[-1] != "B" or "B" not in letters:
                continue
            w = "".join("1" if c == "A" else "10" for c in letters)
            eta = -1 - inv(w, Fr(-1))
            lead = len(w) - len(w.lstrip("1"))
            Y = eta / Fr(2, 3) ** lead
            for m, v in grid:
                p = Fr(m) * Fr(2) ** v
                if (p * eta).denominator % 2 == 0:
                    continue  # 2-adic integrality fails: no word U at all
                tested += 1
                U = reach(-1 - p * eta)
                if U is None:
                    continue
                succ += 1
                if m * Fr(3) ** v * Y < 1:
                    viol += 1
                kw, kU = w.count("1"), U.count("1")
                U2 = U + "1" * max(0, kw - kU)
                w2 = w + "1" * max(0, kU - kw)
                delta = U2.count("0") - w2.count("0")
                pn = p / Fr(2) ** delta
                x = Fr(13, 7)
                assert fwd(U2, p * (x + 1) - 1) == pn * (fwd(w2, x) + 1) - 1
                if p < 1:
                    succ_lt1 += 1
                    s = "".join(letters)
                    key = max(len(r) for r in s.split("A") if r)  # longest B-run
                    if key not in best or len(s) < len(best[key][0]):
                        best[key] = (s, str(p), str(pn), len(U2))
    print(f"blocks<= {nb} letters, tested (block,p) pairs: {tested}, replacements found: {succ}, "
          f"lemma violations: {viol}, replacements with p<1: {succ_lt1}")
    for k in sorted(best):
        print("longest B-run", k, "shortest block with a p<1 replacement:", best[k])
    # single B, any a: p must be >= 1
    single = [(m, v) for (m, v) in grid if Fr(m) * Fr(2) ** v < 1]
    bad = 0
    for a in range(0, 16):
        eta = Fr(2, 3) ** (a + 1)
        for m, v in single:
            p = Fr(m) * Fr(2) ** v
            if (p * eta).denominator % 2 == 0:
                continue
            if reach(-1 - p * eta) is not None:
                bad += 1
    print("single gap-2 letter, a<=15, all grid p<1: replacements found =", bad)


if __name__ == "__main__":
    main()
