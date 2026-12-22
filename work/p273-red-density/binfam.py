"""Binary-partition subfamily of Red: w(p) = Psi_1 ... Psi_m (0 1), Psi_j = G^{p_j} mu_2,
G: 0->0, 1->01;  mu_2: 0->0, 1->011.  Counts distinct necklaces per S (all K and cycle
range after the letter swap) and checks them against red_gen.generate. Stdlib only.
Usage: python3 binfam.py N"""

import sys
from itertools import product

from red_gen import canon, generate, in_range, is_primitive, swap


def apply(word: str, img1: str) -> str:
    return "".join("0" if ch == "0" else img1 for ch in word)


def psi(word: str, p: int) -> str:
    # G^p mu_2: 0 -> 0, 1 -> G^p(011) = 0 (0^p 1)(0^p 1)
    return apply(word, "0" + ("0" * p + "1") * 2)


def family(N: int) -> dict[str, tuple[int, ...]]:
    out: dict[str, tuple[int, ...]] = {}
    clashes = 0

    def rec(word_top: tuple[int, ...]) -> None:
        pass

    # build words innermost-first: w = Psi_1(Psi_2(...Psi_m(01)))
    # BFS over the innermost word: start "01"; applying Psi_j on the outside.
    frontier = [("01", ())]
    while frontier:
        nxt = []
        for w, ps in frontier:
            p = 0
            while True:
                v = psi(w, p)
                if len(v) > N:
                    break
                key = canon(v)
                if key in out and out[key] != ps + (p,):
                    clashes += 1
                out.setdefault(key, ps + (p,))
                nxt.append((v, ps + (p,)))
                p += 1
        frontier = nxt
    print("clashes (same necklace, different p):", clashes)
    return out


if __name__ == "__main__":
    N = int(sys.argv[1])
    fam = family(N)
    red = generate(N)
    bad = [w for w in fam if w not in red or not is_primitive(w)]
    print("family size", len(fam), "not in Red or nonprimitive:", len(bad))
    tot: dict[int, int] = {}
    rng: dict[int, int] = {}
    for w in fam:
        S = len(w)
        tot[S] = tot.get(S, 0) + 1
        if in_range(swap(w)):
            rng[S] = rng.get(S, 0) + 1
    for S in sorted(tot):
        print(S, tot[S], rng.get(S, 0))
