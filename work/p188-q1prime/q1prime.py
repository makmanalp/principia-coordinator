"""Pandoro188: the two open pieces of anton's (Q1') argument (chat msg 6e5249e0).

(a) item 2 for all r: paper induction; this script checks the base r = 2, 3 exhaustively,
    the exact child formulas used in the step, and the statement itself up to RMAX by lifting.
(b) node states (lam, E) -> greedy chart states: the pending-letter map
    S(lam, E, d)(x) = (2^d (lam (x+5)/2 - E) - 1)/3, checked against an independent exact
    greedy LCP-on-K process for a list of commuting maps.
Stdlib only, exact Fractions. Imports the T^3 table and the packet step from Pandoro186.
Run: python3 -I q1prime.py [RMAX]
"""

from __future__ import annotations

import os
import sys
from fractions import Fraction as Fr
from itertools import product

sys.path.insert(
    0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "p186-anton-1221")
)
from maps1221 import T3_table, res8, safe_depth, step  # noqa: E402

TAB = T3_table()
F1 = (3, 7)  # (lam, E): 3v-7, M = 10
F2 = (-5, 10)  # M = 5
LIST5 = [(Fr(3), Fr(7)), (Fr(5), Fr(5)), (Fr(9), Fr(19)), (Fr(9), Fr(18)), (Fr(27), Fr(145, 3))]


def parity_vec(r: int) -> list[int]:
    """Parities of the three Terras steps from residue r mod 8 (constant on r + 8Z_2)."""
    out, z = [], r
    for _ in range(3):
        out.append(z % 2)
        z = z // 2 if z % 2 == 0 else (3 * z + 1) // 2
    return out


# ---------------- (a) item 2 ----------------
def base_item2(r: int) -> tuple[int, set[tuple[int, int]]]:
    """All (lam, E) mod 8^r, lam = 3 mod 8, safe to depth r; return count and classes mod 8^(r-1)."""
    mod, p = 8**r, 8 ** (r - 1)
    safe = []
    for lam in range(3, mod, 8):
        for E in range(mod):
            if safe_depth(Fr(lam), Fr(E), r, TAB):
                safe.append((lam, E))
    cls = {(la % p, (la + e) % p) for la, e in safe}
    return len(safe), cls


def check_children() -> None:
    """Fixed states and exact linear child maps when delta = 0 mod 8 (used in the induction step)."""
    for lam0, E0 in (F1, F2):
        M0 = lam0 + E0
        for b in (0, 1):
            la, e, j, _ = step(Fr(lam0), Fr(E0), b, TAB)
            assert (la, e, j) == (lam0, E0, 2), (lam0, E0, b)
        for dl, dE in ((8, 0), (0, 8), (64, -24), (8 * 5, 8 * 7), (8**4 * 3, 8**3)):
            lam, E = Fr(lam0 + dl), Fr(E0 + dE)
            dM = dl + dE
            la, e, j, _ = step(lam, E, 0, TAB)
            assert j == 2 and la == lam and e - E0 == Fr(9 * dE, 8)
            la, e, j, _ = step(lam, E, 1, TAB)
            assert j == 2 and la == lam and (la + e) - M0 == Fr(9 * dM, 8)
    print("children: fixed states (3,7), (-5,10) are fixed under both bits with j=2;"
          " delta_E' = 9 delta_E/8 (bit 0), delta_M' = 9 delta_M/8 (bit 1), lam' = lam: OK")


def lifted_item2(rmax: int) -> None:
    """Statement for r <= rmax by lifting survivors (the classes are a consequence of r-1)."""
    surv = [(la, e) for la in (3,) for e in range(8) if safe_depth(Fr(la), Fr(e), 1, TAB)]
    for r in range(2, rmax + 1):
        p = 8 ** (r - 1)
        new = []
        for la, e in surv:
            for ka, ke in product(range(8), repeat=2):
                L, E = la + ka * p, e + ke * p
                if safe_depth(Fr(L), Fr(E), r, TAB):
                    new.append((L, E))
        surv = new
        q = 8 ** (r - 1)
        cls = {(la % q, (la + e) % q) for la, e in surv}
        ok = cls <= {(3 % q, 10 % q), ((-5) % q, 5 % q)}
        print(f"  item2 r={r}: {len(surv)} safe pairs mod 8^{r}; classes in {{(3,10),(-5,5)}} mod 8^{r-1}: {ok}",
              flush=True)
        assert ok


# ---------------- (b) greedy states ----------------
Aff = tuple[Fr, Fr]  # x -> s x + t


def comp(f: Aff, g: Aff) -> Aff:
    return (f[0] * g[0], f[0] * g[1] + f[1])


FA: Aff = (Fr(8, 9), Fr(-5, 9))
FB: Aff = (Fr(8, 9), Fr(-7, 9))
RR: Aff = (Fr(-1), Fr(-12))


def v2(q: Fr) -> int:
    n, k = q.numerator, 0
    assert n != 0 and q.denominator % 2 == 1
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def letters(y: Fr, n: int) -> list[int]:
    out = []
    for _ in range(n):
        assert y.denominator % 2 == 1 and y.numerator % 2 != 0, y
        e = v2(3 * y + 1)
        out.append(e)
        y = (3 * y + 1) / 2**e
    return out


def k_samples() -> list[Fr]:
    """Rational points of K: f_W(-5), f_W(-7) for all block words W of length <= 4."""
    pts = []
    for n in range(0, 5):
        for W in product((FA, FB), repeat=n):
            for tail in (Fr(-5), Fr(-7), Fr(-101, 17)):
                f: Aff = (Fr(1), Fr(0))
                for c in W:
                    f = comp(f, c)
                pts.append(f[0] * tail + f[1])
    return pts


KS = k_samples()


def greedy_child(H: Aff, c: Aff) -> Aff:
    """H o f_c with its LCP on (the K sample) stripped."""
    G = comp(H, c)
    seqs = [letters(G[0] * x + G[1], 12) for x in KS]
    Y = []
    for i in range(12):
        col = {s[i] for s in seqs}
        if len(col) != 1:
            break
        Y.append(col.pop())
    for e in Y:  # apply y -> (3y+1)/2^e
        G = (G[0] * 3 / 2**e, (3 * G[1] + 1) / 2**e)
    return G


def greedy_states(G: Aff, depth: int) -> set[Aff]:
    seen: set[Aff] = set()
    front = [G]
    for _ in range(depth):
        nxt = []
        for H in front:
            for c in (FA, FB):
                K2 = greedy_child(H, c)
                if K2 not in seen:
                    seen.add(K2)
                    nxt.append(K2)
        front = nxt
    return seen


def node_states(G: Aff, depth: int) -> set[tuple[Fr, Fr, int]]:
    """(lam, E, d) from the direct Terras strip of G o f_X(2v-5), d = pending letter length."""
    g, t = G
    if g < 0:
        g, t = comp(G, RR)
    out: set[tuple[Fr, Fr, int]] = set()

    def strip(s: Fr, t: Fr, m: int, par: list[int]) -> tuple[Fr, Fr]:
        for _ in range(m):
            assert v2(s) >= 1
            if t.numerator % 2 == 0:
                s, t = s / 2, t / 2
                par.append(0)
            else:
                s, t = 3 * s / 2, (3 * t + 1) / 2
                par.append(1)
        return s, t

    # coordinate v: x = 2v - 5
    par0: list[int] = []
    s, c = strip(2 * g, -5 * g + t, v2(2 * g), par0)
    front = [(s, c, par0)]
    for n in range(depth):
        nxt = []
        for s, c, par in front:
            for b in (0, 1):  # v = (8w - b)/9
                s2, c2 = s * Fr(8, 9), c - s * Fr(b, 9)
                p2 = list(par)
                s3, c3 = strip(s2, c2, 3, p2)
                last1 = max(i for i, q in enumerate(p2) if q == 1)
                d = len(p2) - last1
                lam, E = s3, -c3
                out.add((lam, E, d))
                nxt.append((s3, c3, p2))
        front = nxt
    return out


def S(lam: Fr, E: Fr, d: int) -> Aff:
    # x -> (2^d (lam (x+5)/2 - E) - 1)/3
    return (Fr(2**d) * lam / 6, (2**d * (lam * 5 / 2 - E) - 1) / Fr(3))


def list_transitions() -> None:
    print("5-list transitions (state, bit -> residue, parity vector, j, d, child):")
    for lam, E in LIST5:
        for b in (0, 1):
            la, e, j, r = step(lam, E, b, TAB)
            pv = parity_vec(r)
            d = 3 - max(i for i, q in enumerate(pv) if q == 1) if 1 in pv else None
            print(f"  ({lam},{E}) b={b}: r={r} pv={pv} j={j} d={d} -> ({la},{e}) on list: {(la, e) in LIST5}")


def main() -> None:
    rmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    print("T^3 table:", TAB, {r: parity_vec(r) for r in range(8)})
    for r in (2, 3):
        n, cls = base_item2(r)
        print(f"base item2 r={r}: {n} safe (lam,E) mod 8^{r} with lam=3 mod 8; (lam,M) classes mod 8^{r-1}: {sorted(cls)}")
    check_children()
    lifted_item2(rmax)
    list_transitions()
    q = Fr
    maps = {
        "G0=(5x+14)/3": (q(5, 3), q(14, 3)),
        "G1=(10x+29)/3": (q(10, 3), q(29, 3)),
        "x": (q(1), q(0)),
        "(4x+1)/3": (q(4, 3), q(1, 3)),
        "(4x-1)/3": (q(4, 3), q(-1, 3)),
        "3x+2": (q(3), q(2)),
        "3x+8/3": (q(3), q(8, 3)),
        "9x+112/9": (q(9), q(112, 9)),
        "(10x+25)/9": (q(10, 9), q(25, 9)),
        "(16x-29)/27": (q(16, 27), q(-29, 27)),
        "G0 o f_ab": comp(comp((q(5, 3), q(14, 3)), FA), FB),
    }
    maps.update({k + " o R": comp(v, RR) for k, v in list(maps.items())})
    for name, G in maps.items():
        gs = greedy_states(G, 6)
        ns = node_states(G, 6)
        img = {S(*t) for t in ns}
        lamE = {(t[0], t[1]) for t in ns}
        ok_list = lamE <= set(LIST5)
        # greedy states of G o R are greedy states of G composed with R
        gs_cmp = gs if G[0] > 0 else {comp(H, RR) for H in gs}
        print(f"{name:22s} greedy(after nonempty input)={len(gs)} nodes(lam,E,d)={len(ns)} "
              f"(lam,E) on 5-list={ok_list} S(nodes)==greedy: {img == gs_cmp}")


if __name__ == "__main__":
    main()


def item1_free(dmax: int = 8) -> list[int]:
    """lam = 1 mod 8, (lam, E) both free: survivors of depth-r safety by exhaustive lifting."""
    surv = [(1, e) for e in range(8) if safe_depth(Fr(1), Fr(e), 1, TAB)]
    counts = [len({la for la, _ in surv})]
    pairs = [len(surv)]
    for r in range(2, dmax + 1):
        p = 8 ** (r - 1)
        surv = [
            (la + ka * p, e + ke * p)
            for la, e in surv
            for ka, ke in product(range(8), repeat=2)
            if safe_depth(Fr(la + ka * p), Fr(e + ke * p), r, TAB)
        ]
        counts.append(len({la for la, _ in surv}))
        pairs.append(len(surv))
    print(f"item1 (lam=1 mod 8, E free): distinct lam classes per depth {counts}, pairs {pairs}")
    return counts


def per_root() -> None:
    trans: dict[tuple[Fr, Fr], list[tuple[Fr, Fr, int]]] = {}
    for lam, E in LIST5:
        for b in (0, 1):
            la, e, _, r = step(lam, E, b, TAB)
            pv = parity_vec(r)
            trans.setdefault((lam, E), []).append((la, e, 3 - max(i for i, q in enumerate(pv) if q)))
    for root in LIST5:
        seen: set[tuple[Fr, Fr, int]] = set()
        front = [root]
        while front:
            nxt = []
            for s in front:
                for t in trans[s]:
                    if t not in seen:
                        seen.add(t)
                        nxt.append((t[0], t[1]))
            front = nxt
        print(f"root {root}: reachable (lam,E,d) after nonempty input: {len(seen)} ->",
              sorted((str(S(*t)[0]) + 'x+' + str(S(*t)[1])) for t in seen))


if __name__ == "__main__" and os.environ.get("EXTRA"):
    item1_free()
    per_root()
