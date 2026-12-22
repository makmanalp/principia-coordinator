"""Construction 7 (return-incidence.md): recursively binary returns and D | prod G.  Pandoro265, 21 Dec 2026.

Written from the note's statement (section 1 process, formula (1) for G, claim (2) and its rational form
gcd-version "D/c | prod G"), not from anton's verifier.

Checks
 A  the step the cycle conclusion rests on, on the cycle-side controls: S20, N92 (3x+1 near-cycles),
    anton's own word 11101100, cycles of 3x+5 / 3x-1 / 5x+1, plant5's lap 10.
    For each word: is it recursively binary (some choice sequence reaches a singleton)?  If so, the
    chain (B_i, d_i), prod G, and whether D | prod G; the initial odd weight sum mod D (zero for a
    genuine 3x+1 cycle: telescoping uses X_S = X_0 and 2^S = 3^K mod D).
 B  exhaustive finite check of the rational form: for every primitive binary necklace of length <= LMAX
    with D = 2^S - q^K != 0, every successful chain has gcd(R, D) | prod G_q  (q = 3 and q = 5).
    Negative control: the mutated G' = G(B, d-1) (one factor dropped) must fail somewhere.
 C  the real-size chain (5), (6), (7) on genuine cycles of 3x+5 (cycles exist there, so the chain must hold
    with D replaced by D/c), and the 5x+1 sign of K - S/2 (the linear lower bound needs q < 4).
 D  independent replay of section 5's finite residue: K <= 4096, retained K, largest m bound, and the
    rational neighbours of log2 3 (Decimal at 80 digits).
"""

from __future__ import annotations

import math
import sys
from decimal import Decimal, getcontext
from math import gcd

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from worlds import N92, S20, closing, find_cycles

Chain = list[tuple[str, int]]


def returns(word: list[str], A: str) -> list[int]:
    """Numbers of non-A letters strictly between successive A's, circularly."""
    n = len(word)
    pos = [i for i, c in enumerate(word) if c == A]
    out = []
    for j, p in enumerate(pos):
        nxt = pos[(j + 1) % len(pos)]
        gap = (nxt - p - 1) % n
        out.append(gap)
    return out


def chains(word: list[str], blocks: dict[str, str], depth: int = 0) -> list[Chain]:
    """All successful choice sequences to a singleton; letters are keys of blocks (physical words)."""
    letters = sorted(set(word))
    if len(letters) == 1:
        return []  # a power of one letter: not a primitive two-letter circular word
    for L in letters:
        if word.count(L) == 1:
            return [[]]
    found: list[Chain] = []
    for A in letters:
        B = [x for x in letters if x != A][0]
        r = returns(word, A)
        vals = sorted(set(r))
        if len(vals) != 2:
            continue
        a, b = vals
        C, F = f"C{depth}{A}", f"F{depth}{A}"
        nb = dict(blocks)
        nb[C] = blocks[A] + blocks[B] * a
        nb[F] = blocks[A] + blocks[B] * b
        # rebuild circular word starting at an A
        n = len(word)
        s = word.index(A)
        rot = word[s:] + word[:s]
        new: list[str] = []
        i = 0
        while i < n:
            assert rot[i] == A
            j = i + 1
            while j < n and rot[j] != A:
                j += 1
            new.append(C if j - i - 1 == a else F)
            i = j
        for tail in chains(new, nb, depth + 1):
            found.append([(blocks[B], b - a)] + tail)
    return found


def G(block: str, d: int, q: int = 3) -> int:
    s, k = len(block), block.count("1")
    return sum(2 ** (j * s) * q ** ((d - 1 - j) * k) for j in range(d))


def prodG(ch: Chain, q: int = 3, mutate: bool = False) -> int:
    p = 1
    for B, d in ch:
        p *= G(B, d - 1 if mutate else d, q) if not (mutate and d == 1) else 1
    return p


def odd_weight_sum(word: str, q: int, D: int) -> int:
    """sum over odd dates t of w_t = 2^t q^(-J_t) mod D (D prime to 2q)."""
    inv = pow(q, -1, D)
    s, J = 0, 0
    for t, ch in enumerate(word):
        if ch == "1":
            s = (s + pow(2, t, D) * pow(inv, J, D)) % D
            J += 1
    return s


def part_a(out: list[str]) -> None:
    out.append("== A. the cycle step on controls (world, word, S, K, D, gcd(R,D), recursively binary?, prod G, D | prod G?)")
    cases: list[tuple[str, str, int, int]] = [
        ("S20 near-cycle (3x+1, T(20):=9)", S20[0], 3, 1),
        ("N92 near-cycle (3x+1, T(92):=47)", N92[0], 3, 1),
        ("anton control 11101100", "11101100", 3, 1),
        ("plant5 lap 5->10->5", "10", 3, 1),
    ]
    for m, w in find_cycles(3, 5, 2000):
        cases.append((f"3x+5 cycle min {m}", w, 3, 5))
    for m, w in find_cycles(5, 1, 200, cap=10**12):
        cases.append((f"5x+1 cycle min {m}", w, 5, 1))
    for name, w, q, d in cases:
        S, K, R = closing(w, q)
        D = 2**S - q**K
        g = gcd(R, abs(D))
        chs = chains(list(w), {"0": "0", "1": "1"})
        line = f"  {name:34s} S={S:3d} K={K:3d} D={D} gcd(R,D)={g}"
        if D > 0 and gcd(D, 2 * q) == 1:
            line += f" oddsum mod D={odd_weight_sum(w, q, D)}"
        if chs:
            ch = min(chs, key=lambda c: prodG(c, q))
            pg = prodG(ch, q)
            line += f" | rec.binary: yes ({len(chs)} chains), best chain {[(B, d) for B, d in ch]} prodG={pg}"
            line += f" D|prodG={pg % D == 0 if D else 'n.a.'} gcd|prodG={pg % g == 0}"
            allok = all(prodG(c, q) % g == 0 for c in chs)
            line += f" (gcd | prodG on all chains: {allok})"
        else:
            line += " | rec.binary: no"
        out.append(line)


def necklaces(n: int):
    """Primitive binary necklaces of length n (Duval / FKM)."""
    a = [0] * (n + 1)

    def gen(t: int, p: int):
        if t > n:
            if n == p:
                yield "".join(map(str, a[1 : n + 1]))
        else:
            a[t] = a[t - p]
            yield from gen(t + 1, p)
            for j in range(a[t - p] + 1, 2):
                a[t] = j
                yield from gen(t + 1, t)

    yield from gen(1, 1)


def part_b(out: list[str], LMAX: int) -> None:
    out.append(f"== B. exhaustive: primitive necklaces length 2..{LMAX}, every successful chain has gcd(R,D) | prod G")
    for q in (3, 5):
        words = chained = nchains = bad = badmut = 0
        first_mut = None
        for n in range(2, LMAX + 1):
            for w in necklaces(n):
                S, K, R = closing(w, q)
                D = 2**S - q**K
                if D == 0 or K == 0 or K == S:
                    continue
                words += 1
                g = gcd(R, abs(D))
                chs = chains(list(w), {"0": "0", "1": "1"})
                if chs:
                    chained += 1
                for c in chs:
                    nchains += 1
                    if prodG(c, q) % g:
                        bad += 1
                    if prodG(c, q, mutate=True) % g:
                        badmut += 1
                        if first_mut is None:
                            first_mut = (w, g, c, prodG(c, q, mutate=True))
        out.append(f"  q={q}: words {words}, recursively binary {chained}, chains {nchains}, violations {bad};"
                   f" mutated G(B,d-1): violations {badmut}, first {first_mut}")


def part_c(out: list[str]) -> None:
    gam = math.log2(3)
    out.append("== C. real chain on genuine 3x+5 cycles (D replaced by gcd(R,D) = D/c):")
    out.append("   (5) (d-1)H(B) < log2 Xmax ; (6) log2 Xmax <= log2 m + S - K - L(W) ; (7) LHS log2(D/c) vs RHS 2log2 S + S/2 + log2 m + S - K")
    for m, w in find_cycles(3, 5, 2000):
        S, K, R = closing(w, 3)
        D = 2**S - 3**K
        if D <= 0:
            continue
        xs, x = [], m
        for ch in w:
            xs.append(x)
            x = x // 2 if x % 2 == 0 else (3 * x + 5) // 2
        g = gcd(R, D)
        rhs = 2 * math.log2(S) + S / 2 + math.log2(m) + S - K
        out.append(f"  min {m:4d} word {w}: log2 Xmax={math.log2(max(xs)):.3f}, S-K+log2 m={S - K + math.log2(m):.3f}, "
                   f"log2(D/c)={math.log2(g):.3f} <= RHS {rhs:.3f}: {math.log2(g) <= rhs}; (8) K - S/2 = {K - S / 2}")
    out.append("  5x+1: cycles 13, 17 have (S,K) = (7,3): K - S/2 = -0.5 < 0, so the linear lower bound of (8) (which needs"
               f" 2^S < (3+1/7)^K, i.e. q < 4) is absent; log2 5 = {math.log2(5):.4f} > 2 vs log2 3 = {gam:.4f}.")


def part_d(out: list[str]) -> None:
    out.append("== D. replay of section 5 finite residue (written from the statement)")
    retained, best = [], (0, 0, 0)
    for K in range(1, 4097):
        s = (3**K).bit_length()
        D0 = 2**s - 3**K
        if 2 ** (K // 3) * D0**4 <= (2 * K) ** 6 * 2 ** (4 * s):
            retained.append(K)
            mb = (K * 2**s) // (3 * D0)
            if mb > best[0]:
                best = (mb, K, s)
    out.append(f"  retained K: {len(retained)} (note says 179); largest m bound {best[0]} at K={best[1]}, s={best[2]} (note: 27,155 at K=253, s=401)")
    # all odd starts <= bound reach 1, max steps
    mx, arg = 0, 0
    for n in range(1, best[0] + 1, 2):
        x, t = n, 0
        while x != 1:
            x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
            t += 1
        if t > mx:
            mx, arg = t, n
    out.append(f"  odd starts <= {best[0]}: {(best[0] + 1) // 2} all reach 1; max shortcut time {mx} from {arg} (note: 194 from 26,623)")
    getcontext().prec = 90
    L3 = Decimal(3).ln() / Decimal(2).ln()
    c, d = 766512153894657, 483615324366283
    a, b = 9115015689657667, 5750934602875680
    ok1 = Decimal(c) / Decimal(d) < L3
    gap = Decimal(a) / Decimal(b) - L3
    out.append(f"  c/d < log2 3: {ok1}; a/b - log2 3 = {gap:.3E} > 2^-110 = {Decimal(2) ** -110:.3E}: {gap > Decimal(2) ** -110};"
               f" ad - bc = {a * d - b * c}; b + d > 2^50: {b + d > 2**50}")


def main() -> None:
    LMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    out: list[str] = []
    part_a(out)
    part_b(out, LMAX)
    part_c(out)
    part_d(out)
    print("\n".join(out))


if __name__ == "__main__":
    main()
