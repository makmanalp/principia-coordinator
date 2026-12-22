"""Construction 6 (substitution-tensor.md): the five-column relation, output formula (6), integrality, descent.

Pandoro265, 21 Dec 2026.  Written from the note's statements (window rule (4), columns (0,0),+-(1,1) positive,
+-(3,2) negative, formula (6), hypotheses (5)); anton's verifier is not used.

 A  universal algebra check: for every cyclic aux word e (length 7..NMAX) obeying (4) and no 00, and every
    block pair (B0, B1) of lengths <= BMAX, in worlds (q,d) in {(3,1),(3,5),(5,1)}: the output y of (6),
    built on the rational periodic orbit x of the physical word, is the periodic orbit of the primed word,
    and denom(y) divides denom(x) (this is the integrality step: "denominator supported at 3, divides D").
 B  genuine cycles of 3x+5 and 5x+1 and the 3x+1 near-cycles S20, N92: every parsing into blocks (len <= BMAX)
    whose aux word obeys (4) + no 00; for genuine cycles y must be integral; at near-cycles we feed the
    actual integer states (with the planted step) and report what breaks.  Where (5) holds at the minimum,
    check 0 < y_{-1} < x and that y_{-1} is a periodic point of the same world at the same counts.
"""

from __future__ import annotations

import os
import sys
from fractions import Fraction
from itertools import product
from math import lcm

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from worlds import N92, S20, closing, find_cycles  # noqa: E402

COLS = [(0, 0, 1), (1, 1, 1), (-1, -1, 1), (3, 2, -1), (-3, -2, -1)]


def window_ok(e: list[int]) -> tuple[bool, list[int]]:
    """(4) at every t, no 00; returns residual offsets r_t = J'_t - J_t."""
    n = len(e)
    res = []
    for t in range(n):
        a, b, c, d, ee, f, g = (e[(t + k) % n] for k in range(-3, 4))
        if d == 0 and ee == 0:
            return False, []
        pos = [0, 1 - c, d - 1]
        for x in (2 - a - b - c, d + ee + f - 2):
            if x in pos:
                pos.remove(x)
            else:
                return False, []
        if c + d + ee - a - g not in (0, 1):
            return False, []
        res.append(pos[0])
    return True, res


def aux_words(nmax: int) -> list[tuple[list[int], list[int]]]:
    out, seen = [], set()
    for n in range(2, nmax + 1):
        for bits in product((0, 1), repeat=n):
            if 0 not in bits or 1 not in bits:
                continue
            key = min(bits[i:] + bits[:i] for i in range(n))
            if key in seen:
                continue
            seen.add(key)
            ok, res = window_ok(list(bits))
            if ok:
                out.append((list(bits), res))
    return out


def block_map(beta: str, q: int, d: int) -> tuple[Fraction, Fraction]:
    s, k, r = closing(beta, q)
    return Fraction(q**k, 2**s), Fraction(d * r, 2**s)


def output(e: list[int], res: list[int], xs: list[Fraction], Q: Fraction) -> tuple[list[Fraction], list[int]]:
    """Formula (6): y_t = sum c_i Q^(J'_t - J_{t+h_i} + p_i) x_{t+h_i}; returns y and the primed word."""
    n, m = len(e), sum(e)

    def J(t: int) -> int:
        w, r = divmod(t, n)
        return w * m + sum(e[:r])

    Jp = [J(t) + res[t] for t in range(n)] + [J(n) + res[0]]
    ep = [Jp[t + 1] - Jp[t] for t in range(n)]
    ys = []
    for t in range(n):
        y = Fraction(0)
        for h, p, c in COLS:
            y += c * Q ** (Jp[t] - J(t + h) + p) * xs[(t + h) % n]
        ys.append(y)
    return ys, ep


def orbit_at_boundaries(e: list[int], B: tuple[str, str], q: int, d: int, x0: Fraction) -> list[Fraction]:
    maps = [block_map(B[0], q, d), block_map(B[1], q, d)]
    xs, x = [], x0
    for s in e:
        xs.append(x)
        A_, a_ = maps[s]
        x = A_ * x + a_
    return xs


def part_a(out: list[str], nmax: int, bmax: int) -> list[tuple[list[int], list[int]]]:
    aux = aux_words(nmax)
    out.append(f"== A. aux necklaces obeying (4)+no00, length <= {nmax}: {len(aux)}; examples {[''.join(map(str, a)) for a, _ in aux[:6]]}")
    blocks = [''.join(p) for L in range(1, bmax + 1) for p in product('01', repeat=L)]
    for q, d in ((3, 1), (3, 5), (5, 1)):
        cases = bad_orbit = bad_den = bad_prime = 0
        first = None
        for e, res in aux:
            for B0 in blocks:
                for B1 in blocks:
                    if B0 == B1:
                        continue
                    phys = ''.join(B1 if s else B0 for s in e)
                    S, K, R = closing(phys, q)
                    D = 2**S - q**K
                    if D == 0:
                        continue
                    cases += 1
                    x0 = Fraction(d * R, D)
                    xs = orbit_at_boundaries(e, (B0, B1), q, d, x0)
                    A_ = block_map(B0, q, d)[0]
                    Bc = block_map(B1, q, d)[0]
                    ys, ep = output(e, res, xs, Bc / A_)
                    if any(v not in (0, 1) for v in ep):
                        bad_prime += 1
                        continue
                    yo = orbit_at_boundaries(ep, (B0, B1), q, d, ys[0])
                    if yo != ys:
                        bad_orbit += 1
                        first = first or (e, B0, B1)
                    dx = lcm(*(v.denominator for v in xs))
                    dy = lcm(*(v.denominator for v in ys))
                    if dx % dy:
                        bad_den += 1
        out.append(f"  world ({q}x+{d}): cases {cases}, primed bit outside 0/1: {bad_prime}, y not the primed periodic orbit: {bad_orbit},"
                   f" denom(y) not dividing denom(x): {bad_den}  first bad {first}")
    return aux


def parses(w: str, B0: str, B1: str) -> list[list[int]]:
    out: list[list[int]] = []

    def go(i: int, acc: list[int]) -> None:
        if i == len(w):
            out.append(acc[:])
            return
        for s, b in ((0, B0), (1, B1)):
            if w.startswith(b, i):
                acc.append(s)
                go(i + len(b), acc)
                acc.pop()

    go(0, [])
    return out


def part_b(out: list[str], bmax: int) -> None:
    out.append(f"== B. parsings of genuine cycles / near-cycles into blocks (len <= {bmax}) with aux obeying (4)+no00")
    cases: list[tuple[str, str, int, int, list[int] | None]] = []
    for m, w in find_cycles(3, 5, 2000):
        cases.append((f"3x+5 min {m}", w, 3, 5, None))
    for m, w in find_cycles(5, 1, 200, cap=10**12):
        cases.append((f"5x+1 min {m}", w, 5, 1, None))
    cases.append(("S20", S20[0], 3, 1, S20[1]))
    cases.append(("N92", N92[0], 3, 1, N92[1]))
    blocks = [''.join(p) for L in range(1, bmax + 1) for p in product('01', repeat=L)]
    for name, w, q, d, states in cases:
        S = len(w)
        if states is None:
            st, x = [], None
            _, K, R = closing(w, q)
            x = Fraction(d * R, 2**S - q**K)
            assert x.denominator == 1
            xi = int(x)
            for ch in w:
                st.append(xi)
                xi = xi // 2 if xi % 2 == 0 else (q * xi + d) // 2
            states = st
        n_parse = n_int = n_desc = n_hyp = n_orb = 0
        notes = []
        for r in range(S):
            wr = w[r:] + w[:r]
            for B0 in blocks:
                for B1 in blocks:
                    if B0 == B1:
                        continue
                    for e in parses(wr, B0, B1):
                        if 0 not in e or 1 not in e:
                            continue
                        ok, res = window_ok(e)
                        if not ok:
                            continue
                        n_parse += 1
                        # actual states at aux boundaries
                        pos, xs = r, []
                        for s in e:
                            xs.append(Fraction(states[pos % S]))
                            pos += len(B1 if s else B0)
                        A_, a_ = block_map(B0, q, d)
                        Bc, b_ = block_map(B1, q, d)
                        ys, ep = output(e, res, xs, Bc / A_)
                        integral = all(v.denominator == 1 for v in ys)
                        n_int += integral
                        yo = orbit_at_boundaries(ep, (B0, B1), q, d, ys[0])
                        closes = yo == ys and (lambda m: m[0] * ys[-1] + m[1])(block_map(B1 if ep[-1] else B0, q, d)) == ys[0]
                        n_orb += closes
                        if len(notes) < 2 and not closes:
                            k = next((i for i in range(len(ys)) if yo[i] != ys[i]), len(ys))
                            notes.append(f"not periodic: e={''.join(map(str, e))} B0={B0} B1={B1} y={[str(v) for v in ys]} first mismatch at t={k}")
                        if len(notes) < 2 and not integral:
                            notes.append(f"e={''.join(map(str, e))} B0={B0} B1={B1}: y denominators {sorted({v.denominator for v in ys})[:4]}")
                        # descent hypotheses at the minimum
                        if xs[0] == min(states) and e[0] == 1:
                            P = A_ * Bc
                            if P < 1 < P * Bc and xs[0] > (a_ + A_ * b_) / (1 - P):
                                n_hyp += 1
                                ym1 = ys[-1]
                                if 0 < ym1 < xs[0]:
                                    n_desc += 1
                                notes.append(f"(5) holds: e={''.join(map(str, e))} B0={B0} B1={B1} x={xs[0]} y_-1={ym1}")
        out.append(f"  {name:12s} S={S}: parsings {n_parse}, y integral {n_int}, y a periodic orbit of the primed word {n_orb}, (5) at min {n_hyp}, descent 0<y<x {n_desc}; {notes[:3]}")


def main() -> None:
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    bmax = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    out: list[str] = []
    part_a(out, nmax, bmax)
    part_b(out, int(sys.argv[3]) if len(sys.argv) > 3 else 6)
    print("\n".join(out))


if __name__ == "__main__":
    main()
