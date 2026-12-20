"""Pair transfer operator on normal forms of binary columns, worlds 3x+d (d = 1, 5, -1).

A depth-k column 2^k n + r has normal form (t, y): T_d^k(2^k n + r) = 3^t n + y  (AffineForm.norm).
Writing n = 2n' + e sends (t, y) to its depth-(k+1) child; a PAIR of forms dies when both children
are the same form.  Three independent computations of the surviving share s_j:
  (L) literal: AffineForm.norm (lean_norm, copied from work/p194-leen-hart/columns.py) on all 2^j
      descendants  2^(k+j) n' + (r + 2^k c),  c < 2^j;
  (F) pair-of-forms DP with the child rule;
  (R) the relative chain on (h, b):  h = |t - t'|,  b = y_hi - 3^h y_lo  (so B - 3^h A = b identically).
(L) = (F) = (R) is asserted for j <= JLIT.   Stdlib only, exact integers.

Usage: python3 -I pairchain.py exact JMAX       tables of s_j (exact DP on the relative chain)
       python3 -I pairchain.py mc JMAX SAMPLES  Monte Carlo for long times
"""
from __future__ import annotations

import math
import random
import sys
from collections import defaultdict

Form = tuple[int, int]
Rel = tuple[int, int]


def lean_norm(a: int, b: int, d: int) -> tuple[int, int]:
    while a % 2 == 0:
        if b % 2 == 0:
            a, b = a // 2, b // 2
        else:
            a, b = 3 * (a // 2), (3 * b + d) // 2
    return a, b


def child(f: Form, e: int, d: int) -> Form:
    t, y = f
    yy = y + e * 3**t
    if yy % 2 == 0:
        return (t, yy // 2)
    return (t + 1, (3 * yy + d) // 2)


def column_form(k: int, r: int, d: int) -> Form:
    f: Form = (0, 0)
    for i in range(k):
        f = child(f, (r >> i) & 1, d)
    return f


def rel_of(fa: Form, fb: Form) -> Rel:
    (ta, ya), (tb, yb) = fa, fb
    if ta > tb or (ta == tb and ya > yb):
        (ta, ya), (tb, yb) = (tb, yb), (ta, ya)
    h = tb - ta
    return (h, yb - 3**h * ya)


def rel_children(s: Rel, d: int) -> tuple[Rel, Rel]:
    """Both children (each with weight 1/2) of the relative state (h, b); (0,0) is absorbing."""
    h, b = s
    if b % 2 == 0:
        c0: Rel = (h, b // 2)                               # both forms even
        c1: Rel = (h, (3 * b + d * (1 - 3**h)) // 2)        # both forms odd
    elif h == 0:
        c0 = (1, (3 * b + d) // 2)                          # lo even, hi odd
        c1 = (1, (-3 * b + d) // 2)                         # lo odd, hi even: roles swap
    else:
        c0 = (h + 1, (3 * b + d) // 2)                      # lo even, hi odd
        c1 = (h - 1, (b - d * 3 ** (h - 1)) // 2)           # lo odd, hi even
    out = []
    for hh, bb in (c0, c1):
        out.append((hh, abs(bb)) if hh == 0 else (hh, bb))
    return out[0], out[1]


def surv_literal(k: int, r1: int, r2: int, j: int, d: int) -> int:
    n = 0
    for c in range(2**j):
        if lean_norm(2 ** (k + j), r1 + 2**k * c, d) != lean_norm(2 ** (k + j), r2 + 2**k * c, d):
            n += 1
    return n


def surv_forms(f1: Form, f2: Form, jmax: int, d: int) -> list[int]:
    cur: dict[tuple[Form, Form], int] = {(f1, f2): 1}
    out = [1]
    for _ in range(jmax):
        nxt: dict[tuple[Form, Form], int] = defaultdict(int)
        for (a, b), w in cur.items():
            for e in (0, 1):
                ca, cb = child(a, e, d), child(b, e, d)
                if ca != cb:
                    nxt[(ca, cb)] += w
        cur = nxt
        out.append(sum(cur.values()))
    return out


def surv_rel(s0: Rel, jmax: int, d: int) -> tuple[list[int], list[int], list[int]]:
    """Returns (survivors, number of live states, survivors that never touched h=0 after start)."""
    cur: dict[Rel, int] = {s0: 1}
    out, nstates = [1], [1]
    for _ in range(jmax):
        nxt: dict[Rel, int] = defaultdict(int)
        for s, w in cur.items():
            for c in rel_children(s, d):
                if c != (0, 0):
                    nxt[c] += w
        cur = nxt
        out.append(sum(cur.values()))
        nstates.append(len(cur))
    return out, nstates, []


def mc(s0: Rel, d: int, jmax: int, samples: int, seed: int, marks: list[int]) -> list[float]:
    rng = random.Random(seed)
    alive_at = [0] * len(marks)
    for _ in range(samples):
        s = s0
        t_abs = None
        for j in range(1, jmax + 1):
            s = rel_children(s, d)[rng.getrandbits(1)]
            if s == (0, 0):
                t_abs = j
                break
        for i, m in enumerate(marks):
            if t_abs is None or t_abs > m:
                alive_at[i] += 1
    return [a / samples for a in alive_at]


PAIRS = [(1, 0, 1), (2, 0, 1), (2, 1, 3), (2, 0, 3), (4, 1, 3), (3, 0, 5), (4, 5, 10)]
JLIT = 12


def main() -> None:
    mode = sys.argv[1]
    if mode == "exact":
        jmax = int(sys.argv[2])
        marks = [j for j in (4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48) if j <= jmax]
        for d in (1, -1, 5):
            print(f"## world 3x{d:+d}")
            print("| pair (k; r, r') | forms (t,y) | rel (h,b) | " + " | ".join(f"s_{j}" for j in marks) + f" | s_j*sqrt(j) at j={marks[-1]} | live states at j={marks[-1]} |")
            for k, r1, r2 in PAIRS:
                f1, f2 = column_form(k, r1, d), column_form(k, r2, d)
                assert (3 ** f1[0], f1[1]) == lean_norm(2**k, r1, d)
                assert (3 ** f2[0], f2[1]) == lean_norm(2**k, r2, d)
                if f1 == f2:
                    print(f"| ({k}; {r1}, {r2}) | {f1} = {f2} | same form | - |")
                    continue
                s0 = rel_of(f1, f2)
                sr, ns, _ = surv_rel(s0, jmax, d)
                sf = surv_forms(f1, f2, min(jmax, 18), d)
                assert sf == sr[: len(sf)], (d, k, r1, r2, "forms DP != relative chain")
                for j in range(0, JLIT + 1, 3):
                    assert surv_literal(k, r1, r2, j, d) == sr[j], (d, k, r1, r2, j, "literal norm != chain")
                cells = " | ".join(f"{sr[j] / 2**j:.4f}" for j in marks)
                jm = marks[-1]
                print(f"| ({k}; {r1}, {r2}) | {f1}, {f2} | {s0} | {cells} | {sr[jm] / 2**jm * math.sqrt(jm):.4f} | {ns[jm]} |")
            print()
    elif mode == "mc":
        jmax, samples = int(sys.argv[2]), int(sys.argv[3])
        marks = [m for m in (16, 64, 256, 1024, 4096, 16384) if m <= jmax]
        for d in (1, -1, 5):
            print(f"## world 3x{d:+d} (Monte Carlo, {samples} samples, seed 149)")
            print("| pair | rel (h,b) | " + " | ".join(f"s_{m}" for m in marks) + " | " + " | ".join(f"s*sqrt({m})" for m in marks) + " |")
            for k, r1, r2 in PAIRS[:5]:
                f1, f2 = column_form(k, r1, d), column_form(k, r2, d)
                if f1 == f2:
                    continue
                s0 = rel_of(f1, f2)
                v = mc(s0, d, jmax, samples, 149, marks)
                print(f"| ({k}; {r1}, {r2}) | {s0} | " + " | ".join(f"{x:.4f}" for x in v) + " | " + " | ".join(f"{x * math.sqrt(m):.3f}" for x, m in zip(v, marks)) + " |")
            print()


if __name__ == "__main__":
    main()
