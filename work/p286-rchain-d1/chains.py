"""Return-chain census for backlog #487 (Pandoro286).

Stdlib only.  Words are strings over '0','1' read cyclically; 1 = odd shortcut step.
A return step (n-2c042a003c sec. 1, as in ReturnIncidenceSize.RChain): choose letter A, let B = other
letter, record the cyclic numbers of B's strictly between successive A's.  If exactly two
distinct numbers a < b occur, the new circular word has letter 0 for A B^a and 1 for A B^b
(sub A a b of ReturnIncidence), the new physical blocks are u'(0) = u(A) u(B)^a and
u'(1) = u(A) u(B)^b, and the step records (B_phys, d) = (u(B), b - a).

Checks (all exhaustive in the stated range):
  C1  every chain stopped at the FIRST word with a singleton letter has, at its last step, an
      input word with letter 1 occurring >= 2 times (so hW of ReturnIncidenceHeights.eight holds
      via eight_of_rchain'), for every d including d = 1;
  C2  the exceptional shape (A = 0, a = 0, b = 1, single 1 in the step's letter word) occurs
      only as a step whose INPUT word already has a singleton;
  C3  census: reducible words whose minimal chains end with d = 1 (eight_of_rchain with 2 <= d
      does not apply, eight_of_rchain' does), and words with all d = 1 (then D | 1);
  C4  D | prod G on every reducing chain of every reducible word of an actual cycle (controls).
"""

from __future__ import annotations

import sys
from itertools import product


def returns(w: str, A: str) -> list[int] | None:
    """Cyclic numbers of the other letter between successive A's (None if A absent)."""
    pos = [i for i, ch in enumerate(w) if ch == A]
    if not pos:
        return None
    n = len(w)
    return [((pos[(j + 1) % len(pos)] - pos[j] - 1) % n) if len(pos) > 1 else n - 1
            for j in range(len(pos))]


def step(w: str, u: dict[str, str], A: str):
    """One return step choosing A; returns (new word, new blocks, (B_phys, d), (a, b)) or None."""
    B = "1" if A == "0" else "0"
    r = returns(w, A)
    if r is None:
        return None
    vals = sorted(set(r))
    if len(vals) != 2:
        return None
    a, b = vals
    new = "".join("0" if x == a else "1" for x in r)
    nu = {"0": u[A] + u[B] * a, "1": u[A] + u[B] * b}
    return new, nu, (u[B], b - a), (a, b)


def has_single(w: str) -> bool:
    return w.count("0") == 1 or w.count("1") == 1


def G(B: str, d: int) -> int:
    s, k = len(B), B.count("1")
    return sum(2 ** (j * s) * 3 ** ((d - 1 - j) * k) for j in range(d))


def chains(w: str, u: dict[str, str] | None = None, stop_first: bool = True):
    """All reducing chains from w. Each chain = list of (input word, A, (a,b), (B,d)).
    With stop_first, a chain stops at the first word with a singleton letter."""
    if u is None:
        u = {"0": "0", "1": "1"}
    out = []
    if has_single(w):
        out.append([])
        if stop_first:
            return out
    for A in "01":
        st = step(w, u, A)
        if st is None:
            continue
        new, nu, Bd, ab = st
        for rest in chains(new, nu, stop_first):
            out.append([(w, A, ab, Bd)] + rest)
    return out


def primitive(w: str) -> bool:
    n = len(w)
    return all(w != w[p:] + w[:p] for p in range(1, n) if n % p == 0)


def canon(w: str) -> str:
    return min(w[i:] + w[:i] for i in range(len(w)))


def census(Smax: int) -> None:
    tot_red = 0
    c1_bad = 0
    c2_bad = 0
    shape_nonfirst = 0
    last_d1 = 0
    last_d1_with_big = 0
    all_d1 = 0
    examples: list[str] = []
    for S in range(2, Smax + 1):
        seen = set()
        for bits in product("01", repeat=S):
            w = "".join(bits)
            K = w.count("1")
            if not (0 < K < S and 3 ** K < 2 ** S):
                continue
            cw = canon(w)
            if cw in seen or not primitive(cw):
                continue
            seen.add(cw)
            ch = chains(cw)
            if not ch:
                continue
            tot_red += 1
            # C1: first-singleton chains (stop_first=True gives exactly those)
            for c in ch:
                if c and c[-1][0].count("1") < 2:
                    c1_bad += 1
            # C2: in unrestricted chains, where does the exceptional shape occur?
            for c in chains(cw, stop_first=False):
                for (win, A, (a, b), _) in c:
                    if A == "0" and a == 0 and b == 1:
                        # letter word after the step has a single '1'?  equivalently win has one '1'
                        if win.count("1") == 1:
                            if not has_single(win):
                                c2_bad += 1
                            shape_nonfirst += 1
            m = min(len(c) for c in ch)
            mins = [c for c in ch if len(c) == m]
            if m > 0 and all(c[-1][3][1] == 1 for c in mins):
                last_d1 += 1
                if any(any(st[3][1] >= 2 for st in c) for c in mins):
                    last_d1_with_big += 1
                    if len(examples) < 4:
                        c = mins[0]
                        examples.append(f"{cw} S={S} K={K} steps="
                                        + ";".join(f"A={st[1]} ab={st[2]} B={st[3][0]} d={st[3][1]}"
                                                   for st in c))
            if all(all(st[3][1] == 1 for st in c) for c in ch):
                all_d1 += 1
        print(f"S<={S}: reducible={tot_red} C1_bad={c1_bad} C2_bad={c2_bad} "
              f"shape_steps(nonminimal)={shape_nonfirst} minchains_last_d1={last_d1} "
              f"(with an earlier d>=2: {last_d1_with_big}) all_d1={all_d1}", flush=True)
    for e in examples:
        print("  example:", e)


def cycle_word(x: int, q: int) -> str:
    w, y = [], x
    while True:
        if y % 2:
            w.append("1")
            y = (3 * y + q) // 2
        else:
            w.append("0")
            y //= 2
        if y == x:
            return "".join(w)


def control(x: int, q: int) -> None:
    w = cycle_word(x, q)
    S, K = len(w), w.count("1")
    D = 2 ** S - 3 ** K
    ch = chains(w)
    print(f"control 3x+{q} min {x}: S={S} K={K} D={D} reducible={bool(ch)} "
          f"singleton_now={has_single(w)}")
    for c in ch[:3]:
        P = 1
        for st in c:
            P *= G(*st[3])
        from math import gcd
        print(f"   chain len {len(c)} ds={[st[3][1] for st in c]} prodG={P} "
              f"D|prodG={P % D == 0} gcd(D,prodG)={gcd(D, P)} D/gcd={D // gcd(D, P)}")
    if not ch:
        for A in "01":
            print(f"   A={A}: return counts {sorted(set(returns(w, A) or []))}")


if __name__ == "__main__":
    Smax = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    census(Smax)
    control(1, 1)
    for x in (1, 5, 19, 23, 187, 347):
        control(x, 5)
    # mutated input: a word that is NOT reducible must give no chain; and a broken step rule
    print("near_cycle 10111010:", [[(st[1], st[2], st[3]) for st in c] for c in chains("10111010")])
