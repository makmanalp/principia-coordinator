"""Pandoro420: alfredrossi's two-table formula (n-b4e668349e (1)) vs exact integer elimination (p415 index.py).

Formula, written from the note's statement only: t_i = 2^{A_i}/3^i, w_i = 1/t_i. For a node list u interpolate
f_u(u_i) = a_i in degree < K; c(u) = reduced numerator of the rational gcd of the nonconstant coefficients.
Claim: [Z^K:E_K] = V prod N_i * e with e = c(t)_(2) * c(w)_odd, and [Z^K:E_{K+1}] = V prod N_i.
Broken controls: swap the 2-part and odd part; drop the w table (e = c(t)); drop the t table (e = c(w)).
Stdlib only. Usage: python3 -I twotable.py [paths|cycles|synth|special|all]
"""

from __future__ import annotations

import os
import random
import sys
from fractions import Fraction
from math import gcd, lcm

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "p415-orders"))
sys.path.insert(0, os.path.join(HERE, "..", "p414-lap"))
from cycles import find_cycles  # noqa: E402
from index import formula, index_E, path_data  # noqa: E402


def interp_coeffs(u: list[Fraction], a: list[int]) -> list[Fraction]:
    """Coefficients c_0..c_{K-1} of the unique f with deg f < K, f(u_i) = a_i (Vandermonde solve, exact)."""
    K = len(u)
    M = [[u[i] ** j for j in range(K)] + [Fraction(a[i])] for i in range(K)]
    for col in range(K):
        piv = next(r for r in range(col, K) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(K):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return [M[i][K] for i in range(K)]


def c_of(u: list[Fraction], a: list[int]) -> int:
    cs = [x for x in interp_coeffs(u, a)[1:] if x != 0]
    num = 0
    den = 1
    for x in cs:
        num = gcd(num, x.numerator)
        den = lcm(den, x.denominator)
    assert gcd(num, den) == 1
    return num


def two_part(b: int) -> int:
    return b & -b


def p3(b: int) -> int:
    r = 1
    while b % 3 == 0:
        b //= 3
        r *= 3
    return r


def predictions(a: list[int], As: list[int]) -> dict[str, int]:
    K = len(a)
    t = [Fraction(2 ** As[i], 3 ** (i + 1)) for i in range(K)]
    w = [1 / x for x in t]
    ct, cw = c_of(t, a), c_of(w, a)
    return {
        "formula": two_part(ct) * (cw // two_part(cw)),
        "swap": two_part(cw) * (ct // two_part(ct)),
        "t_only": ct,
        "w_only": cw,
        "odd_only": cw // two_part(cw),
        "three_from_t": two_part(ct) * p3(ct) * (cw // two_part(cw) // p3(cw)),
    }


STATS: dict[str, int] = {
    "cases": 0,
    "formula_ok": 0,
    "degK1_ok": 0,
    "e_div_g": 0,
    "swap_ok": 0,
    "t_only_ok": 0,
    "w_only_ok": 0,
    "odd_only_ok": 0,
    "three_from_t_ok": 0,
    "e>1": 0,
    "2|e": 0,
    "3|e": 0,
    "p>=5|e": 0,
    "e<g": 0,
}
MISMATCH: list[str] = []


def check(tag: str, a: list[int], As: list[int], verbose: bool = False) -> None:
    if len(set(a)) != len(a) or len(a) < 2:
        return
    V, Np, g = formula(a, As)
    base = V * Np
    iK = index_E(a, As, len(a))
    iK1 = index_E(a, As, len(a) + 1)
    assert iK is not None and iK % base == 0, (tag, a, As)
    e_true = iK // base
    pr = predictions(a, As)
    STATS["cases"] += 1
    STATS["formula_ok"] += pr["formula"] == e_true
    STATS["degK1_ok"] += iK1 == base
    STATS["e_div_g"] += g % e_true == 0
    for k in ("swap", "t_only", "w_only", "odd_only", "three_from_t"):
        STATS[k + "_ok"] += pr[k] == e_true
    STATS["e>1"] += e_true > 1
    STATS["2|e"] += e_true % 2 == 0
    STATS["3|e"] += e_true % 3 == 0
    r = e_true // two_part(e_true)
    while r % 3 == 0:
        r //= 3
    STATS["p>=5|e"] += r > 1
    STATS["e<g"] += e_true < g
    if pr["formula"] != e_true or iK1 != base:
        MISMATCH.append(
            f"{tag} a={a} A={As} e_true={e_true} pred={pr} idxK1/base={Fraction(iK1 or 0, base)}"
        )
    if verbose:
        print(
            f"{tag}: K={len(a)} a={a} A={As} g={g} e_true={e_true} index={iK} pred={pr}"
        )


def run_paths() -> None:
    starts = list(range(3, 400, 2)) + [
        703,
        27,
        871,
        6171,
        77031,
        140707679,
        24873078443984353030190456309599,
    ]
    for x0 in starts:
        for K in range(2, 8):
            a, As = path_data(x0, 1, K)
            check(
                f"path{x0}",
                a,
                As,
                verbose=(x0, K)
                in {
                    (27, 2),
                    (27, 3),
                    (703, 3),
                    (140707679, 5),
                    (24873078443984353030190456309599, 5),
                },
            )


def run_cycles() -> None:
    for c in [
        -1,
        -5,
        -7,
        -11,
        -13,
        -17,
        5,
        7,
        11,
        13,
        17,
        19,
        23,
        25,
        29,
        31,
        35,
        37,
        41,
        43,
        47,
        49,
        53,
        55,
        59,
        61,
        65,
        67,
        71,
        73,
        77,
        79,
        83,
        85,
        89,
        91,
        95,
        97,
        101,
        103,
        107,
        115,
        125,
        133,
        137,
        143,
        151,
        175,
        187,
        209,
        221,
        247,
        325,
    ]:
        for _cc, (xs, es) in find_cycles(c, 3000, 9):
            K = len(xs)
            if K < 2:
                continue
            # every rotation (date 0 = any state), reading (i): a_i = (x_i + c)/2
            for rot in range(K):
                xx = (xs[rot:] + xs[:rot]) * 2
                ee = (es[rot:] + es[:rot]) * 2
                As = [sum(ee[:i]) for i in range(1, K + 1)]
                a = [(xx[i] + c) // 2 for i in range(1, K + 1)]
                check(
                    f"cyc c={c} m={xs[0]} rot={rot}",
                    a,
                    As,
                    verbose=(c == 65 and xs[0] == 247 and rot == 0),
                )


def run_synth(n: int = 400, seed: int = 420) -> None:
    rnd = random.Random(seed)
    for _ in range(n):
        K = rnd.choice([2, 3, 3, 4, 4, 5, 5, 6, 7])
        s = rnd.choice(
            [
                1,
                2,
                3,
                4,
                5,
                6,
                7,
                8,
                9,
                10,
                12,
                13,
                15,
                16,
                21,
                24,
                25,
                27,
                32,
                35,
                45,
                63,
                81,
                105,
            ]
        )
        base = rnd.randint(-50, 50)
        a = [base + s * x for x in rnd.sample(range(-40, 40), K)]
        As = sorted(rnd.sample(range(1, 3 * K + 6), K))
        check(f"synth s={s}", a, As)
    # the note's own synthetic family, s = 1..48
    for s in range(1, 49):
        K = 2 + (s % 6)
        a = [5 - s + (s + 1) * (j + 1) * (j + 2) for j in range(K)]
        As, acc = [], 0
        for j in range(K):
            acc += 1 + ((s * j + 2 * j + s) % 4)
            As.append(acc)
        check(f"notesynth s={s}", a, As)


def run_special() -> None:
    # data built to make 2- and 3-parts appear: a_i in progressions mod 2^k / 3^k matched to the nodes
    rnd = random.Random(7)
    for _ in range(150):
        K = rnd.choice([2, 3, 4, 5])
        As = sorted(rnd.sample(range(1, 2 * K + 4), K))
        q = rnd.choice([2, 4, 8, 16, 3, 9, 27, 81, 6, 12, 18, 36, 5, 25, 7, 49])
        # a_i = c0 + q * (poly in t_i or w_i with small integer coeffs), cleared to integers when possible
        t = [Fraction(2 ** As[i], 3 ** (i + 1)) for i in range(K)]
        u = t if rnd.random() < 0.5 else [1 / x for x in t]
        coeffs = [rnd.randint(-3, 3) for _ in range(K)]
        vals = [sum(cf * ui**j for j, cf in enumerate(coeffs)) for ui in u]
        den = 1
        for v in vals:
            den = lcm(den, v.denominator)
        a = [int(q * v * den) + 11 for v in vals]
        check(f"special q={q}", a, As)


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    if mode in ("paths", "all"):
        run_paths()
    if mode in ("cycles", "all"):
        run_cycles()
    if mode in ("synth", "all"):
        run_synth()
    if mode in ("special", "all"):
        run_special()
    print("STATS", STATS)
    print("MISMATCHES", len(MISMATCH))
    for m in MISMATCH[:30]:
        print("  ", m)
