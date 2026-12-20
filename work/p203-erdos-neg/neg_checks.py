"""Exact checks for the transfer of the Erdos1135 general-target positive-density proof to 3x-1
(= 3x+1 on negative integers). Stdlib only; all arithmetic exact (int / Fraction).

Worlds: d = +1 is 3x+1, d = -1 is 3x-1, both on positive odd n. Syracuse step T_d(n) = (3n+d)/2^v.
Run: python3 -I neg_checks.py   (bounds fixed below; prints PASS/FAIL per check and the witnesses)
"""

import math
from fractions import Fraction

NMAX = 20001  # odd sources n < NMAX
SMAX = 8  # path lengths s <= SMAX
QMAX = 5  # moduli 3^q, q <= QMAX


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


def syr(n: int, d: int) -> tuple[int, int]:
    """One Syracuse step of 3x+d on odd n: (T(n), exponent)."""
    m = 3 * n + d
    a = v2(m)
    return m >> a, a


def offset_num(word: list[int]) -> int:
    """taoOffsetNum: [] -> 0, a::as -> 3^len(as) + 2^a * offset_num(as) (Lean definition, verbatim)."""
    if not word:
        return 0
    a, rest = word[0], word[1:]
    return 3 ** len(rest) + 2**a * offset_num(rest)


def check_cleared() -> bool:
    """C1: along any s-step path n -> M with chronological exponents w, 3^s n + d*C(w) = 2^W M.
    (Lean: taoAffList_eq_nat_iff_cleared; taoAffList applies the head of the list first, so the list is
    chronological; the ND files pass word.reverse because their words are root-side.) Same C, sign d."""
    ok = True
    for d in (1, -1):
        for n in range(1, 4001, 2):
            x, w = n, []
            for s in range(1, SMAX + 1):
                x, a = syr(x, d)
                w.append(a)
                lhs = 3**s * n + d * offset_num(w)
                if lhs != 2 ** sum(w) * x:
                    print(f"  C1 FAIL d={d} n={n} w={w}")
                    ok = False
    return ok


def check_atom_bound() -> tuple[bool, bool, tuple[int, int, int] | None, Fraction]:
    """C2/C3: source*atom = 3^s n / 2^W versus root M.
    3x+1: 3^s n / 2^W <= M always (Lean: ..._source_mul_atom_le_root, via ndCommonZEdgeDefect_nonneg).
    3x-1: false (witness), but 3^s n / 2^W <= M + 3^s (repair, from C1 and C <= 2^W 3^s)."""
    plus_ok, repair_ok, witness = True, True, None
    worst = Fraction(0)
    for d in (1, -1):
        for n in range(1, NMAX, 2):
            x, W = n, 0
            for s in range(1, SMAX + 1):
                x, a = syr(x, d)
                W += a
                lhs = Fraction(3**s * n, 2**W)
                if d == 1 and lhs > x:
                    plus_ok = False
                if d == -1:
                    if lhs > x and witness is None:
                        witness = (n, s, x)
                    if lhs > x + 3**s:
                        repair_ok = False
                    if x > 2 * 3**s:  # the Lean room hypothesis 2*3^s < M
                        worst = max(worst, lhs / x)
    return plus_ok, repair_ok, witness, worst


def check_defect() -> bool:
    """C2': edge identity 3^q/n = 3^(q+1)/(3n+d) + d*3^q/(n(3n+d)); defect sign = d."""
    for d in (1, -1):
        for n in range(1, 2001, 2):
            q = 3
            lhs = Fraction(3**q, n)
            rhs = Fraction(3 ** (q + 1), 3 * n + d) + d * Fraction(
                3**q, n * (3 * n + d)
            )
            if lhs != rhs:
                return False
    return True


def collapse_source(k: int) -> int:
    """(4^k - 1)/3, the Lean ndA5PreviousPhysicalCollapseSource is pinned only by 3*src+1 = 4^k."""
    return (4**k - 1) // 3


def check_seed() -> bool:
    """C5: seed root in 3x-1. r with 3r-1 = 2^e a; R_k = (3r-1)*src(k) + r has 3R_k - 1 = 4^k(3r-1),
    T_-1(R_k) = T_-1(r), R_k reaches a, and k -> R_k mod 3^q is a bijection on Fin 3^q."""
    for a in [x for x in range(1, 200) if x % 3]:
        e = 1 if a % 3 == 1 else 2  # 3x+1 world uses e = 2 / 1; sign flip swaps them
        if (2**e * a + 1) % 3:
            return False
        r = (2**e * a + 1) // 3
        for k in range(1, 9):
            R = (3 * r - 1) * collapse_source(k) + r
            if 3 * R - 1 != 4**k * (3 * r - 1) or R % 2 == 0:
                return False
            if syr(R, -1)[0] != syr(r, -1)[0]:
                return False
            # R reaches a in 3x-1: 3R-1 = 2^(2k+e) a
            if 3 * R - 1 != 2 ** (2 * k + e) * a:
                return False
        for q in range(1, QMAX):
            res = {((3 * r - 1) * collapse_source(k) + r) % 3**q for k in range(3**q)}
            if len(res) != 3**q:
                return False
    return True


def check_fan() -> bool:
    """C6: terminal fan x -> 4x+d satisfies 3(4x+d)+d = 4(3x+d)."""
    return all(
        3 * (4 * x + d) + d == 4 * (3 * x + d) for d in (1, -1) for x in range(1, 10000)
    )


def syrac_law(n: int, d: int, L: int) -> dict[int, Fraction]:
    """Exact law mod 3^n of the offset S_d = d * sum_j 3^(n-j) 2^-(a_j+...+a_n), a_i iid Geom(1/2) on {1,2,..}.
    Exponent residues mod L = ord_{3^n}(2) = 2*3^(n-1); P(a = r mod L) = 2^-r / (1 - 2^-L), r = 1..L."""
    mod = 3**n
    inv2 = pow(2, -1, mod)
    pr = [Fraction(1, 2**r) / (1 - Fraction(1, 2**L)) for r in range(1, L + 1)]
    # backward DP over j = n..1: state (partial sum, product of 2^-a for a_j..a_n) mod 3^n
    states: dict[tuple[int, int], Fraction] = {(0, 1): Fraction(1)}
    for j in range(n, 0, -1):
        new: dict[tuple[int, int], Fraction] = {}
        for (s, p), w in states.items():
            for r in range(1, L + 1):
                p2 = p * pow(inv2, r, mod) % mod
                s2 = (s + pow(3, n - j, mod) * p2) % mod
                key = (s2, p2)
                new[key] = new.get(key, Fraction(0)) + w * pr[r - 1]
        states = new
    law: dict[int, Fraction] = {}
    for (s, _), w in states.items():
        y = (d * s) % mod
        law[y] = law.get(y, Fraction(0)) + w
    return law


def oscillation(law: dict[int, Fraction], m: int, n: int) -> Fraction:
    """taoZModPowOscillation m n: sum_y |c(y) - 3^m/3^n * (sum of c over y' = y mod 3^m)|."""
    mod, sub = 3**n, 3**m
    fib: dict[int, Fraction] = {}
    for y in range(mod):
        fib[y % sub] = fib.get(y % sub, Fraction(0)) + law.get(y, Fraction(0))
    return sum(
        abs(law.get(y, Fraction(0)) - Fraction(sub, mod) * fib[y % sub])
        for y in range(mod)
    ) + Fraction(0)


def check_syrac(nmax: int = 3) -> bool:
    """C7: law_{-1}(y) = law_{+1}(-y) and equal oscillations, n <= nmax, 1 <= m <= n."""
    ok = True
    for n in range(1, nmax + 1):
        L = 2 * 3 ** (n - 1)
        lp, lm = syrac_law(n, 1, L), syrac_law(n, -1, L)
        mod = 3**n
        if any(lm.get(y, 0) != lp.get((-y) % mod, 0) for y in range(mod)):
            ok = False
        if abs(sum(lp.values()) - 1) > 0:
            ok = False
        for m in range(1, n + 1):
            op, om = oscillation(lp, m, n), oscillation(lm, m, n)
            print(
                f"  C7 n={n} m={m} osc(+1)={float(op):.6g} osc(-1)={float(om):.6g} equal={op == om}"
            )
            ok &= op == om
    return ok


def check_product() -> float:
    """C4: chained frozen-owner constant prod_j (1 + e_j) <= exp(sum e_j), e_j = 3*(9/16)^b_j, b_0 = 200 (Lean floor_twoHundred),
    b_{j+1} >= b_j + b_j/100 (twoHundredOne_mul_floor_le_twoHundred_mul_next_floor); 2000 generations."""
    b, total = 200, Fraction(0)
    for _ in range(2000):
        total += 3 * Fraction(9, 16) ** b
        b = b + b // 100
        if b > 5000:  # remaining terms are below 10^-1200 and geometric; stop
            break
    num, den = total.numerator, total.denominator
    return math.log10(num) - math.log10(den)


def negative_control() -> bool:
    """Broken input: claim the 3x+1 atom bound (no repair term) in 3x-1. Must be rejected (returns True
    when rejected)."""
    n, d = 5, -1
    x, a = syr(n, d)
    return Fraction(3 * n, 2**a) > x  # 15/2 > 7


def main() -> None:
    print(
        "C1 cleared identity, sign d in front of the same offset:",
        "PASS" if check_cleared() else "FAIL",
    )
    print(
        "C2' edge defect identity, defect sign = d:",
        "PASS" if check_defect() else "FAIL",
    )
    plus_ok, repair_ok, wit, worst = check_atom_bound()
    print(
        "C2 3x+1 source*atom <= root (n <",
        NMAX,
        ", s <=",
        SMAX,
        "):",
        "PASS" if plus_ok else "FAIL",
    )
    print("C2 3x-1 transcription false, first witness (n, s, M):", wit)
    print(
        "C3 3x-1 repaired bound source*atom <= M + 3^s:",
        "PASS" if repair_ok else "FAIL",
        f"; worst ratio under room 2*3^s<M: {float(worst):.6f} (<= 3/2 expected)",
    )
    print(
        "C5 seed root R_k = (3r-1)src(k)+r in 3x-1:", "PASS" if check_seed() else "FAIL"
    )
    print("C6 fan 4x+d:", "PASS" if check_fan() else "FAIL")
    print(
        "C7 Syrac law negation and oscillation invariance:",
        "PASS" if check_syrac() else "FAIL",
    )
    print(
        f"C4 chained constant: log10 of the summed excess sum_j 3(9/16)^b_j = {check_product():.2f}"
    )
    print(
        "NEG control (3x+1 atom bound fed to 3x-1 at n=5) rejected:", negative_control()
    )


if __name__ == "__main__":
    main()
