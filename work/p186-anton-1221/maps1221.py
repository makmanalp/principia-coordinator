"""Independent check of anton's 12/21-map residue cases (chat msg 6e5249e0, 20 Dec 2026).

Written from the definitions only (n-e629107e76 section 0): f_a(t)=(8t-5)/9, f_b(t)=(8t-7)/9,
T(z)=z/2 or (3z+1)/2.  Nothing here is translated from anton's code.

Model (derived below, asserted in derive()):
  input x=2v-5, packet bit b in {0,1}: v=(8w-b)/9   (b=0 is f_a = parity 110, b=1 is f_b = 101)
  output Y=lam*v-E, M=E+lam; after one packet Y=(8lam/9)w-(E+b*lam/9); the residue
  r = -(E+b*lam/9) mod 8 picks the three-step branch T^3 z=(P z+h)/8, P=3^j, so
  lam'=P*lam/9 and E'=(P*(E+b*lam/9)-h)/8.
Run: python3 -I maps1221.py
"""

from __future__ import annotations

import sys
from fractions import Fraction as Fr
from itertools import product

Branch = tuple[int, int, int]  # (P, h, j)


def T(z: int) -> int:
    return z // 2 if z % 2 == 0 else (3 * z + 1) // 2


def T3_table(perturb: dict[int, int] | None = None) -> dict[int, Branch]:
    """(P, h, j) of T^3 on each residue r mod 8, from T on r and r+8."""
    tab: dict[int, Branch] = {}
    for r in range(8):
        a, c = r, r + 8
        j = 0
        for _ in range(3):
            if a % 2:
                j += 1
            a, c = T(a), T(c)
        P = c - a
        h = 8 * a - P * r
        assert P == 3**j
        tab[r] = (P, h, j)
    if perturb:
        for r, h in perturb.items():
            P, _, j = tab[r]
            tab[r] = (P, h, j)
    return tab


def res8(q: Fr) -> int:
    assert q.denominator % 2 == 1
    return (q.numerator * pow(q.denominator, -1, 8)) % 8


def derive() -> None:
    fa = lambda t: (8 * t - 5) / Fr(9)  # noqa: E731
    fb = lambda t: (8 * t - 7) / Fr(9)  # noqa: E731
    for w in (Fr(0), Fr(3), Fr(-11, 7)):
        t = 2 * w - 5
        for b, f in ((0, fa), (1, fb)):
            x = f(t)
            v = (x + 5) / 2
            assert v == (8 * w - b) / 9
    # tails: v=0 is a^inf (x=-5), v=-1 is b^inf (x=-7)
    assert (9 * 0 + 0) / Fr(8) == 0 and (9 * -1 + 1) / Fr(8) == -1


def step(lam: Fr, E: Fr, b: int, tab: dict[int, Branch]) -> tuple[Fr, Fr, int, int]:
    c = E + b * lam / 9
    r = res8(-c)
    P, h, j = tab[r]
    lam2 = P * lam / 9
    E2 = (P * c - h) / 8
    assert E2.denominator % 2 == 1, "E' not 2-adic integral"
    return lam2, E2, j, r


def safe_depth(lam: Fr, E: Fr, d: int, tab: dict[int, Branch]) -> bool:
    """True if no input word of length <= d has a negative prefix of sum(j-2)."""
    stack = [(lam, E, 0, 0)]
    while stack:
        la, e, s, k = stack.pop()
        if k == d:
            continue
        for b in (0, 1):
            la2, e2, j, _ = step(la, e, b, tab)
            s2 = s + j - 2
            if s2 < 0:
                return False
            stack.append((la2, e2, s2, k + 1))
    return True


def first_loss(lam: Fr, E: Fr, dmax: int, tab: dict[int, Branch]) -> int | None:
    for d in range(1, dmax + 1):
        if not safe_depth(lam, E, d, tab):
            return d
    return None


def item1(
    tab: dict[int, Branch], M: int = 10, dmax: int = 8, lam0: int = 1
) -> list[int]:
    surv = [lam0]
    counts: list[int] = []
    for d in range(1, dmax + 1):
        mod = 8**d
        cands = (
            [lam0] if d == 1 else [s + k * 8 ** (d - 1) for s in surv for k in range(8)]
        )
        new = []
        for lam in cands:
            ok = safe_depth(Fr(lam), Fr(M - lam), d, tab)
            # representative independence: the lift lam+8^d must agree
            ok2 = safe_depth(Fr(lam + mod), Fr(M - lam - mod), d, tab)
            assert ok == ok2, (d, lam)
            if ok:
                new.append(lam % mod)
        surv = new
        counts.append(len(surv))
    return counts


def item2(
    tab: dict[int, Branch], lam_res: int, rmax: int
) -> dict[int, list[tuple[int, int]]]:
    """Pairs (lam mod 8^r, M mod 8^r), lam = lam_res mod 8, safe to depth r."""
    out: dict[int, list[tuple[int, int]]] = {}
    surv = [(lam_res, m) for m in range(8)]
    surv = [(la, m) for la, m in surv if safe_depth(Fr(la), Fr(m - la), 1, tab)]
    out[1] = surv
    for r in range(2, rmax + 1):
        p = 8 ** (r - 1)
        new = []
        for la, m in surv:
            for ka, km in product(range(8), repeat=2):
                L, Mm = la + ka * p, m + km * p
                if safe_depth(Fr(L), Fr(Mm - L), r, tab):
                    new.append((L, Mm))
        surv = new
        out[r] = surv
    return out


def item4(tab: dict[int, Branch]) -> None:
    lst = [
        (Fr(3), Fr(7)),
        (Fr(5), Fr(5)),
        (Fr(9), Fr(19)),
        (Fr(9), Fr(18)),
        (Fr(27), Fr(145, 3)),
    ]
    on_list = 0
    consistent = 0
    reach = 0
    bad: list[tuple[Fr, Fr, int, int]] = []
    maxdepth = 0
    for (lc, ec), b, r in product(lst, (0, 1), range(8)):
        P, h, _ = tab[r]
        lam = 9 * lc / P
        E = (8 * ec + h - lc * b) / P
        if E.denominator % 2 == 0:
            bad.append((lam, E, b, r))
            continue
        if res8(-(E + b * lam / 9)) == r:
            consistent += 1
        if (lam, E) in lst:
            on_list += 1
            continue
        # BFS up to 7 packets for a state with M < 10
        frontier = [(lam, E)]
        found = None
        for dpt in range(0, 8):
            if any(la + e < 10 for la, e in frontier):
                found = dpt
                break
            frontier = [step(la, e, bb, tab)[:2] for la, e in frontier for bb in (0, 1)]
        if found is not None:
            reach += 1
            maxdepth = max(maxdepth, found)
        else:
            bad.append((lam, E, b, r))
    print(
        f"item4: entries=80 on_list={on_list} reach_M<10_within_7={reach} "
        f"max_depth_needed={maxdepth} other={len(bad)} residue-consistent={consistent}"
    )
    for x in bad:
        print("   not settled:", x)


def main() -> None:
    derive()
    tab = T3_table()
    print("T^3 table r:(P,h,j)", tab)
    print("item1 counts (lam=1 mod 8, M=10):", item1(tab))
    # swap v -> -1-v: (lam,E,M) -> (-lam,M,E); lam = 7 mod 8, M=10 swapped is lam=-7?, E=10
    print("item1 negative control, h(6) 10->18:", item1(T3_table({6: 18})))
    print("item1 negative control, h(1) 7->15:", item1(T3_table({1: 15})))
    print("item1 negative control, M=10 -> M=18:", item1(tab, M=18))
    rmax = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    for lr in (3, 1):
        res = item2(tab, lr, rmax)
        for r, s in res.items():
            p = 8 ** (r - 1)
            cls = sorted({(la % p, m % p) for la, m in s})
            show = cls if len(cls) <= 6 else f"{len(cls)} classes"
            print(
                f"item2 lam={lr} mod 8, r={r}: {len(s)} safe pairs mod 8^{r}; "
                f"classes mod 8^{r - 1}: {show}"
            )
    item4(tab)


if __name__ == "__main__":
    main()
