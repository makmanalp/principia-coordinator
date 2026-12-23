"""Cells of the (extra cycles) x (divergence) table for maps T(n) = n/2 (n even), (q*n + d)/2 (n odd).

Stdlib only, exact integers. Dingus177, 23 Dec 2026. Bounds fixed in advance (see MAIN).
A start is 'unresolved' when its orbit passes 2**CAP_BITS or runs STEP_CAP steps without dropping below the
start or closing a cycle; that is NOT a proof of divergence. Run: python3 -I worlds.py
"""

from math import gcd

CAP_BITS = 400
STEP_CAP = 200_000


def step(n: int, q: int, d: int) -> int:
    return n // 2 if n % 2 == 0 else (q * n + d) // 2


def census(q: int, d: int, nmax: int) -> tuple[dict[int, int], int, int]:
    """Return ({cycle minimum: number of starts <= nmax ending there}, unresolved count, first unresolved)."""
    lim = 64 * nmax
    cls: dict[int, int] = {}  # value <= lim -> cycle minimum, or -1 for unresolved
    basin: dict[int, int] = {}
    unresolved = 0
    first_unres = 0
    cap = 1 << CAP_BITS
    for n in range(1, nmax + 1):
        x = n
        path: list[int] = []
        on_path: set[int] = set()
        res = -1
        for _ in range(STEP_CAP):
            if x <= lim and x in cls:
                res = cls[x]
                break
            if x in on_path:
                res = min(path[path.index(x) :])
                break
            if x > cap:
                break
            path.append(x)
            on_path.add(x)
            x = step(x, q, d)
        for y in path:
            if y <= lim:
                cls[y] = res
        if res == -1:
            unresolved += 1
            if not first_unres:
                first_unres = n
        else:
            basin[res] = basin.get(res, 0) + 1
    return basin, unresolved, first_unres


def order2(d: int) -> int:
    k, x = 1, 2 % d
    while x != 1:
        x = x * 2 % d
        k += 1
    return k


def phi(d: int) -> int:
    return sum(1 for a in range(1, d + 1) if gcd(a, d) == 1)


def main() -> None:
    print(
        "# q d nmax | primitive cycle minima (gcd(min,d)=1) | #non-primitive | unresolved (first)"
    )
    rows: list[tuple[int, int, int]] = []
    rows += [(1, d, 20_000) for d in (1, 3, 5, 7, 9, 11, 13, 15, 17, 31, 73)]
    rows += [
        (3, d, 200_000) for d in (1, -1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37)
    ]
    rows += [
        (5, 1, 20_000),
        (5, 3, 20_000),
        (7, 1, 20_000),
        (9, 1, 5_000),
        (11, 1, 5_000),
    ]
    for q, d, nmax in rows:
        basin, unres, first = census(q, d, nmax)
        prim = sorted(m for m in basin if gcd(m, abs(d)) == 1)
        nonprim = sorted(m for m in basin if gcd(m, abs(d)) != 1)
        extra = ""
        if q == 1:
            want = phi(d) // order2(d) if d > 1 else 1
            extra = f" | formula phi(d)/ord_d(2) = {want} {'OK' if want == len(prim) else 'MISMATCH'}"
        share = f"{unres / nmax:.4f}"
        print(
            f"{q} {d:>3} {nmax} | {len(prim)}: {prim[:12]} | {len(nonprim)} | {unres} ({first}) share {share}{extra}"
        )

    # Surgery controls on T = 3x+1 (shortcut form).
    nmax = 200_000
    # (a) one-point plant T'(5) := 10 creates the cycle 5 -> 10 -> 5; count starts captured.
    hit5 = 0
    for n in range(1, nmax + 1):
        x = n
        while x not in (1, 5):
            x = step(x, 3, 1)
        hit5 += x == 5
    print(
        f"plant T'(5)=10: starts <= {nmax} whose T-orbit visits 5 (captured by the planted cycle): {hit5} "
        f"share {hit5 / nmax:.4f}"
    )
    # (b) T-cycles contain no multiple of 3, and no start prime to 3 ever reaches a multiple of 3.
    bad = 0
    for n in range(1, 20_000):
        if n % 3 == 0:
            continue
        x = n
        for _ in range(300):
            x = step(x, 3, 1)
            if x % 3 == 0:
                bad += 1
                break
    print(
        f"starts < 20000 prime to 3 whose T-orbit meets a multiple of 3 within 300 steps: {bad} (must be 0)"
    )


def planted_cells() -> None:
    """Multiplier-1 maps with a planted class: the two cells with a proved divergent orbit."""

    def u(
        n: int, d: int, p: int
    ) -> int:  # x+d world; odd multiples of p are sent to p*n
        if n % 2 == 0:
            return n // 2
        return p * n if n % p == 0 else (n + d) // 2

    for d, p in ((1, 3), (7, 11)):
        cycles: set[int] = set()
        escaped = 0
        nmax = 20_000
        for n in range(1, nmax + 1):
            x = n
            seen: list[int] = []
            while True:
                if (
                    x % 2 == 1 and x % p == 0
                ):  # odd multiple of p: p*x is again one, so the orbit is p^j x
                    escaped += 1
                    break
                if x in seen:
                    cycles.add(min(seen[seen.index(x) :]))
                    break
                seen.append(x)
                x = u(x, d, p)
        print(
            f"planted x+{d}, odd multiples of {p} -> {p}n: cycle minima {sorted(cycles)}; "
            f"starts <= {nmax} entering the planted divergent class: {escaped}"
        )


def label_pairs() -> None:
    """Q(P,b) at callers b = 1 mod 9, arms b and 9b-d, for the three labels, in worlds d = 1, -1, 5.

    R = ends in the cycle through 1, C = ends in another cycle. No start is unresolved in these ranges, so the
    label 'bounded' is constant and Q(bounded, b) holds at every caller counted here."""

    def cyc(n: int, d: int, memo: dict[int, int]) -> int:
        path: list[int] = []
        x = n
        while x not in memo and x not in path:
            path.append(x)
            x = step(x, 3, d)
        res = memo[x] if x in memo else min(path[path.index(x) :])
        for y in path:
            memo[y] = res
        return res

    for d, bmax in ((1, 100_000), (-1, 100_000), (5, 100_000)):
        memo: dict[int, int] = {}
        tot = rc = cc_diff = 0
        for b in range(1, bmax, 9):
            if gcd(b, abs(d)) != 1:
                continue
            a2 = 9 * b - d
            ca, cb = cyc(b, d, memo), cyc(a2, d, memo)
            tot += 1
            ra, rb = ca == 1, cb == 1
            rc += ra != rb
            cc_diff += (not ra) and (not rb) and ca != cb
        print(
            f"world {d:>2}: callers {tot}; arms (R,C) [Q fails for 'reaches 1' and for 'no other cycle']: {rc}; "
            f"arms in two different other cycles [Q holds for all three labels]: {cc_diff}"
        )


if __name__ == "__main__":
    main()
    planted_cells()
    label_pairs()
