"""Exact checks for the T_d steering transfer (think-5d0fb118ee4d). Stdlib only.

T_d(x) = x/2 (x even), (3x+d)/2 (x odd), gcd(d,6)=1. Arm states follow the landed
AffineCriterionSteerCore.ArmState.stepOrd literally, with T replaced by T_d.
Bounds are fixed in advance (see BOUNDS); every check is exhaustive or seeded.
"""

from __future__ import annotations

import random
import sys

DS = [1, 5, 7, 11, 13, 23, 25, 29, 35, 1091]
BOUNDS = {
    "states": 20000,
    "emax": 8,
    "cmax": 10**6,
    "nmax": 10**5,
    "merge_r": 2**12,
    "Jmax": 2,
}


def T(d: int, x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + d) // 2


def step_ord(
    d: int, w: int, J: int, st: tuple[int, int, int, int], bit: int
) -> tuple[int, int, int, int]:
    e0, e1, c0, c1 = st
    v0 = (w**J) * 3**e0 * bit + c0
    v1 = (w**J) * 3**e1 * bit + c1
    return (e0 + v0 % 2, e1 + v1 % 2, T(d, v0), T(d, v1))


def rel(st: tuple[int, int, int, int]) -> tuple[int, int]:
    e0, e1, c0, c1 = st
    if e0 <= e1:
        return (e1 - e0, c1 - 3 ** (e1 - e0) * c0)
    return (e0 - e1, c0 - 3 ** (e0 - e1) * c1)


def t1_moves(h: int, B: int) -> set[tuple[int, int]]:
    """The two T_1 relative moves from (h, B) (signed offset, ordered grade), by parity case."""
    if B % 2 == 0:  # same parity: both even or both odd
        return {(h, B // 2), (h, (3 * B + (1 - 3**h)) // 2)}
    # different parity: hi odd (grade up) or lo odd (grade down / swap at h=0)
    up = (h + 1, (3 * B + 1) // 2)
    if h >= 1:
        down = (h - 1, (B - 3 ** (h - 1)) // 2)
    else:  # h=0, lo odd: lo becomes the higher arm; offset re-signed
        down = (1, (-3 * B + 1) // 2)
    return {up, down}


def check_conjugation(rng: random.Random) -> list[str]:
    out = []
    for d in DS:
        bad = 0
        two = 0
        for _ in range(BOUNDS["states"]):
            J = rng.randint(1, BOUNDS["Jmax"])
            e0 = rng.randint(0, BOUNDS["emax"])
            e1 = rng.randint(0, BOUNDS["emax"])
            c0 = rng.randint(-BOUNDS["cmax"], BOUNDS["cmax"])
            h = abs(e1 - e0)
            B = rng.randint(-BOUNDS["cmax"], BOUNDS["cmax"])
            # choose c1 so that the offset is d*B
            if e0 <= e1:
                c1 = d * B + 3**h * c0
                st = (e0, e1, c0, c1)
            else:
                c1 = c0
                c0 = d * B + 3**h * c1
                st = (e0, e1, c0, c1)
            hb, b = rel(st)
            assert hb == h and b == d * B
            got = set()
            for bit in (0, 1):
                h2, b2 = rel(step_ord(d, 3, J, st, bit))
                if b2 % d != 0:
                    bad += 1
                    continue
                got.add((h2, b2 // d))
            exp = t1_moves(h, B)
            # at grade 0 the sign convention of rel() is |.|-free: compare up to sign at h2=0
            norm = lambda s: {(a, abs(x)) if a == 0 else (a, x) for a, x in s}
            if norm(got) != norm(exp):
                bad += 1
            if len(got) == 2:
                two += 1
        out.append(
            f"C1 d={d}: conjugation mismatches {bad} / {BOUNDS['states']}; two distinct moves in {two}"
        )
    return out


def check_negative(rng: random.Random) -> list[str]:
    """Mutations: (a) d=5 with offset not divisible by 5 never reaches offset 0 mod 5;
    (b) using T_1's moves on T_d offsets without dividing by d fails."""
    out = []
    d = 5
    hits = 0
    for _ in range(2000):
        st = (0, 0, rng.randint(1, 10**6), 0)
        st = (0, 0, st[2], st[2] + rng.choice([1, 2, 3, 4]))
        for _ in range(60):
            st = step_ord(d, 3, 1, st, rng.randint(0, 1))
            if rel(st)[1] % 5 == 0:
                hits += 1
                break
    out.append(
        f"N1 d=5, offset 1..4 mod 5: walks reaching offset 0 mod 5 within 60 steps: {hits} / 2000 (expect 0)"
    )
    d = 29
    mism = 0
    first = None
    for _ in range(2000):
        c0 = rng.randint(1, 10**6)
        B = rng.randint(1, 10**4)
        st = (0, 2, c0, 9 * c0 + d * B)
        for bit in (0, 1):
            h2, b2 = rel(step_ord(d, 3, 1, st, bit))
            if (h2, b2) not in t1_moves(2, d * B):
                mism += 1
                first = first or (st, bit, (h2, b2))
    out.append(
        f"N2 d=29, T_1 moves applied to b=dB (no rescale): mismatches {mism} / 4000; first {first}"
    )
    return out


def check_division() -> list[str]:
    out = []
    for d in DS:
        bad = 0
        for n in range(0, BOUNDS["nmax"]):
            Z = 9 * n + 2 * d
            ok = (
                T(d, T(d, 4 * n)) == n
                and T(d, T(d, 12 * n + 2 * d)) == Z
                and (Z + 4 * d) % 3 == 0
                and (Z + 4 * d) // 3 == 3 * n + 2 * d
            )
            bad += not ok
        out.append(
            f"C2 d={d}: division identities T^2(4n)=n, T^2(12n+2d)=9n+2d, (Z+4d)/3=3n+2d: fails {bad} / {BOUNDS['nmax']};"
            f" 3 | 4d: {(4 * d) % 3 == 0}"
        )
    # offset rule under division: b -> (b - b0)/3^j (hi arm) and b -> b + 3^h b0 (lo arm), b0 = -4d, j = 1
    return out


def mod_step(d: int, M: int, par: int, x: int) -> int:
    inv2 = (M + 1) // 2
    return (inv2 * ((3 * x + d) if par else x)) % M


def check_reach(M: int = 9) -> list[str]:
    """Common-length reach of r0 = 2d mod M under T_d mod M; compare with d=1 via x -> d x."""
    out = []
    for d in DS:
        r0 = (2 * d) % M
        L0 = None
        for L in range(1, 30):
            ok = True
            for x in range(M):
                cur = {x}
                for _ in range(L):
                    cur = {mod_step(d, M, p, y) for y in cur for p in (0, 1)}
                if r0 not in cur:
                    ok = False
                    break
            if ok:
                L0 = L
                break
        conj = all(
            mod_step(d, M, p, (d * x) % M) == (d * mod_step(1, M, p, x)) % M
            for x in range(M)
            for p in (0, 1)
        )
        out.append(
            f"C3 d={d} M={M}: every residue reaches r0=2d mod {M} in L0={L0} steps; x->dx conjugation exact: {conj}"
        )
    return out


def merge_bit(st: tuple[int, int, int, int]) -> int:
    e0, e1, c0, c1 = st
    if e0 == e1:
        if c0 == c1:
            return 0
        return int(min(c0, c1) % 2 != 0)
    clow = c0 if e0 <= e1 else c1
    b = rel(st)[1]
    if b == 0:
        return int(clow % 2 == 0)
    if b % 2 == 0:
        return int(clow % 2 != 0)
    return int(clow % 2 == 0)


def check_merge() -> list[str]:
    """Literal mergeBit rule on T_d arm states started at (r, r+d): merge time vs d=1 at (r, r+1)."""
    out = []
    for J in (1, 2):
        base = None
        for d in DS:
            times = []
            fail = 0
            for r in range(1, BOUNDS["merge_r"]):
                st = (0, 0, r, r + d)
                t = 0
                while not (st[0] == st[1] and st[2] == st[3]) and t < 200:
                    st = step_ord(d, 3, J, st, merge_bit(st))
                    t += 1
                if t >= 200:
                    fail += 1
                times.append(t)
            if base is None:
                base = times
            same = sum(a == b for a, b in zip(times, base))
            out.append(
                f"C4 J={J} d={d}: unmerged after 200 steps {fail}; max merge time {max(times)}; "
                f"merge time equal to d=1 at {same}/{len(times)} starts"
            )
    return out


def check_uniform() -> list[str]:
    """Merger statistic x vs x+d at equal clocks, by residue class mod d (units), depth t."""
    out = []
    t = 12
    for d in (1, 5, 29, 1091):
        tot = 0
        merged = 0
        per = {}
        X = 2**20
        for x in range(X, X + 2**16):
            if d > 1 and x % d == 0:
                continue
            a, b = x, x + d
            m = 0
            for _ in range(t):
                a, b = T(d, a), T(d, b)
                if a == b:
                    m = 1
                    break
            tot += 1
            merged += m
            c = x % d
            s = per.setdefault(c, [0, 0])
            s[0] += 1
            s[1] += m
        shares = [v[1] / v[0] for v in per.values()]
        out.append(
            f"C5 d={d}: merged within {t} steps {merged}/{tot} = {merged / tot:.4f}; over {len(per)} unit classes"
            f" x mod d: min share {min(shares):.4f}, max share {max(shares):.4f}"
        )
    return out


def main() -> None:
    rng = random.Random(388)
    for f in (check_conjugation, check_negative):
        for line in f(rng):
            print(line, flush=True)
    for f in (check_division, check_reach, check_merge, check_uniform):
        for line in f():
            print(line, flush=True)


if __name__ == "__main__":
    sys.setrecursionlimit(10000)
    main()
