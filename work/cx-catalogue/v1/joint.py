"""Joint-world table for the counterexample catalogue (v1, Pandoro425). Stdlib only, exact integers.

Worlds (shortcut maps on positive integers):
  3x+1   T(n) = n/2 or (3n+1)/2                    (sanity: no extra class below N)
  3x+5   T(n) = n/2 or (3n+5)/2, n prime to 5       (real cycles 19, 23, 187, 347)
  3x-1   T(n) = n/2 or (3n-1)/2                     (real cycles 5, 17)
  5x+1   T(n) = n/2 or (5n+1)/2                     (real cycles 13, 17; most starts escape: heuristic divergence)
  R      T(n) = n/2 or (3n+e(n))/2, e(n) in {1, 5} by a fixed hash of n (random-map control: not affine)

Every start n <= N is followed until it meets a known point, closes a cycle, or exceeds CAP ("escaped").
Statements are tested in the transferred form for 3x+d (residues r -> d r, offsets c -> d c, sizes scaled by |d|)
and in the literal form (plus a named analogue) for 5x+1 and R.  Output: joint_results.json.
Usage: python3 -I joint.py [--N 18] [--cap 60]
"""

from __future__ import annotations

import argparse
import json
from collections.abc import Callable
from dataclasses import dataclass, field
from fractions import Fraction
from math import gcd, log
from pathlib import Path


def e_hash(n: int) -> int:
    """Fixed pseudo-random offset for the control map R (Knuth multiplicative hash, one bit)."""
    return 1 if ((n * 2654435761) & 0xFFFFFFFF) >> 31 == 0 else 5


@dataclass
class Spec:
    name: str
    a: int  # multiplier on odd n
    d: int | None  # offset (None for R)
    step: Callable[[int], int]
    affine: bool


def mk(a: int, d: int) -> Spec:
    return Spec(
        f"{a}x{d:+d}", a, d, lambda n: n // 2 if n % 2 == 0 else (a * n + d) // 2, True
    )


SPECS = [
    mk(3, 1),
    mk(3, 5),
    mk(3, -1),
    mk(5, 1),
    Spec(
        "R",
        3,
        None,
        lambda n: n // 2 if n % 2 == 0 else (3 * n + e_hash(n)) // 2,
        False,
    ),
]


@dataclass
class World:
    spec: Spec
    N: int
    cap: int
    label: dict[int, int] = field(
        default_factory=dict
    )  # start -> cycle minimum, or -1 = escaped
    cycles: dict[int, tuple[int, ...]] = field(default_factory=dict)  # min -> points
    main: int = 0

    def extra(self) -> list[tuple[int, ...]]:
        return [c for m, c in sorted(self.cycles.items()) if m != self.main]


def build(spec: Spec, N: int, cap: int) -> World:
    w = World(spec, N, cap)
    memo: dict[int, int] = {}
    for n in range(1, N + 1):
        if spec.d is not None and gcd(n, spec.d) != 1:
            continue
        path: list[int] = []
        seen: set[int] = set()
        x = n
        while x not in memo and x not in seen and x <= cap:
            seen.add(x)
            path.append(x)
            x = spec.step(x)
        if x in memo:
            t = memo[x]
        elif x > cap:
            t = -1
        else:
            pts = [x]
            y = spec.step(x)
            while y != x:
                pts.append(y)
                y = spec.step(y)
            i = pts.index(min(pts))
            c = tuple(pts[i:] + pts[:i])
            w.cycles[c[0]] = c
            t = c[0]
        for y in path:
            memo[y] = t
        w.label[n] = t
    w.main = w.label[1]
    return w


def word(c: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(x % 2 for x in c)


def inv(d: int, mod: int) -> int:
    return pow(d % mod, -1, mod)


def tr(w: World, r: int, mod: int) -> int:
    """Residue r of the 3x+1 statement moved to world d: r -> d r (affine 3x+d); literal otherwise."""
    d = w.spec.d
    if w.spec.affine and w.spec.a == 3 and d is not None and gcd(d, mod) == 1:
        return (d * r) % mod
    return r % mod


def valleys(c: tuple[int, ...]) -> int:
    return sum(1 for i, x in enumerate(c) if x % 2 and c[i - 1] % 2 == 0)


def is_circuit(wd: tuple[int, ...]) -> bool:
    s = "".join(map(str, wd))
    return any(
        (s[i:] + s[:i]) == "1" * wd.count(1) + "0" * wd.count(0) for i in range(len(s))
    )


def unaccel(c: tuple[int, ...], w: World) -> list[int]:
    """Points of the unaccelerated map: add a*x + offset after each odd x."""
    out = list(c)
    for x in c:
        if x % 2:
            out.append(2 * w.spec.step(x))
    return out


def class_min(w: World, m: int) -> int:
    return min(n for n, t in w.label.items() if t == m)


def coeff_stop(wd: tuple[int, ...], a: int, depth: int) -> tuple[int, int, int] | None:
    """First h <= depth with a^o_h < 2^h along the periodic word; returns (h, o_h, P_h)."""
    o, P = 0, 0
    for h in range(1, depth + 1):
        b = wd[(h - 1) % len(wd)]
        if b:
            P = a * P + 2 ** (h - 1)
            o += 1
        if a**o < 2**h:
            return h, o, P
    return None


def survivors_3x1(K: int) -> set[int]:
    """Residues r mod 2^K (as 3x+1 parity prefixes) with no coefficient stop at depth <= K."""
    out = set()
    for r in range(2**K):
        x, o, ok = r, 0, True
        for h in range(1, K + 1):  # parity bits of r are its 3x+1 prefix (2-adic)
            if x % 2:
                o += 1
                x = (3 * x + 1) // 2
            else:
                x //= 2
            if 3**o < 2**h:
                ok = False
                break
        if ok:
            out.add(r)
    return out


S10 = survivors_3x1(10)
LIT48 = {7, 15, 27, 31, 39, 43}


def f(ok: bool, wit: object = None) -> dict:
    return {"status": "holds" if ok else "fails", "witness": None if ok else wit}


def tests(w: World) -> dict[str, dict]:
    sp = w.spec
    a, d = sp.a, sp.d
    ad = abs(d) if d else 1
    X = w.extra()
    out: dict[str, dict] = {}
    esc = sum(1 for t in w.label.values() if t == -1)
    out["_world"] = {
        "starts": len(w.label),
        "escaped": esc,
        "cycles": [
            {"min": c[0], "period": len(c), "odd": sum(word(c)), "max": max(c)}
            for c in w.cycles.values()
        ][:12],
        "main": w.main,
    }
    if not X:
        out["_note"] = {"status": "vacuous", "witness": "no extra cycle below N"}
    small = [(c[0], len(c)) for c in X if c[0] <= 2**27]
    out["F1 small cycle (K01,K02,C01,C08 size)"] = f(not small, small[:3])
    # K03 split
    stops = [(c[0], coeff_stop(word(c), a, 10)) for c in X]
    lit = [(m, s[0]) for m, s in stops if s]
    out["K03b literal sieve at cycle minimum (no threshold)"] = f(not lit, lit[:4])
    if sp.affine and d is not None:
        bad = [
            (m, s[0], str(Fraction(ad * s[2], 2 ** s[0] - a ** s[1])))
            for m, s in stops
            if s and (d > 0 and m * (2 ** s[0] - a ** s[1]) > d * s[2])
        ]
        out["K03c repaired: stop at h forces m <= |d| P_h/(2^h - a^o_h)"] = f(
            not bad, bad
        )
        out["K03c witnesses at the cutoff"] = {
            "status": "info",
            "witness": [
                (m, s[0], str(Fraction(ad * s[2], 2 ** s[0] - a ** s[1])))
                for m, s in stops
                if s
            ],
        }
    if not sp.affine or a != 3:
        res = [(c[0], c[0] % 1024) for c in X if (c[0] % 1024) not in S10]
        out["K03 literal mod-1024 survivor list"] = f(not res, res[:4])
    big = [c[0] for c in X if max(c) > 10**6]
    out["K03a a cycle point above 10^6"] = f(
        bool(big) or not X,
        "largest cycle point %d" % max((max(c) for c in X), default=0),
    )
    # K04/K05/K07 proxy: both good and bad starts in every class A mod B, B <= 24
    if X or esc:
        miss = []
        for B in range(2, 25):
            for A in range(B):
                if d is not None and gcd(gcd(A, B), d) != 1:
                    continue
                labs = {
                    w.label[n] == w.main
                    for n in range(A or B, w.N + 1, B)
                    if n in w.label
                }
                if labs != {True, False}:
                    miss.append((A, B))
        out["K04/K05/K07 proxy: both classes in every A mod B, B<=24"] = f(
            not miss, miss[:4]
        )
    # K06 on cycles: every orbit meets 2 mod 9; every nontrivial cycle meets 20 mod 27
    r9, r27 = tr(w, 2, 9), tr(w, 20, 27)
    k6 = [c[0] for c in w.cycles.values() if not any(x % 9 == r9 for x in c)]
    out[f"K06 every cycle meets {r9} mod 9"] = f(not k6, k6[:4])
    k6b = [c[0] for c in X if not any(x % 27 == r27 for x in c)]
    out[f"K06 every extra cycle meets {r27} mod 27"] = f(not k6b, k6b[:4])
    # K08 / K17 / D10-shape boundary pairs (exist?)
    good = {n for n, t in w.label.items() if t == w.main}
    lab = w.label
    if X or esc:
        dd = d if d is not None else 1
        pairs = {
            "u odd good, 3u bad": lambda u: u % 2 == 1 and u in good and 3 * u in lab,
            "y good, 9y+2d bad": lambda y: y in good,
            "b odd good, 2b+d bad": lambda b: b % 2 == 1 and b in good,
            "b = d mod 9, b and 9b-d in different classes": lambda b: b % 9 == dd % 9,
        }
        partner = {
            "u odd good, 3u bad": lambda u: 3 * u,
            "y good, 9y+2d bad": lambda y: 9 * y + 2 * dd,
            "b odd good, 2b+d bad": lambda b: 2 * b + dd,
            "b = d mod 9, b and 9b-d in different classes": lambda b: 9 * b - dd,
        }
        for k, cond in pairs.items():
            found = None
            for u in range(1, w.N // 9):
                if u in lab and cond(u):
                    v = partner[k](u)
                    if v in lab and v > 0 and (lab[v] == w.main) != (lab[u] == w.main):
                        found = (u, v)
                        break
            out[f"K08/K17 pair exists: {k}"] = f(found is not None, "none below N/9")

    # K14: extra cycles have words different from the main cycle's word (as cyclic words)
    def cyc(wd: tuple[int, ...]) -> tuple[int, ...]:
        return min(wd[i:] + wd[:i] for i in range(len(wd)))

    mw = cyc(word(w.cycles[w.main]))
    same = [c[0] for c in X if cyc(word(c)) == mw]
    out["K14 extra classes have parity words other than the main cycle's"] = f(
        not same, same[:4]
    )
    # K15: x > y sharing the first n parity steps differ by >= 2^n (search below 2^12)
    viol = None
    lim = 2**11
    pw: dict[int, int] = {}
    for x in range(1, lim):
        if d is not None and gcd(x, d) != 1:
            continue
        y, bits = x, 0
        for t in range(12):
            bits |= (y % 2) << t
            y = sp.step(y)
        pw[x] = bits
    xs = sorted(pw)
    for i, x in enumerate(xs):
        for y in xs[:i]:
            n = (
                ((pw[x] ^ pw[y]) & -(pw[x] ^ pw[y])).bit_length() - 1
                if pw[x] != pw[y]
                else 12
            )
            if x - y < 2**n:
                viol = (x, y, n)
                break
        if viol:
            break
    out["K15 same n parity steps => differ by >= 2^n"] = f(viol is None, viol)
    # K16 / K19 at least members of extra classes
    if X:
        Ms = [(c[0], class_min(w, c[0])) for c in X]
        k16 = []
        for m, M in Ms:
            Mt = M * inv(d, 48) % 48 if (sp.affine and a == 3 and d) else M % 48
            k16.append(
                {
                    "cycle_min": m,
                    "M": M,
                    "odd": M % 2 == 1,
                    "3 mod 4 (transferred)": Mt % 4 == 3,
                    "not 2 mod 3 (transferred)": Mt % 3 != 2,
                    "not 3 mod 5 (5x+1 analogue)": M % 5 != 3,
                    "mod 48 in {7,15,27,31,39,43}": Mt in LIT48,
                    "M/|d|": round(M / ad, 2),
                }
            )
        out["K16/K19 least members"] = {"status": "info", "witness": k16}
        bad16 = [
            r["M"]
            for r in k16
            if not (
                r["odd"]
                and r["3 mod 4 (transferred)"]
                and r["not 2 mod 3 (transferred)"]
            )
        ]
        out["K16 odd, 3 mod 4, not 2 mod 3 (transferred)"] = f(not bad16, bad16)
        bad19 = [r["M"] for r in k16 if not r["mod 48 in {7,15,27,31,39,43}"]]
        out["K19 residue mod 48"] = f(not bad19, bad19)
        # C13b
        c13 = [(m, M) for m, M in Ms if not M < m]
        out["C13b class minimum below cycle minimum"] = f(
            not c13, [(m, M, "".join(map(str, word(w.cycles[m])))) for m, M in c13]
        )
    # cycle rows
    lam = log(2) / log(a)
    if X:
        c02 = [
            (c[0], sum(word(c)), len(c))
            for c in X
            if not (sum(word(c)) / len(c) < lam) == ((d or 1) > 0)
        ]
        out[f"C02 odd fraction < log2/log{a} (sign by d)"] = f(not c02, c02[:3])
        c03 = [
            c[0]
            for c in X
            if (d or 1) > 0
            and 2 ** len(c) * c[0] ** sum(word(c))
            > (a * c[0] + (d or 5)) ** sum(word(c))
        ]
        out["C03 product bound 2^A m^k <= (a m + d)^k"] = f(not c03, c03[:3])
        c04a = [(c[0], x) for c in X for x in c if x % 3 == 0]
        out["C04 no cycle point divisible by 3 (literal)"] = f(not c04a, c04a[:2])
        c04b = [(c[0], x) for c in X for x in c if x % a == 0]
        out[f"C04 no cycle point divisible by {a} (analogue)"] = f(not c04b, c04b[:2])
        r4 = tr(w, 3, 4)
        c04c = [c[0] for c in X if not any(x % 4 == r4 for x in c)]
        out[f"C04 extra cycle meets {r4} mod 4"] = f(not c04c, c04c)
        circ = [(c[0], "".join(map(str, word(c)))) for c in X if is_circuit(word(c))]
        out["C05 no circuit"] = f(not circ, circ[:3])
        val = [(c[0], valleys(c)) for c in X]
        out["C06 >= 14 valleys"] = f(all(v >= 14 for _, v in val), val[:4])
        rat = [
            (c[0], round(max(c) / c[0], 3), round(max(unaccel(c, w)) / c[0], 3))
            for c in X
        ]
        out["C10 max > 4.15 min (shortcut map)"] = f(
            all(r[1] > 4.15 for r in rat), [r for r in rat if r[1] <= 4.15]
        )
        out[
            "C11 band: no extra cycle with unaccelerated max/min < 6 (unconditional)"
        ] = f(all(r[2] >= 6 for r in rat), [r for r in rat if r[2] < 6])
        out["C11 band: ... < 6.18 (Rhin form)"] = f(
            all(r[2] > 6.18 for r in rat), [r for r in rat if r[2] <= 6.18]
        )
        den = []
        for c in X:
            wd = word(c)
            A, k = len(wd), sum(wd)
            P = 0
            for t, b in enumerate(wd):
                if b:
                    P = a * P + 2**t
            D = 2**A - a**k
            g = gcd(P, abs(D))
            den.append((c[0], D, abs(D) // g))
        out[f"C15 denominator of the cycle word for the map {a}x+1"] = {
            "status": "info",
            "witness": den,
        }
    # divergent rows, heuristically on escaped starts (5x+1)
    if esc:
        L5 = log(2) / log(a)
        ex = [n for n, t in w.label.items() if t == -1][:200]
        fr, ball = [], 0
        for n in ex:
            x, o, h, ok = n, 0, 0, True
            while x <= w.cap:
                if x % 2:
                    o += 1
                h += 1
                x = sp.step(x)
                if a**o < 2**h:
                    ok = False
            fr.append(o / h)
            ball += ok
        out["D01 odd fraction on escaped orbits >= log2/log a"] = {
            "status": "holds" if min(fr) >= L5 else "fails",
            "witness": f"min {min(fr):.4f} vs {L5:.4f} over {len(ex)} escaped starts (heuristic)",
        }
        out["D05 a ballot start (a^o_h >= 2^h for all h up to cap)"] = f(
            ball > 0, "none"
        )
        out["D05 count"] = {"status": "info", "witness": f"{ball} of {len(ex)}"}
        # D10 shape: z = 2 mod 3, 8z reaches main cycle, 8z+1 escapes
        found = next(
            (
                z
                for z in range(2, w.N // 8, 3)
                if lab.get(8 * z) == w.main and lab.get(8 * z + 1) == -1
            ),
            None,
        )
        out["D10 z=2 mod 3, 8z good, 8z+1 escapes"] = f(found is not None, "none")
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, default=18)
    ap.add_argument("--cap", type=int, default=60)
    g = ap.parse_args()
    res = {
        "meta": {
            "N": f"2^{g.N}",
            "cap": f"2^{g.cap}",
            "R": "e(n) = 1 if top bit of (2654435761 n mod 2^32) is 0 else 5",
        }
    }
    for sp in SPECS:
        w = build(sp, 2**g.N, 2**g.cap)
        res[sp.name] = tests(w)
        print(
            sp.name,
            len(w.cycles),
            "cycles",
            res[sp.name]["_world"]["escaped"],
            "escaped",
        )
    Path(__file__).with_name("joint_results.json").write_text(
        json.dumps(res, indent=1, default=str)
    )


if __name__ == "__main__":
    main()
