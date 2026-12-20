"""v2 pair tests (Dingus144). Extends Pandoro183's harness (worlds.py); stdlib, exact integers.

T1  circuits: world denominator d = |D|/gcd(D, 2^(A-k)-1) for the word 1^k 0^(A-k)  (C05 x T1 x K15)
T2  least member M of an extra class: residues and the boundary pairs anchored at M  (K16 x K08 x K17 x S-routes)
T3  band / ratio rows in rational form: normalised minimum m/|d| of band cycles over the word bed  (C11 band, C10)
T4  planted maps O_J (3^j -> 3^(j+1), j >= J): which M-anchored statements survive  (CONTROLS rows 4, 39)
Usage: python3 -I pairs_v2.py [--N 20] [--A 18] [--K 400]
"""

from __future__ import annotations

import argparse
import json
import sys
from math import gcd, log, log2
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))  # python3 -I drops the script directory
from worlds import build_world, cycle_from, step, word_P  # noqa: E402


def t1_circuits(K: int) -> dict:
    """Every circuit word 1^k 0^(A-k), 1 <= k <= K, k < A <= 2k+2, D = 2^A - 3^k != 0."""
    ident_fail = 0
    integral: list[tuple[int, int, int]] = []
    worst: list[tuple[float, int, int]] = []
    n = 0
    by_k: dict[int, float] = {}
    for k in range(1, K + 1):
        for A in range(k + 1, 2 * k + 3):
            D = 2**A - 3**k
            aD = abs(D)
            g = gcd(aD, 3**k - 2**k)  # P(1^k 0^(A-k)) = 3^k - 2^k
            assert word_P((1,) * k + (0,) * (A - k)) == 3**k - 2**k
            if g != gcd(aD, 2 ** (A - k) - 1):
                ident_fail += 1
            n += 1
            if g == aD:
                integral.append((k, A, D))
            if aD > 2**20:
                e = log(g) / log(aD)
                worst.append((round(e, 4), k, A))
                if D > 0:
                    by_k[k] = max(by_k.get(k, 0.0), e)
    worst.sort(reverse=True)
    tail = max(v for kk, v in by_k.items() if kk >= K // 2)
    return {"words": n, "identity_failures": ident_fail, "integral (k, A, D)": integral,
            "largest log g / log|D| (|D| > 2^20)": worst[:6],
            f"max exponent, D > 0, k >= {K // 2}": round(tail, 4)}


SURV48 = {7, 15, 27, 31, 39, 43}  # 3x+1 least-member residues mod 48 (K16 + sieve to depth 4); world d: times d


def t2_least_member(N: int, worlds: list[int]) -> dict:
    out: dict[str, object] = {}
    for d in worlds:
        w = build_world(d, N)
        rows = []
        for c in w.extra():
            members = [n for n, t in w.cls.items() if t == c.m]
            M = min(members)
            K = set(members)
            dinv48 = pow(d % 48, -1, 48)
            r = {"cycle_min": c.m, "M": M, "M/|d|": round(M / abs(d), 2),
                 "M*d^-1 mod 48": (M * dinv48) % 48, "in survivor set": (M * dinv48) % 48 in SURV48}
            # arms pair: M = 4b - d, T^2 M = 9b - d
            if (M + d) % 4 == 0 and (M + d) // 4 > 0:
                b = (M + d) // 4
                r["arms b,9b-d"] = (b not in K) and step(step(M, d), d) == 9 * b - d
            else:
                r["arms b,9b-d"] = None
            if (M - d) % 6 == 0 and (M - d) // 6 > 0:
                y = (M - d) // 6
                r["crest y,9y+2d"] = (y not in K) and step(M, d) == 9 * y + 2 * d
            elif M % 3 == 0:
                r["tower u,3u"] = (M // 3) not in K
            else:
                r["crest/tower"] = None
            rows.append(r)
        out[f"3x{d:+d}"] = rows
    return out


def necklaces(A: int):
    """Lyndon words of length A over {0,1} as tuples (Duval / FKM), primitive only."""
    w = [0] * (A + 1)

    def gen(t: int, p: int):
        if t > A:
            if p == A:
                yield tuple(w[1:])
        else:
            w[t] = w[t - p]
            yield from gen(t + 1, p)
            for j in range(w[t - p] + 1, 2):
                w[t] = j
                yield from gen(t + 1, t)

    yield from gen(1, 1)


def t3_band(Amax: int) -> dict:
    """Over every primitive word of length <= Amax (its own world d_w): cycles with unaccelerated max/min < 6
    (CycleBandSubdyadic's band) and with shortcut max/min <= 4.15 (anton's bound), ranked by m/|d|."""
    band: list[tuple[float, int, int, int, int]] = []
    low: list[tuple[float, int, int, int, int]] = []
    ncyc = 0
    for A in range(2, Amax + 1):
        for wd in necklaces(A):
            k = sum(wd)
            if k == 0:
                continue
            D = 2**A - 3**k
            P = word_P(wd)
            g = gcd(P, abs(D))
            dw = D // g
            if dw % 3 == 0 or dw == 1:
                continue
            c = cycle_from(P // g, dw)
            ncyc += 1
            m = c.m
            if m <= 0:
                continue
            mx_s = max(c.points)
            mx_u = max(max(c.points), max(3 * x + dw for x in c.points if x % 2))
            if mx_u < 6 * m:
                band.append((round(m / abs(dw), 3), dw, m, A, k))
            if 100 * mx_s <= 415 * m:
                low.append((round(m / abs(dw), 3), dw, m, A, k))
    band.sort(reverse=True)
    low.sort(reverse=True)
    def scaled(rows):  # m / (|d| (log2|d| + 2)^2)
        return round(max(m / (abs(dw) * (log2(abs(dw)) + 2) ** 2) for _, dw, m, _, _ in rows), 4) if rows else None
    return {"cycles": ncyc, "band<6 count": len(band), "band<6 top (m/|d|, d, m, A, k)": band[:6],
            "band<6 with m > |d|": sum(1 for r in band if r[2] > abs(r[1])),
            "band<6 max m/(|d|(log2|d|+2)^2)": scaled(band),
            "ratio<=4.15 count": len(low), "ratio<=4.15 top": low[:6],
            "ratio<=4.15 max m/(|d|(log2|d|+2)^2)": scaled(low)}


def t4_planted(Js: list[int]) -> dict:
    """O_J: T except 3^j -> 3^(j+1) for j >= J. Extra class K = {2^k 3^j : j >= J}; least member M = 3^J."""
    out = {}
    for J in Js:
        M = 3**J

        def inK(n: int) -> bool:
            while n % 2 == 0:
                n //= 2
            j = 0
            while n % 3 == 0:
                n //= 3
                j += 1
            return n == 1 and j >= J

        r: dict[str, object] = {"M": M, "K16 M=3 mod 4": M % 4 == 3, "K16 M!=2 mod 3": M % 3 != 2,
                                "tower (M/3 good, M bad)": not inK(M // 3) and inK(M)}
        if M % 4 == 3:
            b = (M + 1) // 4
            r["arms: 9b-1 in K"] = inK(9 * b - 1)
        r["K06 orbit meets 2 mod 9"] = any(3 ** (J + t) % 9 == 2 for t in range(20))
        r["K04/K07 K meets a unit class mod 3"] = False  # every member is divisible by 3
        r["D01 odd fraction >= log2/log3"] = True  # all steps on the planted orbit are odd steps
        r["D05 coefficient never contracts"] = True
        out[f"O_{J}"] = r
    return out


def t5_s46_identities() -> dict:
    ok = True
    for d in (1, 5, -1, 7):
        for p in (1, 2, 3, 5, 12, 1001):
            a, b = 2**40 * p - d, 2**63 * p - 5 * d
            for _ in range(40):
                a = step(a, d)
            for _ in range(63):
                b = step(b, d)
            ok &= a == 3**40 * p - d and b == 3**42 * p - 5 * d
            u = 3**40 * p - d  # (u, 9u+4d) -> one step -> (z, 9z+2d)
            ok &= step(9 * u + 4 * d, d) == 9 * step(u, d) + 2 * d and 9 * u + 4 * d == 3**42 * p - 5 * d
    return {"T^40 A_d(p) = 3^40 p - d, T^63 B_d(p) = 3^42 p - 5d = 9u + 4d, T(9u+4d) = 9 T(u) + 2d": ok}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--N", type=int, default=20)
    ap.add_argument("--A", type=int, default=18)
    ap.add_argument("--K", type=int, default=400)
    a = ap.parse_args()
    res = {"T1 circuits": t1_circuits(a.K),
           "T2 least member": t2_least_member(2**a.N, [5, -1, 7, 11, 13, 17, 23, 29]),
           "T3 band": t3_band(a.A), "T4 planted O_J": t4_planted([2, 3, 4, 5, 9]), "T5 S46 identities": t5_s46_identities()}
    print(json.dumps(res, indent=1, default=str))


if __name__ == "__main__":
    main()
