"""Pandoro215: exact replay of anton n-6472e9b37a (rows A, B; uniform opening). Own stdlib code,
reusing replay.py (this folder); independent of anton's suite (not downloaded, not run)."""

from __future__ import annotations

import random
import sys
from fractions import Fraction as Fr

sys.path.insert(0, __import__("os").path.dirname(__file__))
from replay import NAMED, A, Chart, T, closure, fwd_affine, inv_affine, price, run_set, T_int, upd, v0_for, vprime, word, check_x0, follow, is_dyadic

fails: list[str] = []


def check(c: bool, m: str) -> None:
    print(("  ok   " if c else "  FAIL ") + m)
    if not c:
        fails.append(m)


def emit(c: Chart, u: str) -> str:
    out = ""
    for ch in u:
        z = c[0] * 0 + c[1] - c[0] * int(ch)
        for _ in range(3):
            out += "1" if z.numerator % 2 else "0"
            z = T(z)
        c = upd(c, int(ch))
    return out


SA, SB = 26351893475, 28780489241
ROW = {"A": (SA, 12, 10), "B": (SB, 11, 11)}
PH: dict[str, tuple[Chart, Chart]] = {k: ((Fr(S, 3**18), Fr(-10)), (Fr(S, 3**20), Fr(S, 3**20) - 10)) for k, (S, i, j) in ROW.items()}
for k, (p, q) in PH.items():
    NAMED[p], NAMED[q] = "P" + k, "Q" + k
WORDS = {
    "A": ["110101000111111000100001111111111001", "101111101110111111100110001111", "110001111111001111000000111111111", "101001111011111101100011011011011111001"],
    "B": ["100011110001000111111111001100111", "111111111010010101111011011111001", "100101101011101001111111011100111", "111001011111101110111000000111011111"],
}


def part_A() -> None:
    print("A. phases A, B: loops, four edges, emitted words")
    for k, (S, i, j) in ROW.items():
        p, q = PH[k]
        check(upd(p, 0) == p and upd(q, 1) == q, f"P{k} stays on 0, Q{k} on 1")
        edges = [(p, "1" * i, q), (q, "0" * j, p), (p, "1" + "0" * 10, p), (q, "0" + "1" * i, q)]
        for (c, u, g), wd in zip(edges, WORDS[k]):
            got = word(c, u)
            em = emit(c, u)
            check(got == g and em == wd, f"{NAMED[c]} --{u}--> {NAMED.get(got, '?')} (claimed {NAMED[g]}), output word matches: {em == wd}")
        check(all(word(p, "1" * m) != q for m in range(1, i)) and all(word(q, "0" * m) != p for m in range(1, j)), f"{k}: (i,j)=({i},{j}) least")
        check(emit(p, "0") == "011" and emit(q, "1") == "011", f"{k}: both stay edges emit 011")


ENT1 = {8: (3, 5, 9189605), 9: (6, 8, 8655607), 10: (9, 12, 5681405), 11: (13, 15, 3291903)}


def part_B() -> None:
    print("B. entries and prices")
    # 1: long first one-run, 3 <= n <= 15, A
    for r, (lo, hi, Cr) in ENT1.items():
        for n in range(lo, hi + 1):
            lam, e = PH["A"][1]
            al, be = vprime(n, "1" * 12)
            h = "1" * r + "011"
            cY, dY = inv_affine(lam * al, lam * be + e, h)
            form = cY == Fr(SA * 3 ** (2 * n + 2 - r), 2 ** (33 - r)) and dY == Fr(-Cr, 2 ** (33 - r))
            pr = SA * 3 ** (2 * n + 2 - r) < 2 ** (33 - r) * (2 * 8**n - 5) and SA * 3 ** (2 * n + 2 - r) > Cr
            check(form and pr and is_dyadic(cY) and is_dyadic(dY), f"entry1 n={n} r={r}: formula {form}, 0<Y<m {pr}")
        n = hi + 1
        print(f"  info entry1 r={r} at n={n}: Y<m {SA * 3 ** (2 * n + 2 - r) < 2 ** (33 - r) * (2 * 8**n - 5)}")
    # 2, 3: B with d = 18 (long) or 16 (long or isolated)
    pB, qB = PH["B"]
    for d in (18, 16):
        src = (Fr(SB, 3**d), Fr(-1))
        g1 = word(src, "1" * 11)
        check(g1 == qB, f"B d={d}: source --1^11--> {NAMED.get(g1, '?')}; output {emit(src, '1' * 11)}")
        g2 = word(src, "1" + "0" * 10)
        print(f"  info B d={d}: source --10^10--> {NAMED.get(g2, '?')}; output {emit(src, '1' + '0' * 10)}")
        nmin = 16 if d == 18 else 18
        ok = all(SB * 2 ** (2 * n - d) + 4 < 2 * 8**n for n in range(nmin, nmin + 30)) and not SB * 2 ** (2 * (nmin - 1) - d) + 4 < 2 * 8 ** (nmin - 1)
        idn = all(fwd_affine(Fr(SB * 2 ** (2 * n - d)), Fr(-1), "1" * (2 * n - d)) == (Fr(SB, 3**d) * 9**n, Fr(-1)) for n in range(nmin, nmin + 10))
        check(ok and idn, f"B d={d}: odd-step identity and Y<m exactly from n={nmin}")
    check(word((Fr(SB, 3**16), Fr(-1)), "1" + "0" * 10) == pB, "entry3: d=16 source --10^10--> PB")
    # 4: fresh comparison
    lhs = Fr(SB, 2**37) * Fr(9, 8) ** 18
    check(lhs < Fr(7, 4) and lhs * (512 + 1) < 2 * 512 - 4, f"entry4: B 2^-37 (9/8)^18 = {float(lhs):.5f} < 7/4, and (v0+1)*that < m+1 at v0=512")


def lang(sym_last: int, c: Chart, zl: int = 11, ol: int = 12) -> tuple[bool, set[Chart]]:
    alw = {(1, False): A({1}, ol), (1, True): A(set(), ol), (0, False): A({1}, zl), (0, True): A(set(), zl)}
    r = run_set(c, sym_last, A(set(), 0))
    assert r is not None
    return closure({(x, 1 - sym_last, False) for x in r}, alw)


def part_C() -> None:
    print("C. closure: zeros 1|>=11, ones 1|>=12, no adjacent singletons")
    for k in "AB":
        p, q = PH[k]
        for c, s in ((p, 0), (q, 1)):
            ok, seen = lang(s, c)
            check(ok and all(x[0] > 0 for x in seen), f"from {NAMED[c]} (run continues): closed={ok}, {sorted({NAMED.get(x, '?') for x in seen})}")
    for k in "AB":
        for zl, ol in ((10, 12), (11, 11), (10, 11), (9, 12)):
            r = [lang(s, c, zl, ol)[0] for c, s in ((PH[k][0], 0), (PH[k][1], 1))]
            print(f"  info {k}: zeros 1|>={zl}, ones 1|>={ol}: closes {r}")


def part_D(ns: int) -> None:
    print("D. forward integers")
    rng = random.Random(6472)

    def runs(first: int, nr: int) -> list[int]:
        out, sym, ps = [], first, False
        for _ in range(nr):
            lo = 12 if sym else 11
            ln = rng.choice([lo, lo + 1, lo + 6]) if ps else rng.choice([1, 1, lo, lo + 3])
            out += [sym] * ln
            ps, sym = ln == 1, 1 - sym
        return out

    bad = tot = 0
    for n in list(range(3, 26)):
        for _ in range(ns):
            iso = rng.random() < 0.5
            if iso:
                k = rng.choice([21, 22, 30]) if n <= 17 else rng.choice([11, 12, 21])
                bits = [0] * n + [1] + [0] * k + runs(1, 12)
            else:
                bits = [0] * n + [1] * rng.choice([12, 13, 20]) + runs(0, 12)
            v0 = v0_for(bits, rng)
            okx, vs = check_x0(bits, v0)
            w = v0 // 8**n
            x0 = 2 * v0 - 5
            if not iso and n <= 15:
                r = next(r for r, (lo, hi, C) in ENT1.items() if lo <= n <= hi)
                lo, hi, Cr = ENT1[r]
                Yf = Fr(SA * 3 ** (2 * n + 2 - r) * w - Cr, 2 ** (33 - r))
                good = Yf.denominator == 1 and Yf > 0
                Y = int(Yf)
                _, s = T_int(Y, r + 3)
                good = good and s == "1" * r + "011" and follow(Y, r + 3, PH["A"][1], vs, bits, n + 12)[0]
            elif not iso or n >= 18:
                d = 18 if (not iso and n < 18) else 16
                d = 18 if not iso else 16
                Y = SB * 2 ** (2 * n - d) * w - 1
                good = follow(Y, 2 * n - d, (Fr(SB, 3**d), Fr(-1)), vs, bits, n)[0]
            else:
                k = next(i for i in range(n + 1, len(bits)) if bits[i] == 1) - (n + 1)
                L = vs[n + 1] // 8**k
                good = vs[n + 1] % 8**k == 0
                Y = SB * 2 ** (2 * k - 16) * L - 1
                good = good and follow(Y, 2 * k - 16, (Fr(SB, 3**16), Fr(-1)), vs, bits, n + 1 + k)[0]
            good = good and okx and Y > 0 and price(Y) == 27 * Y and price(Y) < price(x0)
            tot += 1
            if not good:
                bad += 1
                print(f"  FAIL n={n} iso={iso}")
    check(bad == 0, f"forward: {tot - bad}/{tot} streams (n=3..25, both singletons repeated, ~12 runs)")


def part_E() -> None:
    print("E. mutation")
    p, q = PH["B"]
    pm = (p[0], p[1] + 1)
    check(not (upd(pm, 0) == pm and word(pm, "1" * 11) == q), "mutant P_B (d=10->9) rejected")
    qm = (Fr(SB + 2, 3**20), Fr(SB + 2, 3**20) - 10)
    check(not (upd(qm, 1) == qm and word(qm, "0" * 11) == p), "mutant Q_B (S+2) rejected")
    c20 = Fr(SB, 2**36) * Fr(9, 8) ** 18
    check(c20 >= 2, f"control: with k=20 the entry4 coefficient is {float(c20):.3f} >= 2, so the bound needs k>=21")


if __name__ == "__main__":
    part_A()
    part_B()
    part_C()
    part_D(int(sys.argv[1]) if len(sys.argv) > 1 else 3)
    part_E()
    print(f"\nFAILS: {len(fails)}")
