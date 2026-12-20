"""Pandoro215: exact replay of anton's recurrent tables n-3e275163a7 (rows U, V, W).

Stdlib only, exact Fractions/ints. Chart machinery re-typed from work/p211-anton-table/replay.py
(Pandoro211, our own code), itself the chart update of anton n-e746be90cf.

Conventions: x = 2v - 5; packet b: 8 v' = 9 v + b (b=0: shortcut parities 110, b=1: 101).
Chart y = lam*v + e. Update on bit b: the control e - lam*b takes three shortcut steps with j
odd steps, lam -> lam * 3^(j-2).

Parts
  A  phase certificates: loops, switches (least i, j), every optional loop/switch of the note
  B  entries: U for n >= 8 (symbolic in n), U inverse entries n = 3..7 (10 rows), U n < 3,
     V/W paid openings (7 rows), all prices against the original start m = 2*8^n*w - 5
  C  whole-language closure (unbounded run lengths, finite chart set, all lam > 0)
  D  forward integer check on random streams with late and repeated isolated runs
  E  row 41 (3x-1 by x -> -x) and a mutation control
  F  info: which further short runs each certificate absorbs
"""

from __future__ import annotations

import random
import sys
from fractions import Fraction as Fr

Chart = tuple[Fr, Fr]


def T(z: Fr) -> Fr:
    return (3 * z + 1) / 2 if z.numerator % 2 else z / 2


def upd(c: Chart, b: int) -> Chart:
    lam, e = c
    z = e - lam * b
    assert z.denominator % 2 == 1
    j = 0
    for _ in range(3):
        if z.numerator % 2:
            j += 1
        z = T(z)
    lam2 = lam * Fr(3) ** (j - 2)
    return lam2, z + lam2 * b


def word(c: Chart, u: str) -> Chart:
    for ch in u:
        c = upd(c, int(ch))
    return c


def Pc(S: int, p: int, d: int) -> Chart:
    return Fr(S, 3**p), Fr(-d)


def Qc(S: int, q: int, e: int) -> Chart:
    return Fr(S, 3**q), Fr(S, 3**q) - e


# name: (S, p, d, q, e, i, j)
ROWS = {
    "U": (4666177, 15, 7, 14, 10, 9, 9),
    "V": (362685257, 14, 10, 16, 10, 9, 9),
    "W": (2073544921, 16, 10, 18, 10, 11, 9),
}
PH: dict[str, tuple[Chart, Chart]] = {
    k: (Pc(S, p, d), Qc(S, q, e)) for k, (S, p, d, q, e, i, j) in ROWS.items()
}
NAMED: dict[Chart, str] = {}
for k, (pp, qq) in PH.items():
    NAMED[pp] = "P" + k
    NAMED[qq] = "Q" + k

# optional loops/switches claimed: (row, from, word, to)
EXTRA = [
    ("U", "P", "1" + "0" * 8, "P"),
    ("U", "P", "1" * 8 + "0" * 9, "P"),
    ("U", "Q", "0" * 7 + "1" * 9, "Q"),
    ("U", "Q", "0" * 8 + "1" * 9, "Q"),
    ("V", "P", "1" + "0" * 8, "P"),
    *[("V", "Q", "0" * k + "1" * 9, "Q") for k in (1, 5, 7, 8)],
    ("W", "P", "1" + "0" * 10, "P"),
    *[("W", "P", "1" * k + "0" * 9, "P") for k in (5, 7, 8, 10)],
    ("W", "P", "10" * 4 + "1" + "0" * 10, "P"),
    ("W", "Q", "0" + "1" * 10, "Q"),
    ("W", "P", "10" + "1" * 10, "Q"),
]

fails: list[str] = []


def check(cond: bool, msg: str) -> None:
    print(("  ok   " if cond else "  FAIL ") + msg)
    if not cond:
        fails.append(msg)


def ph(row: str, which: str) -> Chart:
    return PH[row][0 if which == "P" else 1]


def part_A() -> None:
    print("A. phase certificates")
    for k, (S, p, d, q, e, i, j) in ROWS.items():
        pp, qq = PH[k]
        check(upd(pp, 0) == pp, f"P{k} loops on 0")
        check(upd(qq, 1) == qq, f"Q{k} loops on 1")
        check(word(pp, "1" * i) == qq, f"P{k} --1^{i}--> Q{k}")
        check(all(word(pp, "1" * m) != qq for m in range(1, i)), f"P{k}: i={i} least")
        check(word(qq, "0" * j) == pp, f"Q{k} --0^{j}--> P{k}")
        check(all(word(qq, "0" * m) != pp for m in range(1, j)), f"Q{k}: j={j} least")
    for row, f, u, g in EXTRA:
        got = word(ph(row, f), u)
        check(got == ph(row, g), f"{f}{row} --{u}--> {g}{row} (got {NAMED.get(got, '?')})")


# ------------------------------------------------------------------ B: entries
def fwd_affine(cY: Fr, dY: Fr, bits: str) -> tuple[Fr, Fr]:
    for ch in bits:
        if ch == "1":
            cY, dY = 3 * cY / 2, (3 * dY + 1) / 2
        else:
            cY, dY = cY / 2, dY / 2
    return cY, dY


def inv_affine(cZ: Fr, dZ: Fr, bits: str) -> tuple[Fr, Fr]:
    for ch in reversed(bits):
        if ch == "1":
            cZ, dZ = 2 * cZ / 3, (2 * dZ - 1) / 3
        else:
            cZ, dZ = 2 * cZ, 2 * dZ
    return cZ, dZ


def vprime(n: int, u: str) -> tuple[Fr, Fr]:
    """v_{n+L} = al*w + be when v_n = 9^n w and the packets u are read."""
    L = len(u)
    c = sum(8**t * 9 ** (L - 1 - t) * int(u[t]) for t in range(L))
    return Fr(9 ** (L + n), 8**L), Fr(c, 8**L)


def is_dyadic(x: Fr) -> bool:
    d = x.denominator
    while d % 2 == 0:
        d //= 2
    return d == 1


SU = ROWS["U"][0]
# U inverse entries for n = 3..7: input, destination, words by n
INV = {
    ("1" * 9, "Q"): {3: "11", 4: "11011", 5: "111011", 6: "111011", 7: "111011"},
    ("1" + "0" * 8, "P"): {3: "", 4: "", 5: "", 6: "", 7: "1"},
}


def inv_entry(n: int, u: str, dst: str, h: str) -> tuple[Fr, Fr]:
    lam, e = ph("U", dst)
    al, be = vprime(n, u)
    return inv_affine(lam * al, lam * be + e, h)


# V/W paid openings: row, least n, h, input, dst
OPEN = [
    ("V", 14, -14, "11" + "0" * 5 + "1" * 9, "Q"),
    ("V", 14, -14, "1" * 6 + "0" + "1" * 9, "Q"),
    ("V", 18, -10, "1" + "0" * 4 + "1" * 9, "Q"),
    ("W", 14, -16, "1" * 5 + "0" * 9, "P"),
    ("W", 14, -16, "1" * 7 + "0" + "1" * 10, "Q"),
    ("W", 14, -16, "1" * 9 + "0" + "1" * 10, "Q"),
    ("W", 16, -14, "111" + "0" * 10, "P"),
    ("W", 16, -14, "11" + "0" * 4 + "1" * 11, "Q"),
]


def part_B() -> None:
    print("B. entries and prices (m = 2*8^n*w - 5, w >= 1)")
    # U, n >= 8
    okid = okpr = True
    for n in range(8, 41):
        cY, dY = Fr(SU * 2 ** (3 * n - 23)), Fr(-5)
        ce, de = fwd_affine(cY, dY, "110" * (n - 8) + "1")
        lam, e = ph("U", "P")
        okid &= ce == lam * 9**n and de == e
        okpr &= 28 * cY < 54 * 8**n and 0 < 28 * (cY + dY) < 27 * (2 * 8**n - 5)
    check(okid, "U n=8..40: (110)^(n-8)1 takes S*2^(3n-23)w-5 to P_U(9^n w) (affine identity)")
    check(okpr, "U n=8..40: 0 < 28Y < 27m for all w >= 1 (ratio of coefficients is n-free)")
    print(f"  info U n>=8 coefficient ratio 28Y/27m -> {28 * SU / (54 * 2**23):.4f}")
    # U, n < 3: first 1 at packet n forces w = 7 mod 8; descent to (3*9^n w - 7)/2
    for n in range(3):
        ok = all((9 ** (n + 1) * w + 1) % 8 == 0 for w in (7, 15, 23)) and all(
            (9 ** (n + 1) * w + 1) % 8 for w in range(1, 7)
        )
        ok &= 28 * Fr(3 * 9**n, 2) < 54 * 8**n and 28 * Fr(3 * 9**n * 7 - 7, 2) < 27 * (2 * 8**n * 7 - 5)
        check(ok, f"U n={n}: first 1 forces w=7 mod 8; 28*(3*9^n w-7)/2 < 27m for w >= 7")
    n = 3
    print(f"  info n=3 opening descent: 28*3*9^3/2 = {14 * 3 * 729} vs 54*8^3 = {54 * 512} (fails, as it should)")
    # U inverse entries
    for (u, dst), words in INV.items():
        for n, h in words.items():
            cY, dY = inv_entry(n, u, dst, h)
            y1 = cY + dY
            dy = is_dyadic(cY) and is_dyadic(dY)
            okc = 28 * cY < 54 * 8**n and cY > 0
            okv = 0 < 28 * y1 < 27 * (2 * 8**n - 5)
            check(
                dy and okc and okv,
                f"U n={n} input {u} -> {dst}, word '{h}': Y=({cY})w+({dY}) dyadic={dy}, price ok={okc and okv}",
            )
            if n == 6 and dst == "P":
                gap_c, gap_d = 54 * 8**n - 28 * cY, -135 - 28 * dY
                print(f"  info n=6 10^8 comparison 27m-28Y = {gap_c}w+({gap_d})  (note: (66954539818539w-925525565)/134217728)")
            # the word must be the right one: forward from Y with those parities lands on dst at v'
            ce, de = fwd_affine(cY, dY, h)
            lam, e = ph("U", dst)
            al, be = vprime(n, u)
            check(ce == lam * al and de == lam * be + e, f"   forward identity n={n} {u}")
    # V/W openings
    for row, nmin, hh, u, dst in OPEN:
        S = ROWS[row][0]
        src = (Fr(S) * Fr(3) ** hh, Fr(-1))
        got = word(src, u)
        check(got == ph(row, dst), f"{row} n>={nmin} source ({S}*3^{hh}, -1) --{u}--> {NAMED.get(got, '?')} (claimed {dst}{row})")
        for n in range(nmin, nmin + 12):
            D = 2 * n + hh
            ce, de = fwd_affine(Fr(S * 2**D), Fr(-1), "1" * D)
            ok = D >= 3 and ce == S * Fr(3) ** hh * 9**n and de == -1 and S * 2**D + 4 < 2 * 8**n
            if n == nmin:
                check(ok, f"   n={n}: D={D}, (2^D)-odd-step identity, Y<m (S*2^D+4={S * 2**D + 4} < 2*8^n={2 * 8**n})")
                t28 = 28 * S * 2**D < 54 * 8**n
                print(f"  info   n={n}: worst-tag 28Y<27m would {'hold' if t28 else 'FAIL (exact tag needed)'}")
            elif not ok:
                check(False, f"   {row} n={n} fails")
        D = 2 * (nmin - 1) + hh
        print(f"  info   n={nmin - 1}: Y<m {'holds' if S * 2**D + 4 < 2 * 8 ** (nmin - 1) else 'fails'}")


# ------------------------------------------------------------------ C: closure
MAXRUN = 120
Allowed = tuple[frozenset[int], int | None]  # finite lengths, and lo of the unbounded tail (None: none)


def run_set(c: Chart, sym: int, al: Allowed, extra_ok: bool = True) -> set[Chart] | None:
    fin, lo = al
    top = max(fin | ({lo} if lo is not None else set()))
    out: set[Chart] = set()
    L = 0
    while True:
        if L in fin or (lo is not None and L >= lo):
            out.add(c)
        c2 = upd(c, sym)
        if L >= top and (lo is None or c2 == c):
            return out
        c, L = c2, L + 1
        if L > MAXRUN:
            return None


def closure(starts: set[tuple[Chart, int, bool]], allowed: dict[tuple[int, bool], Allowed]) -> tuple[bool, set[Chart]]:
    """States (chart, next symbol, previous run singleton). allowed[(sym, prev_singleton)] gives run lengths."""
    seen: set[Chart] = set()
    todo = set(starts)
    done: set[tuple[Chart, int, bool]] = set()
    while todo:
        st = todo.pop()
        if st in done:
            continue
        done.add(st)
        c, sym, ps = st
        fin, lo = allowed[(sym, ps)]
        for single in (True, False):
            al: Allowed = (frozenset({1}) & fin, None) if single else (fin - {1}, lo)
            if not al[0] and al[1] is None:
                continue
            r = run_set(c, sym, al)
            if r is None:
                return False, seen
            for c2 in r:
                seen.add(c2)
                todo.add((c2, 1 - sym, single))
        if len(done) > 20000:
            return False, seen
    return True, seen


def A(fin: set[int], lo: int | None) -> Allowed:
    return frozenset(fin), lo


def thm1_allowed(one8: bool = True) -> dict[tuple[int, bool], Allowed]:
    ones = A({1, 8} if one8 else {1}, 9)
    zeros = A(set(), 9)
    return {(1, False): ones, (1, True): ones, (0, False): zeros, (0, True): zeros}


def thm2_allowed(row: str, zlo: int) -> dict[tuple[int, bool], Allowed]:
    olo = 9 if row == "V" else 11
    return {
        (1, False): A({1}, olo),
        (1, True): A(set(), olo),
        (0, False): A({1}, zlo),
        (0, True): A(set(), zlo),
    }


def part_C() -> None:
    print("C. whole-language closure (unbounded runs; every run must end on a fixed chart)")
    al1 = thm1_allowed()
    # n >= 8: at P_U(v_n), next run is the first one-run (1 or >= 9; 8 also tested)
    ok, seen = closure({(ph("U", "P"), 1, False)}, thm1_allowed(one8=True))
    check(ok and all(c[0] > 0 for c in seen), f"Thm1 n>=8 from P_U: ((1|1^8|1^>=9)0^>=9)^w closed={ok}, charts {sorted(NAMED.get(c, '?') for c in seen)}")
    # n = 3..7 after 1^9 -> Q: one-run continues (>= 0 more), then zeros, ...
    qU = ph("U", "Q")
    r = run_set(qU, 1, A(set(), 0))
    assert r is not None
    ok, seen = closure({(c, 0, False) for c in r}, al1)
    check(ok and all(c[0] > 0 for c in seen), f"Thm1 n=3..7 after 1^9 at Q_U: rest closed={ok}, charts {sorted(NAMED.get(c, '?') for c in seen)}")
    # after 10^8 -> P: zero run continues (>= 1 more since zero runs >= 9)
    r = run_set(ph("U", "P"), 0, A(set(), 1))
    assert r is not None
    ok, seen = closure({(c, 1, False) for c in r}, al1)
    check(ok and all(c[0] > 0 for c in seen), f"Thm1 n=3..7 after 10^8 at P_U: rest closed={ok}, charts {sorted(NAMED.get(c, '?') for c in seen)}")
    # strengthening (info, then checked): zero runs >= 8 throughout, ones 1, 8 or >= 9
    al8 = {k: (A({1, 8}, 9) if k[0] == 1 else A(set(), 8)) for k in ((1, False), (1, True), (0, False), (0, True))}
    ok1, s1 = closure({(ph("U", "P"), 1, False)}, al8)
    r = run_set(qU, 1, A(set(), 0))
    assert r is not None
    ok2, s2 = closure({(c, 0, False) for c in r}, al8)
    r = run_set(ph("U", "P"), 0, A(set(), 0))
    assert r is not None
    ok3, s3 = closure({(c, 1, False) for c in r}, al8)
    check(ok1 and ok2 and ok3, f"Thm1 strengthened: later zero runs >= 8 (ones 1, 8, >= 9) closes from all three entry states: {ok1, ok2, ok3}")
    al7 = {k: (A({1, 8}, 9) if k[0] == 1 else A({7}, 8)) for k in ((1, False), (1, True), (0, False), (0, True))}
    print(f"  info zero runs of 7 also? {closure({(ph('U', 'P'), 1, False)}, al7)[0]}")
    # W refinement: zeros >= 9 after a long one-run, >= 10 after a singleton 1
    for row, nmin, hh, u, dst in OPEN:
        if row != "W":
            continue
        alw = thm2_allowed("W", 9)
        alw[(0, True)] = A(set(), 10)
        sym_last = int(u[-1])
        r = run_set(ph(row, dst), sym_last, A(set(), 0))
        assert r is not None
        ok, seen = closure({(c, 1 - sym_last, False) for c in r}, alw)
        check(ok, f"W refined after {u}: zeros 1 or >= 9, but >= 10 right after a singleton 1: closed={ok}")
    # Theorem 2
    for row, nmin, hh, u, dst in OPEN:
        sym_last = int(u[-1])
        for zlo in ((9, 11) if row == "V" else (9, 10, 11)):
            alw = thm2_allowed(row, zlo)
            r = run_set(ph(row, dst), sym_last, A(set(), 0))
            assert r is not None
            ok, seen = closure({(c, 1 - sym_last, False) for c in r}, alw)
            names = sorted({NAMED.get(c, "?") for c in seen})
            msg = f"Thm2 {row} after {u}: runs 1 or (ones>={9 if row == 'V' else 11}, zeros>={zlo}), no two adjacent singletons: closed={ok} {names}"
            if (row == "V" and zlo == 9) or (row == "W" and zlo == 11):
                check(ok and all(c[0] > 0 for c in seen), msg)
            else:
                print(("  info " if True else "") + msg)


# ------------------------------------------------------------------ D: forward integer check
def T_int(y: int, steps: int) -> tuple[int, str]:
    s = []
    for _ in range(steps):
        if y & 1:
            s.append("1")
            y = (3 * y + 1) >> 1
        else:
            s.append("0")
            y >>= 1
    return y, "".join(s)


def v0_for(bits: list[int], rng: random.Random) -> int:
    L = len(bits)
    c = sum(8**t * 9 ** (L - 1 - t) * bits[t] for t in range(L))
    M = 8**L
    r = (-c * pow(9**L, -1, M)) % M
    return r + M * rng.randint(1, 1000)


def price(x: int) -> int:
    _, s = T_int(x, 24)
    return 28 * x if s == "110" * 6 + "101" * 2 else 27 * x


def runs_stream(rng: random.Random, first: int, nruns: int, one_len, zero_len) -> list[int]:
    out: list[int] = []
    sym = first
    prev_single = False
    for _ in range(nruns):
        ln = (one_len if sym else zero_len)(rng, prev_single)
        out += [sym] * ln
        prev_single = ln == 1
        sym = 1 - sym
    return out


def follow(Y: int, steps0: int, chart: Chart, vs: list[int], bits: list[int], t0: int) -> tuple[bool, list[str]]:
    """T^steps0(Y) must equal chart(v_t0); then every packet keeps chart value; returns names at run ends."""
    y, _ = T_int(Y, steps0)
    c = chart
    names = []
    for t in range(t0, len(bits)):
        if Fr(y) != c[0] * vs[t] + c[1]:
            return False, names
        if t == t0 or bits[t] != bits[t - 1]:
            names.append(NAMED.get(c, "?"))
        y, _ = T_int(y, 3)
        c = upd(c, bits[t])
    return Fr(y) == c[0] * vs[-1] + c[1], names


def check_x0(bits: list[int], v0: int) -> tuple[bool, list[int]]:
    vs = [v0]
    x = 2 * v0 - 5
    for b in bits:
        x2, s = T_int(x, 3)
        vs.append((9 * vs[-1] + b) // 8)
        if s != ("110" if b == 0 else "101") or x2 != 2 * vs[-1] - 5:
            return False, vs
        x = x2
    return True, vs


def part_D(ns: int) -> None:
    print(f"D. forward integer check ({ns} random streams per case)")
    rng = random.Random(215)

    def one1(r: random.Random, ps: bool) -> int:  # late isolated ones often; 8 allowed after the first
        return r.choice([1, 1, 1, 8, 9, 10, 13])

    def zero1(r: random.Random, ps: bool) -> int:
        return r.choice([8, 9, 9, 10, 12, 17])  # 8: strengthened version

    # Theorem 1
    stats = {"ok": 0, "bad": 0}
    for n in list(range(0, 3)) + list(range(3, 8)) + [8, 9, 10, 13, 20]:
        for _ in range(ns):
            tail = runs_stream(rng, 1, 16, one1, zero1)
            if 3 <= n <= 7 and tail[:9] == [1] * 8 + [0]:
                tail = [1] * 9 + tail[8:]  # first one-run 8 is not claimed for n = 3..7
            bits = [0] * n + tail
            v0 = v0_for(bits, rng)
            w = v0 // 8**n
            okx, vs = check_x0(bits, v0)
            x0 = 2 * v0 - 5
            good = okx
            if n < 3:
                xs, _ = T_int(x0, 3 * n + 2)
                good &= xs == (3 * 9**n * w - 7) // 2 and price(xs) < price(x0)
            else:
                if n >= 8:
                    Y = SU * 2 ** (3 * n - 23) * w - 5
                    good &= follow(Y, 3 * n - 23, ph("U", "P"), vs, bits, n)[0]
                else:
                    first_single = bits[n + 1] == 0
                    u, dst = ("1" + "0" * 8, "P") if first_single else ("1" * 9, "Q")
                    h = INV[(u, dst)][n]
                    cY, dY = inv_entry(n, u, dst, h)
                    Yf = cY * w + dY
                    good &= Yf.denominator == 1 and Yf > 0
                    Y = int(Yf)
                    y, s = T_int(Y, len(h))
                    good &= s == h
                    good &= follow(Y, len(h), ph("U", dst), vs, bits, n + 9)[0]
                good &= Y > 0 and price(Y) < price(x0)
            stats["ok" if good else "bad"] += 1
            if not good:
                print(f"  FAIL Thm1 n={n} stream {''.join(map(str, bits[:60]))}...")
    check(stats["bad"] == 0, f"Thm1 forward: {stats['ok']} streams ok, {stats['bad']} bad (n in 0..10,13,20; ~16 runs, isolated ones late and repeated)")
    # Theorem 2
    for row, nmin, hh, u, dst in OPEN:
        S = ROWS[row][0]
        olo = 9 if row == "V" else 11

        def oneV(r: random.Random, ps: bool, olo: int = olo) -> int:
            return r.choice([olo, olo + 1, olo + 5]) if ps else r.choice([1, 1, olo, olo + 2])

        def zeroV(r: random.Random, ps: bool, olo: int = olo) -> int:
            return r.choice([olo, olo + 1, olo + 4]) if ps else r.choice([1, 1, olo, olo + 3])

        bad = 0
        for n in (nmin, nmin + 1, nmin + 3):
            for _ in range(ns):
                ext = [int(u[-1])] * rng.choice([0, 0, 2, 5])
                tail = runs_stream(rng, 1 - int(u[-1]), 14, oneV, zeroV)
                bits = [0] * n + [int(ch) for ch in u] + ext + tail
                v0 = v0_for(bits, rng)
                w = v0 // 8**n
                okx, vs = check_x0(bits, v0)
                D = 2 * n + hh
                Y = S * 2**D * w - 1
                x0 = 2 * v0 - 5
                ok1, names = follow(Y, D, (Fr(S) * Fr(3) ** hh, Fr(-1)), vs, bits, n)
                good = okx and ok1 and price(Y) == 27 * Y and price(Y) < price(x0)
                if not good:
                    bad += 1
                    print(f"  FAIL Thm2 {row} {u} n={n}: okx={okx} follow={ok1} names={names[:8]}")
        check(bad == 0, f"Thm2 {row} opening {u} forward, n in ({nmin},{nmin + 1},{nmin + 3}): {3 * ns - bad} ok")


# ------------------------------------------------------------------ E: row 41, mutation
def part_E() -> None:
    print("E. row 41 (3x-1 via x -> -x, w < 0) and a mutation control")
    n = 8
    for w in (-1, -7):
        Y = SU * 2 ** (3 * n - 23) * w - 5
        m = 2 * 8**n * w - 5
        print(f"  info U n=8 w={w}: Y={Y}, m={m}; mirror -Y={-Y} < -m={-m}: {-Y < -m}; identity is polynomial so holds")
    # 3x-1 cycles: x=5 (u=0, stream 0^w) and x=7 (u=1, stream 1^w) in the mirrored coordinates
    for x in (5, 7):
        s = ""
        y = x
        for _ in range(3):
            if y % 2:
                s += "1"
                y = (3 * y - 1) // 2
            else:
                s += "0"
                y //= 2
        print(f"  info 3x-1 from {x}: parities {s}, back to {y}")
    # mutation: the four certificate identities must reject each mutant (any one failing suffices)
    S, p, d, q, e, i, j = ROWS["U"]

    def cert(pp: Chart, qq: Chart) -> list[str]:
        bad = []
        if upd(pp, 0) != pp:
            bad.append("P 0-loop")
        if upd(qq, 1) != qq:
            bad.append("Q 1-loop")
        if word(pp, "1" * i) != qq:
            bad.append("P->Q on 1^9")
        if word(qq, "0" * j) != pp:
            bad.append("Q->P on 0^9")
        return bad

    check(cert(*PH["U"]) == [], "true U passes all four identities")
    mutants = {
        "P d=7->6": (Pc(S, p, d - 1), PH["U"][1]),
        "Q e=10->9": (PH["U"][0], Qc(S, q, e - 1)),
        "S->S+2 in P only": (Pc(S + 2, p, d), PH["U"][1]),
        "S->S+2 in both": (Pc(S + 2, p, d), Qc(S + 2, q, e)),
        "p=15->14": (Pc(S, p - 1, d), PH["U"][1]),
    }
    for nm, (pp, qq) in mutants.items():
        bad = cert(pp, qq)
        check(bad != [], f"mutant {nm} rejected by: {bad}")
    print("  info the 0-loop of P = lam*v - 7 holds for every lam (control -7 -> -10 -> -5 -> -7, j=2); S is pinned by the switches")
    # entry mutant: n>=8 entry with S*2^(3n-23)w - 4 must not land on P
    cY, dY = fwd_affine(Fr(S * 2**1), Fr(-4), "1")
    lam, ee = ph("U", "P")
    check(not (cY == lam * 9**8 and dY == ee), f"entry mutant (-5 -> -4) at n=8 rejected: lands at {cY}v+{dY}")
    # the true P_U rejects 1^7 0^9 (one-run 7 is not a claimed loop) -- information on the boundary
    print(f"  info P_U --1^7 0^9--> {NAMED.get(word(PH['U'][0], '1' * 7 + '0' * 9), 'new chart')}")


# ------------------------------------------------------------------ F: info on further short runs
def part_F() -> None:
    print("F. info: which later short runs each phase pair absorbs (closure from P, zeros/ones lengths)")
    for row in ROWS:
        olo = ROWS[row][5]
        zlo = ROWS[row][6]
        res_o = []
        for k in range(2, olo):
            alw = {
                (1, False): A({1, k}, olo),
                (1, True): A({1, k}, olo),
                (0, False): A(set(), zlo),
                (0, True): A(set(), zlo),
            }
            ok, _ = closure({(ph(row, "P"), 1, False)}, alw)
            res_o.append(f"{k}:{'y' if ok else 'n'}")
        res_z = []
        for k in range(1, zlo):
            alw = {
                (1, False): A({1}, olo),
                (1, True): A({1}, olo),
                (0, False): A({k}, zlo),
                (0, True): A({k}, zlo),
            }
            ok, _ = closure({(ph(row, "P"), 1, False)}, alw)
            res_z.append(f"{k}:{'y' if ok else 'n'}")
        print(f"  {row}: extra one-run length k closes (with 1, >= {olo}; zeros >= {zlo}): {' '.join(res_o)}")
        print(f"  {row}: extra zero-run length k closes (with ones 1 or >= {olo}): {' '.join(res_z)}")


if __name__ == "__main__":
    ns = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    part_A()
    part_B()
    part_C()
    part_D(ns)
    part_E()
    part_F()
    print(f"\nFAILS: {len(fails)}")
    for f in fails:
        print("  " + f)
