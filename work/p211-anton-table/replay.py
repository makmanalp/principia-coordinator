"""Pandoro211: exact replay of anton's table n-fd33569b19 (110/101 packets, both first runs free).

Stdlib only, exact Fractions/ints. Own code; the chart update is the same as Dingus156's
work/d156-packets/engine.py (anton n-e746be90cf eq. (2)), re-typed here.

Conventions: x = 2v - 5; packet b: 8 v' = 9 v + b (b=0: shortcut bits 110, b=1: 101).
Chart y = lam*v + e (lam, e Fractions with odd denominators). Update on bit b: the control
p_b = e - lam*b (value at v=-b, a fixed point of v -> (9v+b)/8) moves by three shortcut steps
with j odd steps; lam -> lam*3^(j-2).

Parts:
  A  phase certificates (P/Q loops, i, j, extra returns, 437 P-loop on 100, B, R)
  B  closure BFS: from every entry chart, the whole language (runs of unbounded length) reaches
     a finite set of charts, all of positive slope (a complete finite certificate, not samples)
  C  entry rows: input word -> dst chart, short-table output words, price inequalities (symbolic)
  D  forward integer check: actual x0 and Y on sample streams, chart value at every packet
  E  row 41 mirror (w < 0, i.e. 3x-1 via x -> -x)
"""
from __future__ import annotations

import random
import sys
from fractions import Fraction as Fr

Chart = tuple[Fr, Fr]


def T(z: Fr) -> Fr:
    return (3 * z + 1) / 2 if z.numerator % 2 else z / 2


def T3(z: Fr) -> tuple[Fr, int]:
    assert z.denominator % 2 == 1
    j = 0
    for _ in range(3):
        if z.numerator % 2:
            j += 1
        z = T(z)
    return z, j


def upd(c: Chart, b: int) -> Chart:
    lam, e = c
    zp, j = T3(e - lam * b)
    lam2 = lam * Fr(3) ** (j - 2)
    return lam2, zp + lam2 * b


def word(c: Chart, u: str) -> Chart:
    for ch in u:
        c = upd(c, int(ch))
    return c


def P(S: int, p: int, d: int) -> Chart:
    return Fr(S, 3**p), Fr(-d)


def Q(S: int, q: int, e: int) -> Chart:
    return Fr(S, 3**q), Fr(S, 3**q) - e


# (S, p, d, q, e, i, j, extra Q returns)
ROWS = [
    (49, 2, 5, 2, 10, 2, 3, ["0111"]),
    (161, 4, 10, 4, 10, 3, 4, ["00111"]),
    (365, 4, 5, 4, 10, 2, 2, ["0111"]),
    (437, 4, 5, 4, 10, 3, 4, ["00111"]),
    (1693, 6, 10, 6, 10, 4, 5, ["001111", "0001111", "00001111"]),
    (3325, 6, 5, 6, 10, 3, 3, ["01111", "001111"]),
    (4681, 5, 10, 6, 10, 4, 3, []),
    (4823, 6, 10, 7, 7, 4, 4, []),
    (33161, 8, 5, 8, 10, 4, 4, ["011111"]),
    (4033, 6, 5, 6, 10, 4, 3, []),  # the "any history" row
]
PH = {r[0]: (P(*r[0:3]), Q(r[0], r[3], r[4])) for r in ROWS}
B: Chart = (Fr(5), Fr(-5))
R: Chart = (Fr(3325, 81), Fr(-10))
NAMED: dict[Chart, str] = {B: "B", R: "R"}
for s, (pp, qq) in PH.items():
    NAMED[pp] = f"P{s}"
    NAMED[qq] = f"Q{s}"

fails: list[str] = []


def check(cond: bool, msg: str) -> None:
    print(("  ok   " if cond else "  FAIL ") + msg)
    if not cond:
        fails.append(msg)


def part_A() -> None:
    print("A. phase certificates")
    for S, p, d, q, e, i, j, extra in ROWS:
        pp, qq = PH[S]
        check(upd(pp, 0) == pp, f"P{S} loops on 0")
        check(word(pp, "1" * i) == qq, f"P{S} --1^{i}--> Q{S}")
        check(all(word(pp, "1" * m) != qq for m in range(1, i)), f"P{S}: i={i} is the least")
        check(upd(qq, 1) == qq, f"Q{S} loops on 1")
        check(word(qq, "0" * j) == pp, f"Q{S} --0^{j}--> P{S}")
        check(all(word(qq, "0" * m) != pp for m in range(1, j)), f"Q{S}: j={j} is the least")
        for x in extra:
            check(word(qq, x) == qq, f"Q{S} --{x}--> Q{S}")
    pp = PH[437][0]
    check(word(pp, "100") == pp, "P437 loops on 100")
    check(upd(B, 0) == B and upd(B, 1) == B, "B=5v-5 loops on 0 and 1")
    check(upd(R, 0) == R, "R loops on 0")
    check(word(R, "111111") == PH[3325][1], "R --1^6--> Q3325")


# ---------------------------------------------------------------- B: closure BFS
MAXRUN = 80


def run_set(c: Chart, sym: int, lo: int, hi: int | None) -> set[Chart] | None:
    """Charts after a run of `sym` of length L, lo <= L <= hi (hi None: unbounded; needs a fixed point)."""
    out = set()
    for _ in range(lo):
        c = upd(c, sym)
    L = lo
    while True:
        out.add(c)
        if hi is not None and L >= hi:
            return out
        c2 = upd(c, sym)
        if hi is None and c2 == c:
            return out
        c, L = c2, L + 1
        if L > MAXRUN:
            return None


def closure(c0: Chart, segs: list[tuple[int, int, int | None]], tail: list[tuple[int, int]]) -> tuple[bool, set[Chart]]:
    """Language segs (exact/ranged runs, alternating) then (tail)^omega; returns (closed, all charts at run ends)."""
    cur = {c0}
    seen: set[Chart] = set()
    for sym, lo, hi in segs:
        nxt: set[Chart] = set()
        for c in cur:
            r = run_set(c, sym, lo, hi)
            if r is None:
                return False, seen
            nxt |= r
        cur = nxt
        seen |= cur
    # tail: alternating runs, closure over (chart, phase)
    frontier = {(c, 0) for c in cur}
    done: set[tuple[Chart, int]] = set()
    while frontier:
        c, ph = frontier.pop()
        if (c, ph) in done:
            continue
        done.add((c, ph))
        sym, lo = tail[ph]
        r = run_set(c, sym, lo, None)
        if r is None:
            return False, seen
        for c2 in r:
            seen.add(c2)
            frontier.add((c2, (ph + 1) % len(tail)))
        if len(done) > 5000:
            return False, seen
    return True, seen


def intermediates_positive(c0: Chart, segs, tail) -> bool:
    return True  # slopes only multiply by powers of 3; positivity of lam is preserved by every update


TAIL = [(0, 4), (1, 4)]


def lang(a, k, r=6):
    """segments for 1^a 0^k 1^r with a,k either int or ('ge', m); r is a lower bound."""
    def seg(sym, x):
        return (sym, x[1], None) if isinstance(x, tuple) else (sym, x, x)
    return [seg(1, a), seg(0, k), (1, r, None)]


GE = lambda m: ("ge", m)  # noqa: E731

# entry rows: (label, n range, a, k, source chart or None for short-table, extra)
CHART_ROWS = [
    # n_min, a, k, S, h, D, input, dst
    (7, 1, 1, 49, 2, 1, "1011111", "Q49"),
    (7, 1, 2, 49, 2, 1, "1001111", "Q49"),
    (7, 1, 3, 5, 4, 1, "100011111", "B"),
    (7, 1, GE(4), 4823, -8, 5, "10000", "P4823"),
    (7, 2, 1, 49, 2, 1, "1101111", "Q49"),
    (7, 2, GE(2), 3325, -4, 1, "1100", "R"),
    (9, 3, 1, 5, 6, 1, "1110111", "B"),
    (9, 3, 2, 161, -4, 10, "", "P161"),
    (9, 3, GE(4), 161, -4, 10, "", "P161"),
    (9, 3, 3, 437, 0, 1, "11100011", "Q437"),
    (9, GE(4), GE(2), 1693, -6, 10, "", "P1693"),
    (9, 4, 1, 5, 2, 1, "11110111", "B"),
    (9, 5, 1, 4681, -4, 1, "11111" + "01111", "Q4681"),
    (9, 6, 1, 4681, -4, 1, "111111" + "01111", "Q4681"),
    (9, GE(7), 1, 33161, -6, 1, "1111111", "Q33161"),
]


def src_chart(S, h, D) -> Chart:
    return Fr(S) * Fr(3) ** h, Fr(-D)


# short table: Y(n, w) = (A * 3^(2n+s) * w - c) / den ; input word, output bits, dst
SHORT_ROWS = [
    # nlo, nhi, a, k, A, s, c, den, input, output, dst
    (3, 6, 1, 1, 5, -1, 3, 2, "101", "11110111", "B"),
    (3, 6, 1, GE(2), 437, -5, 3, 2, "100", "11111011", "P437"),
    (3, 6, 2, GE(1), 49, -1, 21, 16, "110", "11111", "P49"),
    (3, 8, GE(3), GE(1), 365, -5, 3, 2, "111", "11110111", "Q365"),
]


def part_B() -> None:
    print("B. closure: every entry chart, whole language 1^a 0^k 1^(>=6) (0^(>=4) 1^(>=4))^omega")
    for (nmin, a, k, S, h, D, u, dst) in CHART_ROWS:
        c0 = src_chart(S, h, D)
        ok, seen = closure(c0, lang(a, k), TAIL)
        pos = all(c[0] > 0 for c in seen)
        names = sorted({NAMED.get(c, "?") for c in seen})
        check(ok and pos, f"chart ({S},{h},{D}) a={a} k={k}: closed={ok}, {len(seen)} run-end charts, lam>0={pos}; named {names}")
    for (nlo, nhi, a, k, A, s, c, den, u, out, dst) in SHORT_ROWS:
        c0 = [x for x, nm in NAMED.items() if nm == dst][0]
        # remaining language after the input word u (u covers the first len(u) bits of 1^a 0^k 1^r)
        segs = rem_segments(a, k, u)
        for sg in segs:
            ok, seen = closure(c0, sg, TAIL)
            pos = all(cc[0] > 0 for cc in seen)
            check(ok and pos, f"short a={a} k={k} from {dst} after {u}, rest {sg}: closed={ok}, {len(seen)} charts, lam>0={pos}")
    # 4033: any history, then 0^k (k>=1) ending at chart (4033,-2,1), then 1^(>=6) then runs >= 4
    ok, seen = closure(src_chart(4033, -2, 1), [(1, 6, None)], TAIL)
    check(ok and all(c[0] > 0 for c in seen), f"any-history chart (4033,-2,1): 1^(>=6) then tail closed={ok}, {len(seen)} charts")
    # 437 note: P loops on 100 -> may insert; 3325: all later zero lengths with one-runs >= 4
    ok, seen = closure(PH[3325][1], [], [(0, 1), (1, 4)])
    check(ok, f"Q3325 with tail (0^(>=1) 1^(>=4))^omega closed={ok}")
    # Q which also cover shorter later runs (information, not claimed except 3325)
    for S in PH:
        for z in (1, 2, 3):
            for o in (2, 3, 4):
                ok, _ = closure(PH[S][1], [], [(0, z), (1, o)])
                if ok:
                    print(f"  info Q{S} also closes on (0^(>={z}) 1^(>={o}))^omega")
                    break
            else:
                continue
            break


def rem_segments(a, k, u: str):
    """Segments of 1^a 0^k 1^(>=6) remaining after the prefix u; enumerates the cases u splits."""
    # u is one of 101, 100, 110, 111 (length 3): case by case
    if u == "101":   # a=1,k=1 consumed, one 1 of r consumed
        return [[(1, 5, None)]]
    if u == "100":   # a=1, k>=2: two zeros consumed; zero run continues >=0 more
        return [[(0, 0, None), (1, 6, None)]]
    if u == "110":   # a=2, k>=1: one zero consumed
        return [[(0, 0, None), (1, 6, None)]]
    if u == "111":   # a>=3: three ones consumed; ones continue >=0, then zeros >=1, then ones >=6
        return [[(1, 0, None), (0, 1, None), (1, 6, None)]]
    raise ValueError(u)


# ---------------------------------------------------------------- C: entry rows symbolic
def apply_bits_affine(cY: Fr, dY: Fr, bits: str) -> tuple[Fr, Fr]:
    """Apply shortcut steps with forced parities (1 odd, 0 even) to Y = cY*w + dY (formally)."""
    for ch in bits:
        if ch == "1":
            cY, dY = 3 * cY / 2, (3 * dY + 1) / 2
        else:
            cY, dY = cY / 2, dY / 2
    return cY, dY


def v_after(n: int, u: str) -> tuple[Fr, Fr]:
    """v_{n+L} = alpha*w + beta, where v_n = 9^n w and the input u is read."""
    L = len(u)
    C = sum(8**i * 9 ** (L - 1 - i) * int(u[i]) for i in range(L))
    return Fr(9**L * 9**n, 8**L), Fr(C, 8**L)


def part_C() -> None:
    print("C. entry rows: input -> dst (affine identity) and prices")
    for (nmin, a, k, S, h, D, u, dst) in CHART_ROWS:
        c = word(src_chart(S, h, D), u)
        check(NAMED.get(c) == dst, f"chart ({S},{h},{D}) --{u or 'empty'}--> {NAMED.get(c, c)} (claimed {dst})")
        # price: cost coefficient of w in 28Y, budget 27m, m = 2*8^n w - 5; check least n and monotone
        for n in (nmin, nmin + 1, nmin + 5):
            if D == 1:
                K = 2 * n + h
                cY, dY = S * 2**K, -1
            else:
                t = n + h // 2
                assert h % 2 == 0
                K = 3 * t - (1 if D == 10 else 0)
                cY, dY = S * 2**K, -5
            assert K >= 0
            # 28Y < 27m for all w>=1  <=>  coeff diff >0 and value at w=1 ok
            okc = 28 * cY < 27 * 2 * 8**n and 28 * (cY + dY) < 27 * (2 * 8**n - 5)
            if n == nmin:
                check(okc, f"   price 28Y<27m at least n={n}: cost {28*cY}w{28*dY:+d} vs budget {54*8**n}w-135")
            elif not okc:
                check(False, f"   price fails at n={n}")
        # one below the least n must fail or be covered elsewhere: report
        n = nmin - 1
        if D == 1:
            cY, dY = S * 2 ** (2 * n + h), -1
        else:
            cY, dY = S * 2 ** (3 * (n + h // 2) - (1 if D == 10 else 0)), -5
        print(f"  info n={n}: 28Y<27m {'holds' if 28*cY < 54*8**n and 28*(cY+dY) < 54*8**n-135 else 'fails'}")
    for (nlo, nhi, a, k, A, s, c, den, u, out, dst) in SHORT_ROWS:
        dch = [x for x, nm in NAMED.items() if nm == dst][0]
        for n in range(nlo, nhi + 3):
            cY, dY = Fr(A * 3 ** (2 * n + s), den), Fr(-c, den)
            ce, de = apply_bits_affine(cY, dY, out)
            al, be = v_after(n, u)
            lam, e = dch
            ident = ce == lam * al and de == lam * be + e
            p28 = 28 * cY < 27 * 2 * 8**n and 28 * (cY + dY) < 27 * (2 * 8**n - 5)
            p27 = 27 * cY < 28 * 2 * 8**n and 27 * (cY + dY) < 28 * (2 * 8**n - 5)
            ordi = cY < 2 * 8**n and cY + dY < 2 * 8**n - 5
            tag = "in table" if n <= nhi else "beyond"
            if n <= nhi:
                check(ident, f"short n={n} a={a} k={k}: T^{len(out)} with bits {out} of Y lands on {dst} at v_(n+{len(u)})")
                if not (n == 6 and a == 2):
                    check(p28, f"   n={n}: 28Y<27m")
                else:
                    check(p27 and not p28, f"   n=6,a=2: 27Y<28m holds ({p27}), 28Y<27m fails ({not p28}); Y<m ordinary: {ordi}")
            else:
                print(f"  info {tag} n={n} a={a}: identity {ident}, 28Y<27m {p28}, 27Y<28m {p27}, Y<m {ordi}")
    # opening: first 1 after i = 0,1,2 zeros
    for i in range(4):
        okp = 54 * 8**i - 42 * 9**i > 0 and (54 * 8**i - 42 * 9**i) * 7 > 37
        print(f"  {'ok  ' if i<3 else 'info'} opening i={i}: 28*(3*9^i w-7)/2 < 27(2*8^i w-5) at w>=7: {okp}")
        if i < 3:
            check(okp, f"opening i={i}")


# ---------------------------------------------------------------- D: forward integer check
def collatz_bits(y: int, steps: int) -> tuple[int, str]:
    s = []
    for _ in range(steps):
        if y % 2:
            s.append("1")
            y = (3 * y + 1) // 2
        else:
            s.append("0")
            y //= 2
    return y, "".join(s)


def v0_for(bits: list[int]) -> int:
    """least v0 >= 0 mod 8^L realising the packet bits."""
    v0 = 0
    for i in range(len(bits)):
        m = 8 ** (i + 1)
        for dgt in range(8):
            cand = v0 + dgt * 8**i
            # simulate
            v, ok = cand, True
            for t in range(i + 1):
                if (9 * v + bits[t]) % 8:
                    ok = False
                    break
                v = (9 * v + bits[t]) // 8
            if ok:
                v0 = cand
                break
        else:
            raise ValueError
        del m
    return v0


def price(x: int) -> int:
    _, s = collatz_bits(x, 24)
    return 28 * x if s == "110" * 6 + "101" * 2 else 27 * x


def mk_stream(n, a, k, r, rng, blocks=5):
    bits = [0] * n + [1] * a + [0] * k + [1] * r
    for _ in range(blocks):
        bits += [0] * rng.randint(4, 7) + [1] * rng.randint(4, 7)
    return bits


def pick(x, rng):
    return x if isinstance(x, int) else x[1] + rng.randint(0, 3)


def forward_one(bits, n, Y, s0, c0, label) -> bool:
    L = len(bits)
    v0 = v0_for(bits) + 8**L * random.randint(1, 50)
    w = v0 // 8**n
    assert v0 % 8**n == 0
    x0 = 2 * v0 - 5
    Yv = Y(w)
    if Yv.denominator != 1 or Yv <= 0:
        print(f"  FAIL {label}: Y not a positive integer ({Yv})")
        return False
    Yv = int(Yv)
    # x0 trajectory follows packets
    vs = [v0]
    for b in bits:
        vs.append((9 * vs[-1] + b) // 8)
    x = x0
    for i, b in enumerate(bits):
        x2, sb = collatz_bits(x, 3)
        if sb != ("110" if b == 0 else "101") or x2 != 2 * vs[i + 1] - 5:
            print(f"  FAIL {label}: x0 not in packet {i}")
            return False
        x = x2
    y, _ = collatz_bits(Yv, s0)
    c = c0
    for i in range(n, L):
        if Fr(y) != c[0] * vs[i] + c[1]:
            print(f"  FAIL {label}: chart mismatch at packet {i}")
            return False
        y, _ = collatz_bits(y, 3)
        c = upd(c, bits[i])
    if not price(Yv) < price(x0):
        print(f"  FAIL {label}: price(Y) >= price(x0)  Y={Yv} x0={x0}")
        return False
    return True


def part_D(nsamp: int) -> None:
    print(f"D. forward integer check ({nsamp} streams per row and n)")
    rng = random.Random(211)
    random.seed(211)
    for (nmin, a, k, S, h, D, u, dst) in CHART_ROWS:
        for n in (nmin, nmin + 1, nmin + 4):
            ok = True
            for _ in range(nsamp):
                aa, kk = pick(a, rng), pick(k, rng)
                bits = mk_stream(n, aa, kk, rng.randint(6, 9), rng)
                if D == 1:
                    K = 2 * n + h
                    Yf = lambda w, S=S, K=K: Fr(S * 2**K * w - 1)  # noqa: E731
                    s0 = K
                else:
                    t = n + h // 2
                    K = 3 * t - (1 if D == 10 else 0)
                    Yf = lambda w, S=S, K=K: Fr(S * 2**K * w - 5)  # noqa: E731
                    s0 = K
                ok &= forward_one(bits, n, Yf, s0, src_chart(S, h, D), f"chart ({S},{h},{D}) n={n} a={aa} k={kk}")
            check(ok, f"forward chart ({S},{h},{D}) a={a} k={k} n={n}")
    for (nlo, nhi, a, k, A, s, c, den, u, out, dst) in SHORT_ROWS:
        dch = [x for x, nm in NAMED.items() if nm == dst][0]
        for n in range(nlo, nhi + 1):
            ok = True
            for _ in range(nsamp):
                aa, kk = pick(a, rng), pick(k, rng)
                bits = mk_stream(n, aa, kk, rng.randint(6, 9), rng)
                L = len(bits)
                v0 = v0_for(bits) + 8**L * rng.randint(1, 50)
                w = v0 // 8**n
                Yv = Fr(A * 3 ** (2 * n + s) * w - c, den)
                if Yv.denominator != 1 or Yv <= 0:
                    ok = False
                    print(f"  FAIL short n={n} a={aa} k={kk}: Y={Yv}")
                    continue
                Yv = int(Yv)
                y, sb = collatz_bits(Yv, len(out))
                vs = [v0]
                for b in bits:
                    vs.append((9 * vs[-1] + b) // 8)
                if sb != out:
                    ok = False
                    print(f"  FAIL short n={n} a={aa} k={kk}: bits {sb} != {out}")
                    continue
                cc = dch
                for i in range(n + len(u), L):
                    if Fr(y) != cc[0] * vs[i] + cc[1]:
                        ok = False
                        print(f"  FAIL short n={n} a={aa} k={kk}: chart mismatch at {i}")
                        break
                    y, _ = collatz_bits(y, 3)
                    cc = upd(cc, bits[i])
                x0 = 2 * v0 - 5
                if not price(Yv) < price(x0):
                    ok = False
                    print(f"  FAIL short n={n} a={aa}: price")
                if n == 6 and aa == 2 and not Yv > x0:
                    print("  note n=6 a=2: Y < x0 unexpectedly")
            check(ok, f"forward short a={a} k={k} n={n}")


# ---------------------------------------------------------------- E: row 41 mirror
def part_E() -> None:
    print("E. row 41: 3x-1 via x -> -x (w < 0). Same charts, same identities; where does w>0 enter?")
    # identities are polynomial in w, so they hold at w<0 too (2-adically). Price at w<0:
    for (nmin, a, k, S, h, D, u, dst) in CHART_ROWS[:3]:
        n = nmin
        K = 2 * n + h
        for w in (-1, -7, -15):
            Y = S * 2**K * w - 1
            m = 2 * 8**n * w - 5
            print(f"  chart ({S},{h},{D}) n={n} w={w}: Y={Y}, m={m}; mirror Y'=-Y={-Y}, m'=-m={-m}; "
                  f"Y'<m' {(-Y) < (-m)}; 28Y<27m {28*Y < 27*m}")
    # 3x-1 positive orbit u-stream: x = 2u+5, 8u' = 9u - b. Cycle 5 -> 7 -> 10 -> 5 is u=0 stream 0^omega
    x, s = 5, ""
    for _ in range(3):
        if x % 2:
            s += "1"
            x = (3 * x - 1) // 2
        else:
            s += "0"
            x //= 2
    print(f"  3x-1 from 5: bits {s}, back to {x} (u=0, stream 0^omega: excluded by the language, ones required)")


if __name__ == "__main__":
    ns = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    part_A()
    part_B()
    part_C()
    part_D(ns)
    part_E()
    print(f"\nFAILS: {len(fails)}")
    for f in fails:
        print("  " + f)
