"""Independent replay of the signed rotation estimate in n-e0e9b64a07 (alfredrossi).

Written from the note's statements (sections 1, 3, 4, 6), not from any author code.
Exact integer / Fraction arithmetic for every identity; floats only for log2 summaries.

For a cycle of T(y) = y/2 (y even), (a*y + c)/2 (y odd) we pass to the rational
ax+1 lap x_i = y_i / c, and for every shift d, every arc count w and several
selections of matching runs we:
  * check that the reduced denominator q of x_{i+d} - x_i is the same at every cut
    and equals Q / gcd(Q, 2^d - a^w)                                   (section 3)
  * check that both words on each gap have equal odd count               (section 3)
  * check the signed recurrence 2^l D_next = a^k D + q (C(V) - C(U))      (section 3)
    with D integral and nonzero, and A = 0 on matches
  * check the translation cap |C(V) - C(U)| <= 2^(l-k) (a^k - 2^k)/(a-2)   (section 3)
  * record E = N - sum log2|A| (the quantity (2) says is <= o(N))
    and Delta = L + lam*J - lam*K - s*log2(q) (the quantity (3) says is <= o(N)).
"""

from __future__ import annotations

import math
import random
import sys
from fractions import Fraction
from math import gcd, log2


def find_cycles(a: int, c: int, start_max: int, cap: int) -> list[list[int]]:
    """All cycles of T reached from starts 1..start_max (values capped)."""
    seen_min: set[int] = set()
    cycles: list[list[int]] = []
    for s in range(1, start_max + 1):
        y = s
        visited: dict[int, int] = {}
        step = 0
        ok = True
        while y not in visited:
            visited[y] = step
            y = y // 2 if y % 2 == 0 else (a * y + c) // 2
            step += 1
            if abs(y) > cap or y == 0:
                ok = False
                break
        if not ok:
            continue
        # y is on the cycle
        cyc = [y]
        z = y // 2 if y % 2 == 0 else (a * y + c) // 2
        while z != y:
            cyc.append(z)
            z = z // 2 if z % 2 == 0 else (a * z + c) // 2
        m = min(cyc)
        if m in seen_min:
            continue
        seen_min.add(m)
        i = cyc.index(m)
        cycles.append(cyc[i:] + cyc[:i])
    return cycles


def translation(bits: list[int], a: int) -> int:
    """C(W) with 2^l T^l(x) = a^k x + C(W) for T(x) = (a^b x + b)/2."""
    # sum over odd positions t of a^{#ones after t} * 2^t
    total = 0
    ones_after = sum(bits)
    for t, b in enumerate(bits):
        if b:
            ones_after -= 1
            total += a**ones_after * 2**t
    return total


def lap_from_word(bits: list[int], a: int) -> list[Fraction]:
    n = len(bits)
    k = sum(bits)
    x0 = Fraction(translation(bits, a), 2**n - a**k)
    xs = [x0]
    for b in bits[:-1]:
        x = xs[-1]
        xs.append((a * x + 1) / 2 if b else x / 2)
    # closure and parity replay
    x = xs[-1]
    assert ((a * x + 1) / 2 if bits[-1] else x / 2) == x0
    for xi, b in zip(xs, bits):
        num, den = xi.numerator, xi.denominator
        assert den % 2 == 1 and (num % 2) == b, "parity replay failed"
    return xs


def cyc_slice(bits: list[int], start: int, length: int) -> list[int]:
    n = len(bits)
    return [bits[(start + t) % n] for t in range(length)]


class Stats:
    def __init__(self) -> None:
        self.classes = 0
        self.transitions = 0
        self.maxE = -math.inf
        self.maxE_at: tuple = ()
        self.maxDelta = -math.inf
        self.maxDelta_at: tuple = ()
        self.maxE_q1 = -math.inf
        self.maxE_q1_at: tuple = ()


def analyse(
    bits: list[int], xs: list[Fraction], a: int, st: Stats, tag: str, top: int = 3
) -> None:
    n = len(bits)
    kk = sum(bits)
    lam = log2(a) - 1
    Q = xs[0].denominator
    assert all(x.denominator == Q for x in xs), "common denominator fails"
    for d in range(1, n):
        agree = [bits[i] == bits[(i + d) % n] for i in range(n)]
        assert not all(agree), "full agreement contradicts primitivity"
        # arc counts
        arc = [0] * n
        s0 = sum(cyc_slice(bits, 0, d))
        arc[0] = s0
        for i in range(1, n):
            s0 += bits[(i - 1 + d) % n] - bits[i - 1]
            arc[i] = s0
        # maximal cyclic runs of agreement
        j0 = agree.index(False)
        runs: list[tuple[int, int]] = []  # (start, length)
        i = 0
        while i < n:
            p = (j0 + i) % n
            if agree[p]:
                ln = 0
                while i < n and agree[(j0 + i) % n]:
                    ln += 1
                    i += 1
                runs.append((p, ln))
            else:
                i += 1
        byw: dict[int, list[tuple[int, int]]] = {}
        for p, ln in runs:
            # arc count is constant along a run (bits entering = bits leaving)
            for t in range(ln + 1):
                assert arc[(p + t) % n] == arc[p]
            byw.setdefault(arc[p], []).append((p, ln))
        for w, rl in byw.items():
            qden = Q // gcd(Q, abs(2**d - a**w))
            sels: list[list[tuple[int, int]]] = [rl]
            srt = sorted(rl, key=lambda r: -r[1])
            for t in range(1, top + 1):
                if len(rl) > t:
                    sels.append(srt[:t])
            for sel in sels:
                st.classes += 1
                sel = sorted(sel)
                s = len(sel)
                L = sum(ln for _, ln in sel)
                J = sum(sum(cyc_slice(bits, p, ln)) for p, ln in sel)

                def D(p: int) -> int:
                    diff = xs[(p + d) % n] - xs[p % n]
                    assert diff != 0, "D = 0 contradicts primitivity"
                    assert diff.denominator == qden, (
                        f"q mismatch {diff.denominator} vs {qden}"
                    )
                    v = qden * diff
                    assert v.denominator == 1
                    return int(v)

                sumlog = 0.0
                for r in range(s):
                    p, ln = sel[r]
                    e = (p + ln) % n
                    # match block
                    U = cyc_slice(bits, p, ln)
                    km = sum(U)
                    assert 2**ln * D(e) == a**km * D(p)
                    # gap block e -> next start
                    pn = sel[(r + 1) % s][0]
                    lg = (pn - e) % n
                    if s == 1 and lg == 0:
                        lg = n
                    Ug = cyc_slice(bits, e, lg)
                    Vg = cyc_slice(bits, e + d, lg)
                    k = sum(Ug)
                    assert k == sum(Vg), "gap weights differ"
                    A = qden * (translation(Vg, a) - translation(Ug, a))
                    assert 2**lg * D(pn) == a**k * D(e) + A, "recurrence fails"
                    cap = 2 ** (lg - k) * (a**k - 2**k) // (a - 2)
                    assert abs(A) <= qden * cap, "translation cap fails"
                    st.transitions += 2
                    if A != 0:
                        sumlog += log2(abs(A))
                E = (n - sumlog) / n
                Delta = (L + lam * J - lam * kk - s * log2(qden)) / n
                at = (tag, n, kk, d, w, s, L, J, qden)
                if E > st.maxE:
                    st.maxE, st.maxE_at = E, at
                if qden == 1 and E > st.maxE_q1:
                    st.maxE_q1, st.maxE_q1_at = E, at
                if Delta > st.maxDelta:
                    st.maxDelta, st.maxDelta_at = Delta, at


def bits_of(cyc: list[int]) -> list[int]:
    return [y & 1 for y in cyc]


def worlds() -> None:
    print("== real cycles in 3x+c / 5x+c worlds ==")
    specs: list[tuple[int, int]] = []
    for c in range(-401, 402, 2):
        if c % 3 != 0:
            specs.append((3, c))
    for c in (1, 3, -1, -3, 7, 9):
        specs.append((5, c))
    tot = Stats()
    per: list[tuple] = []
    longest: list[tuple[int, int, int]] = []
    for a, c in specs:
        cyc_list = find_cycles(a, c, 3000 if a == 3 else 300, 10**15)
        st = Stats()
        for cyc in cyc_list:
            b = bits_of(cyc)
            if sum(b) == 0:
                continue
            xs = [Fraction(y, c) for y in cyc]
            # sanity: xs is the rational ax+1 lap of the word
            assert lap_from_word(b, a)[0] == xs[0]
            analyse(b, xs, a, st, f"{a}x{c:+d} min={cyc[0]}")
            analyse(b, xs, a, tot, f"{a}x{c:+d} min={cyc[0]}")
            longest.append((len(b), a, c))
        per.append((a, c, len(cyc_list), st.maxE, st.maxDelta))
    longest.sort(reverse=True)
    print(f"cycles: {len(longest)}, longest (N,a,c): {longest[:6]}")
    print(f"classes {tot.classes}, transitions {tot.transitions}")
    print(f"max E/N = {tot.maxE:.4f} at {tot.maxE_at}")
    print(f"max E/N with q=1 = {tot.maxE_q1:.4f} at {tot.maxE_q1_at}")
    print(f"max Delta/N = {tot.maxDelta:.4f} at {tot.maxDelta_at}")
    # long cycles only
    stL = Stats()
    for a, c in specs:
        for cyc in find_cycles(a, c, 3000 if a == 3 else 300, 10**15):
            if len(cyc) >= 60:
                analyse(
                    bits_of(cyc),
                    [Fraction(y, c) for y in cyc],
                    a,
                    stL,
                    f"{a}x{c:+d} min={cyc[0]}",
                )
    print(f"[N>=60] classes {stL.classes} max E/N = {stL.maxE:.4f} at {stL.maxE_at}")
    print(f"[N>=60] max E/N q=1 = {stL.maxE_q1:.4f} at {stL.maxE_q1_at}")
    print(f"[N>=60] max Delta/N = {stL.maxDelta:.4f} at {stL.maxDelta_at}")


def rational(seed: int = 1) -> None:
    print("== generalized rational laps (random words with planted copies) ==")
    rng = random.Random(seed)
    st = Stats()
    count = 0
    for n in (40, 80, 160, 320):
        for _ in range(12 if n < 320 else 4):
            p = rng.randint(n // 6, n // 3)
            r1 = rng.randint(1, n // 6)
            r2 = n - 2 * p - r1
            if r2 < 1:
                continue
            P = [int(rng.random() < 0.63) for _ in range(p)]
            R1 = [int(rng.random() < 0.63) for _ in range(r1)]
            R2 = [int(rng.random() < 0.63) for _ in range(r2)]
            b = P + R1 + P + R2
            if sum(b) == 0 or 2 ** len(b) == 3 ** sum(b):
                continue
            # primitivity: word not a proper power
            if any(len(b) % t == 0 and b == b[:t] * (len(b) // t) for t in range(1, n)):
                continue
            xs = lap_from_word(b, 3)
            analyse(b, xs, 3, st, f"rand n={n}", top=2)
            count += 1
    print(f"laps {count}, classes {st.classes}, transitions {st.transitions}")
    print(f"max E/N = {st.maxE:.4f} at {st.maxE_at[:9]}")
    print(f"max Delta/N = {st.maxDelta:.4f} at {st.maxDelta_at[:9]}")


def section6(imax: int = 256) -> None:
    print("== section 6 control (many short matches, q = 1) ==")
    A0, B0, Z0 = [1, 0, 1], [1, 1, 1, 0, 0], [0, 0, 0, 0, 1, 1, 1, 1, 1, 0]
    A1, B1, Z1 = [1, 1, 0], [1, 0, 1, 1, 0], [0, 1, 0, 1, 1, 0, 1, 1, 0, 0]
    rho = log2(3)
    lam = rho - 1
    bad = 0
    last = None
    for i in range(1, imax + 1):
        j = math.ceil(i * (2 * rho - 3) / (5 - 3 * rho))
        h0 = A0 * i + B0 * j + Z0
        h1 = A1 * i + B1 * j + Z1
        assert sum(h0) == sum(h1)
        word = h0 + h1
        n = len(h0)
        xs = lap_from_word(word, 3)
        N = len(word)
        if any(N % t == 0 and word == word[:t] * (N // t) for t in range(1, N)):
            bad += 1
            continue
        # differences at token starts in half 0 vs half 1 (shift d = n)
        starts = (
            [3 * t for t in range(i)] + [3 * i + 5 * t for t in range(j)] + [3 * i + 5 * j]
        )
        for p in starts:
            diff = xs[p + n] - xs[p]
            if abs(diff) != 2:
                bad += 1
                break
        # marked: first bit of every A, first and last bit of every B
        L = i + 2 * j
        J = i + j  # A starts with 1; B = 1..0 / 1..0 -> one odd among first+last
        k = sum(h0)
        assert n == 3 * i + 5 * j + 10 and k == 2 * i + 3 * j + 5
        # agreement of marked bits
        for t in range(i):
            assert h0[3 * t] == h1[3 * t]
        for t in range(j):
            q0 = 3 * i + 5 * t
            assert h0[q0] == h1[q0] and h0[q0 + 4] == h1[q0 + 4]
        last = (i, n, k, (L + lam * J) / n, lam * k / n)
    print(f"i<= {imax}: failures {bad}; last {last}")
    # limit
    r = (2 * rho - 3) / (5 - 3 * rho)
    print(f"limit (L+lam J)/n = {(1 + 2 * r + lam * (1 + r)) / (3 + 5 * r):.6f}")
    print(f"limit lam k/n     = {lam * (2 + 3 * r) / (3 + 5 * r):.6f}")


def constants() -> None:
    print("== constants ==")
    rho = log2(3)
    lam = rho - 1
    print(f"1-1/rho          = {1 - 1 / rho:.6f}  (note 0.369070)")
    print(f"lam/(2rho-1)     = {lam / (2 * rho - 1):.6f}  (note 0.269577)")
    print(f"(1-rho^-2)/2     = {(1 - rho**-2) / 2:.7f} (note 0.3009638)")
    print(f"1+rho/lam        = {1 + rho / lam:.6f}  (note 3.709511)")
    print(f"(2-rho)/rho^2    = {(2 - rho) / rho**2:.6f}  (note 0.165214)")
    # LP: three sets each weight <= lam K, total weight N + lam K, max pos weight rho
    # uncovered positions >= (N + lam K - 3 lam K)/rho, minimized at K/N = 1/rho
    print(f"3-set miss at K/N=1/rho: {(1 - 2 * lam / rho) / rho:.6f}")


if __name__ == "__main__":
    which = sys.argv[1:] or ["constants", "section6", "rational", "worlds"]
    for w in which:
        {"constants": constants, "section6": section6, "rational": rational, "worlds": worlds}[w]()
