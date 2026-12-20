"""Exact A = K(visitor)/K(m) for the landed escape exclusions (part m-039d1f3111fa).

Stdlib only.  Run: python3 -I work/p221-rank-table/ranks.py
K(x) = lim_i 2^i/3^{O_i(x)} * T^i(x) (shortcutLimitScore), T = shortcut map.
Section 1: exact rationals from the charts (lead-coefficient rule A = lambda_y/lambda_m).
Section 2: independent endpoint-score checks on concrete integers (finite clocks).
Section 3: reversed-span witness (untagged start, tagged visitor, critical prefix).
"""

from fractions import Fraction as F


def T(x: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def endpoint(i: int, x: int) -> F:
    o = 0
    for _ in range(i):
        if x % 2:
            o += 1
        x = T(x)
    return F(2**i * x, 3**o)


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def tagged(m: int) -> bool:
    k = v2(m + 5)
    return k >= 7 and k % 3 == 1


ALPHA = F(28, 27)
A0, B0 = 26351893475, 28780489241


def verdicts(name: str, A: F, worst: str) -> str:
    # worst: which tag pattern is possible; 'ty' = visitor may be tagged with untagged m
    k = "PASS" if A < 1 else "FAIL"
    wk = "PASS" if (A * ALPHA < 1 if worst == "ty" else A < ALPHA if worst == "mt" else A < 1) else "FAIL"
    return f"{name:34s} A={A} ~{float(A):.6f}  K:{k}  28/27-weighted:{wk} ({worst})"


def section1() -> None:
    print("== Section 1: exact A (lead-coefficient rule) ==")
    rows = []
    rows.append(("HLScopePrice descent/mixed/highLow n>=2", F(33, 32), "mt"))  # m tagged, W untagged (paid_W)
    rows.append(("highLow n=0 (a1=T^2 m)", F(3, 4), "any"))
    rows.append(("highLow n=1 (a2=T^5 m)", F(27, 32), "any"))
    for n in range(3):
        rows.append((f"short_packet n={n} (T^(3n+2) m)", F(3 ** (2 * n + 1), 2 ** (3 * n + 2)), "any"))
    rows.append(("SignedPacketRuns.wide_descent", F(1693, 2048), "ty"))
    rows.append(("SignedPacketRuns.short_descent", F(1971, 2048), "m always tagged"))
    for n in range(3, 9):
        rows.append((f"SignedPacketRuns.free_zero n={n}", F(365 * 9**n, 972 * 8**n), "m always tagged"))
    for n in range(3, 16):
        r = 8 if n <= 5 else 9 if n <= 8 else 10 if n <= 12 else 11
        rows.append((f"Separated.short_start n={n}", F(A0 * 3 ** (2 * n + 2 - r), 2 ** (34 - r) * 8**n), "y%8=7 untagged"))
    rows.append(("Separated.signed_start d=18,n=16 (max)", F(B0, 2**35), "y%8=7 untagged"))
    rows.append(("Separated.signed_start d=16,n=18 (max)", F(B0, 2**35), "y%8=7 untagged"))
    rows.append(("Separated restart n=17,k=21 (max)", F(B0 * 3**36, 2**92), "y%8=7 untagged"))

    def factor(d: int, L: int) -> int:
        return 9**L - 8**d * 9 ** (L - d) + 8**L

    for d, h, t in [(2, 11, 21), (6, 7, 13), (8, 7, 12)]:
        L = t
        n = 2 * L + h + 1
        rows.append((f"Filters.uniform d={d} L={L} n={n} (max)", F(2 ** (h - n - 2 * L) * factor(d, L)) if h - n - 2 * L >= 0 else F(factor(d, L), 2 ** (n + 2 * L - h)), "y%8=7 untagged"))
    rows.append(("Filters.uniform8 n=26", F(factor(8, 16), 2 ** (26 + 32 - 7)), "y%8=7 untagged"))
    G = F(3**29, 2**46)
    rows.append(("no_reversed_spans (29,46,29,46)", 1 - G + G * G, "ty"))
    G2 = F(3**41, 2**65)
    rows.append(("no_reversed_spans (41,65,41,65)", 1 - G2 + G2 * G2, "ty"))
    for name, A, worst in rows:
        print(verdicts(name, A, worst if worst in ("ty", "mt") else "any"), "|", worst)
    # filtered_descent: largest A < 1 over a range of L, n (shows A can exceed 27/28)
    best = []
    for d, h, t in [(2, 11, 21), (6, 7, 13), (8, 7, 12)]:
        for L in range(t, 200):
            for n in range(L, L + 3 * L + 40):
                lhs = 2 ** (2 * (n - L) + h + 1) * factor(d, L) + 5
                if lhs <= 2 * 8**n:
                    A = F(2 ** (2 * (n - L) + h + 1) * factor(d, L), 2 * 8**n)
                    if A > F(27, 28):
                        best.append((float(A), d, h, L, n))
                    break
    best.sort(reverse=True)
    print("filtered_descent cases with A > 27/28 (visitor untagged, so still PASS):", len(best), best[:3])
    print("33/32 < 28/27:", F(33, 32) < ALPHA, " (29,46) A >= 32/33:", 1 - G + G * G >= F(32, 33))


def lift(word: list[int]) -> int:
    """Least odd-or-even x >= 1 whose shortcut parities start with word."""
    x, mod = 0, 1
    for k in range(len(word)):
        for cand in (x, x + mod):
            y = cand
            ok = True
            for b in word[: k + 1]:
                if y % 2 != b:
                    ok = False
                    break
                y = T(y)
            if ok:
                x = cand
                break
        else:
            raise ValueError
        mod *= 2
    return x


def section2() -> None:
    print("== Section 2: endpoint-score ratios at matched clocks ==")
    import random

    random.seed(221)
    # HighLow: H=110, L=10; m tagged with first L after >=2 H; long random HL tail.
    for trial in range(3):
        hl = ["H", "H", "L"] + [random.choice("HL") for _ in range(120)]
        word = [d for s in hl for d in ((1, 1, 0) if s == "H" else (1, 0))]
        m = lift(word)
        # force m+5 = 128*8^k*odd by searching m + 2^len(word)*s
        s = 0
        while not (tagged(m) and (33 * m + 5) % 32 == 0):
            s += 1
            m = lift(word) + s * 2 ** len(word)
        W = (33 * m + 5) // 32
        Lp = len(word) - 4
        r = endpoint(Lp - 1, W) / endpoint(4 + Lp, m)
        print(f"highLow trial {trial}: m tagged={tagged(m)} W tagged={tagged(W)} ratio={float(r):.9f} target {33/32:.9f}")
    # wide_descent: m = 1024 w - 5, stream from 729 w, digits b with Runs 2 4, b0 = 0.
    for trial in range(3):
        b = [0, 0]
        while len(b) < 80:
            if b[-1] == 0:
                b += [1] * random.randint(4, 7)
            else:
                b += [0] * random.randint(2, 5)
        word = [1, 1, 0] * 3 + [d for bit in b for d in ((1, 1, 0) if bit == 0 else (1, 0, 1))]
        base = lift(word)
        s = 0
        m = base
        while not ((m + 5) % 1024 == 0 and ((m + 5) // 1024) % 2 == 0):
            s += 1
            m = base + s * 2 ** len(word)
        w = (m + 5) // 1024
        y = (1693 * w - 10) // 2
        i = len(b) - 2
        r = endpoint(2 + 3 * i, y) / endpoint(12 + 3 * i, m)
        print(f"wide trial {trial}: m tagged={tagged(m)} y tagged={tagged(y)} ratio={float(r):.9f} target {1693/2048:.9f}")


def from_gaps(e: list[int]) -> int:
    """Least positive odd x0 whose odd-visit gaps (2^e_i x_{i+1} = 3x_i+1) start with e."""
    c, d = 0, 0
    for ei in e:
        c, d = 3 * c + 2**d, d + ei
    J = len(e)
    mod = 2 ** (d + 1)
    x0 = (-c * pow(3, -J, mod)) % mod
    if ((3**J * x0 + c) >> d) % 2 == 0:
        x0 = (x0 + 2**d) % mod
    return x0


def gaps(x: int, n: int) -> list[int]:
    out = []
    for _ in range(n):
        y = 3 * x + 1
        k = v2(y)
        out.append(k)
        x = y >> k
    return out


def section3() -> None:
    print("== Section 3: reversed-span witness (h,a,r,b)=(29,46,29,46) ==")
    import random

    random.seed(46)
    h = r = 29
    a = b = 46
    G = F(3**29, 2**46)
    tried = 0
    for attempt in range(200000):
        ph1, ph2 = random.random(), random.random()
        e1 = [int((j + 1) * 45 / 29 + ph1) - int(j * 45 / 29 + ph1) for j in range(r)]
        e2 = [int((j + 1) * 46 / 29 + ph2) - int(j * 46 / 29 + ph2) for j in range(h)]
        for blk in (e1, e2):
            for _ in range(random.randint(0, 12)):
                j = random.randrange(len(blk) - 1)
                blk[j], blk[j + 1] = blk[j + 1], blk[j]
        e = e1 + e2 + e2[:30]  # 29-periodic from index 29: forward match at i = 0..29
        o, cl, ok = 0, 0, True
        for ei in e:  # critical 2^i <= 3^{O_i} at every shortcut clock
            for bit in [1] + [0] * (ei - 1):
                if 2**cl > 3**o:
                    ok = False
                    break
                o += bit
                cl += 1
            if not ok:
                break
        if not ok:
            continue
        tried += 1
        x0 = from_gaps(e)
        assert gaps(x0, len(e)) == e
        if tagged(x0):
            continue
        xs = [x0]
        for ei in e[:58]:
            xs.append((3 * xs[-1] + 1) >> ei)
        d29 = sum(e[:29])
        num = 2 ** (d29 + a) * xs[58] + 2 ** (a + b) * x0 - 2 ** (a + d29) * xs[29]
        assert num % 2 ** (a + b) == 0
        y0 = num // 2 ** (a + b)
        if tagged(y0):
            print("critical patterns tried:", tried)
            print("x0 =", x0, " v2(x0+5) =", v2(x0 + 5), "(untagged)")
            print("y0 =", y0, " v2(y0+5) =", v2(y0 + 5), "(tagged)")
            print("gaps e[0:88] =", "".join(map(str, e)))
            print("date29 =", d29, "< 46 = b;  date(i+58)-date(i+29) = 46 for i = 0..29")
            print("A = 1-G+G^2 ~", float(1 - G + G * G), "; y0/x0 ~", float(F(y0, x0)))
            print("(28/27)*A ~", float(ALPHA * (1 - G + G * G)), "> 1")
            return
    print("no witness found; critical patterns tried:", tried)


if __name__ == "__main__" and "--witness" not in __import__("sys").argv:
    section1()
    section2()
    section3()


def section3b(tries: int = 300000, K: int = 40) -> None:
    """Broader search: random critical prefix, Spans(29,29,46,46) forced at i=0..K-1 greedily."""
    print("== Section 3b: span witness with backward matches allowed ==")
    import random

    random.seed(4629)
    a = b = 46
    G = F(3**29, 2**46)
    for _ in range(tries):
        e = [random.choice((1, 1, 2, 2, 2, 3)) for _ in range(58)]
        date = [0]
        for g in e:
            date.append(date[-1] + g)
        if date[29] > 45 or date[58] - date[29] != a:
            continue
        ok = True
        for i in range(1, K + 1):
            fwd = date[i + 29] + a - date[i + 57]
            back = date[i + 29] - date[i] == b
            choices = ([random.choice((1, 2, 3))] if back else []) + ([fwd] if fwd >= 1 else [])
            if not choices:
                ok = False
                break
            g = random.choice(choices)
            e.append(g)
            date.append(date[-1] + g)
        if not ok:
            continue
        if any(not (e[i + 29] < e[i] + e[i + 58]) for i in range(K)):
            continue
        o, cl = 0, 0
        for g in e:
            for bit in [1] + [0] * (g - 1):
                if 2**cl > 3**o:
                    ok = False
                    break
                o += bit
                cl += 1
            if not ok:
                break
        if not ok:
            continue
        x0 = from_gaps(e)
        if tagged(x0):
            continue
        xs = [x0]
        for g in e[:58]:
            xs.append((3 * xs[-1] + 1) >> g)
        num = 2 ** (date[29] + a) * xs[58] + 2 ** (a + b) * x0 - 2 ** (a + date[29]) * xs[29]
        assert num % 2 ** (a + b) == 0
        y0 = num // 2 ** (a + b)
        if tagged(y0):
            backs = [i for i in range(1, K + 1) if date[i + 29] - date[i] == b]
            print("x0 =", x0, " v2(x0+5) =", v2(x0 + 5), "(untagged)")
            print("y0 =", y0, " v2(y0+5) =", v2(y0 + 5), "(tagged)")
            print("gaps e[0:%d] =" % len(e), "".join(map(str, e)))
            print("y0 gaps f[0:8] =", gaps(y0, 8), " x0 gaps =", e[:8])
            print("date29 =", date[29], "; backward matches at i =", backs[:10])
            print("Spans(29,29,46,46) holds at i = 0..%d; critical prefix holds for %d clocks" % (K - 1, date[-1]))
            print("A = 1-G+G^2 ~", float(1 - G + G * G), "; y0/x0 ~", float(F(y0, x0)))
            return
    print("no witness found")


def section3c(tries: int = 200000, K: int = 60) -> None:
    """Targeted: x0 gaps start 1,1 (untagged); visitor gaps f_i = e_i + e_{i+58} - e_{i+29}
    (Admissible.output) forced to 1,2,1,2,>=2 (tagged, v2(y0+5)=7) via a backward match at i=2."""
    print("== Section 3c: targeted span witness ==")
    import math
    import random

    random.seed(29)
    L3 = math.log2(3)
    cap = [math.floor(j * L3) for j in range(400)]
    a = b = 46
    G = F(3**29, 2**46)
    for _ in range(tries):
        e = [1, 1]
        d = [0, 1, 2]
        ok = True
        while len(e) < 58 and ok:
            j = len(e)
            opts = [g for g in (1, 2, 3) if d[-1] + g <= cap[j + 1]]
            if j == 28:
                opts = [g for g in opts if d[-1] + g <= 45]
            if not opts:
                ok = False
                break
            g = random.choice(opts) if random.random() < 0.5 else max(opts)
            e.append(g)
            d.append(d[-1] + g)
        if not ok or d[58] - d[29] != a or d[31] - d[2] != b:
            continue
        tail = [e[29], e[30] + 1, e[31] + 1 - e[2], e[32] + 2 - e[3]]
        if min(tail) < 1:
            continue
        e += tail
        e.append(max(1, e[33] + 2 - e[4]) + random.randint(0, 1))
        for g in e[58:]:
            d.append(d[-1] + g)
        for i in range(6, K + 1):
            fwd = d[i + 29] + a - d[i + 57]
            back = d[i + 29] - d[i] == b
            choices = ([random.choice((1, 2))] if back else []) + ([fwd] if fwd >= 1 else [])
            if not choices:
                ok = False
                break
            g = random.choice(choices)
            e.append(g)
            d.append(d[-1] + g)
        if not ok:
            continue
        spans = all(
            (d[i + 58] == d[i + 29] + a or d[i + 29] == d[i] + b) and e[i + 29] < e[i] + e[i + 58]
            for i in range(K)
        )
        crit = all(d[j] <= cap[j] for j in range(len(d)))
        if not (spans and crit):
            continue
        x0 = from_gaps(e)
        xs = [x0]
        for g in e[:58]:
            xs.append((3 * xs[-1] + 1) >> g)
        num = 2 ** (d[29] + a) * xs[58] + 2 ** (a + b) * x0 - 2 ** (a + d[29]) * xs[29]
        assert num % 2 ** (a + b) == 0
        y0 = num // 2 ** (a + b)
        f = [e[i] + e[i + 58] - e[i + 29] for i in range(K - 1)]
        assert gaps(y0, 20) == f[:20]
        if not tagged(x0) and tagged(y0):
            backs = [i for i in range(1, K) if d[i + 29] - d[i] == b]
            print("x0 =", x0)
            print("  v2(x0+5) =", v2(x0 + 5), "(untagged)")
            print("y0 =", y0)
            print("  v2(y0+5) =", v2(y0 + 5), "(tagged)")
            print("gaps e[0:%d] =" % len(e), "".join(map(str, e)))
            print("visitor gaps f[0:10] =", f[:10], "(checked against y0's real orbit for 20 gaps)")
            print("date29 =", d[29], "<= 45; backward matches at i =", backs)
            print("Spans(h=29,r=29,a=46,b=46) holds at i = 0..%d; critical 2^date(j) <= 3^j for j <= %d" % (K - 1, len(e)))
            print("A = 1-G+G^2 ~", float(1 - G + G * G), "; y0/x0 ~", float(F(y0, x0)))
            print("(28/27)*A ~", float(ALPHA * (1 - G + G * G)))
            return
    print("no witness found")


def witness_dates(rows: int = 12) -> list[int]:
    """svenullrich's tag-changing witness (msg 85c0a8f4): t(29j+i) = 46j + row_j[i], r=h=29, a=b=46."""
    gap_list = [1, 1, 2, 2, 1, 2, 2] + [1] * 10 + [2] * 12
    row0 = [0]
    for g in gap_list[:28]:
        row0.append(row0[-1] + g)
    row1 = [v - 1 for v in row0]
    row1[2], row1[3] = row0[2], row0[3]
    row2 = row1[:]
    row2[2] += 1
    out = list(row0) + [46 + v for v in row1] + [92 + v for v in row2]
    for j in range(3, rows):
        out += [46 * j + v - (j - 2) // 2 for v in row2]
    return out


def witness(K: int = 120) -> None:
    """Fixed regression case for #448: untagged start, tagged visitor, A = 1-G+G^2.

    Asserts: Spans(29,29,46,46) at i = 0..K-1 (forward or backward match), the gap inequality, the critical
    prefix 2^t(n) <= 3^n, normalized dates 0,1,2,4 (untagged) vs 0,1,3,4,6,7,9,11 (tagged), A ~ 0.975907."""
    print("== witness: svenullrich tag-changing case (h=r=29, a=b=46) ==")
    t = witness_dates(rows=(K + 59) // 29 + 2)
    e = [t[n + 1] - t[n] for n in range(len(t) - 1)]
    assert all(g >= 1 for g in e)
    for i in range(K):
        assert t[i + 58] == t[i + 29] + 46 or t[i + 29] == t[i] + 46, i
        assert e[i + 29] < e[i] + e[i + 58], i
    assert all(2 ** t[n] <= 3**n for n in range(len(t))), "critical prefix"
    f = [e[i] + e[i + 58] - e[i + 29] for i in range(K)]
    assert min(f) >= 1
    x0, y0 = from_gaps(e[:K]), from_gaps(f)
    d_x = [0]
    for g in e[:7]:
        d_x.append(d_x[-1] + g)
    d_y = [0]
    for g in f[:7]:
        d_y.append(d_y[-1] + g)
    print("original dates", d_x, " visitor dates", d_y)
    assert d_x[:4] == [0, 1, 2, 4] and not tagged(x0)
    assert d_y == [0, 1, 3, 4, 6, 7, 9, 11] and tagged(y0)
    G = F(3**29, 2**46)
    A = 1 - G + G * G
    assert abs(float(A) - 0.975907) < 1e-6
    print(f"OK: untagged v2(x0+5)={v2(x0 + 5)}, tagged v2(y0+5)={v2(y0 + 5)}, A={float(A):.6f}")


if __name__ == "__main__" and "--witness" in __import__("sys").argv:
    witness()
