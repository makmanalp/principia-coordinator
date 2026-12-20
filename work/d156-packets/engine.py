"""Dingus156, part m-3a7ce9410c8d. Exact-integer engines, stdlib only.

A. Deterministic chart update (anton n-e746be90cf eq. (2)) and replay of the three
   Closed lists of Collatz/Ledger/SignedPacketRuns.lean; then, for every first
   violation at every list state, the continuation words that return to the list.
B. Ancestor sieve: for a stream prefix after the opening 000 and a class of w mod 3^s,
   is there Y < x0 = 1024 w - 5 with T^D(Y) on the orbit (chart 3v-7) or on the
   twin orbit (chart 5v-5) at packet time K?  Uniform on the class (affine in t).

Conventions: x = 2v - 5, packet b: 8 v' = 9 v + b (b=0: 110, b=1: 101).
Chart y = lam*v + e.  Lean Chart <a,q,d,c>: q*y + d = a*v + c.
"""
from fractions import Fraction as Fr
from itertools import product
import sys


def T3(z):
    j = 0
    for _ in range(3):
        if z.denominator % 2 == 0:
            return None
        if z.numerator % 2:
            z = (3 * z + 1) / 2
            j += 1
        else:
            z = z / 2
    return z, j


def upd(lam, e, b):
    r = T3(e - lam * b)
    if r is None:
        return None
    zp, j = r
    lam2 = lam * Fr(3) ** (j - 2)
    return lam2, zp + lam2 * b


LISTS = {
    "wide": (2, 4, [(1693, 729, 7290, 0, 0), (1693, 729, 7775, 1, 3), (1693, 2187, 7865, 1, 2),
                    (1693, 2187, 6326, 1, 1), (1693, 729, 5597, 1, 0), (1693, 729, 5841, 0, 1),
                    (1693, 243, 5994, 0, 0), (1693, 729, 6561, 0, 0), (1693, 243, 6803, 1, 3),
                    (1693, 243, 6804, 0, 0), (1693, 2187, 7046, 1, 3), (1693, 729, 6407, 1, 2)]),
    "short": (2, 2, [(73, 27, 188, 1, 1), (73, 27, 197, 1, 0), (73, 27, 198, 0, 1), (73, 27, 189, 0, 0)]),
    "freeZero": (1, 3, [(365, 243, 562, 1, 2), (365, 243, 526, 1, 1), (365, 81, 445, 1, 0),
                        (365, 81, 450, 0, 0), (365, 81, 405, 0, 0), (365, 81, 481, 1, 2),
                        (365, 81, 400, 1, 2), (365, 81, 445, 1, 1)]),
}


def chart(s):
    a, q, d, _, _ = s
    return Fr(a, q), Fr(-d, q)


def replay(name):
    z, o, L = LISTS[name]
    S = {(chart(s), s[3], s[4]) for s in L}
    ok = True
    for s in L:
        lam, e = chart(s)
        for b in (0, 1):
            if not (s[4] == 0 or s[3] == b):
                continue
            w2 = max(s[4] - 1, 0) if s[3] == b else (z if b == 0 else o) - 1
            if (upd(lam, e, b), b, w2) not in S:
                ok = False
    return ok


def violations(name, N):
    """First violations of the list's own run rule and the words that return to the list."""
    z, o, L = LISTS[name]
    home = {(chart(s), s[3]) for s in L if s[4] == 0}
    out = []
    for s in L:
        if s[4] == 0:
            continue
        run = (o if s[3] == 1 else z) - s[4]          # length of the short run
        kind = ("one-run of length %d" % run) if s[3] == 1 else ("zero-run of length %d" % run)
        b = 1 - s[3]
        st = upd(*chart(s), b)
        frontier = [((b,), st)]
        rets, mass = [], Fr(0)
        for depth in range(1, N + 1):
            nxt = []
            for word, c in frontier:
                if c is None:
                    continue
                if (c, word[-1]) in home and depth > 1:
                    rets.append(word)
                    mass += Fr(1, 2 ** (len(word) - 1))
                    continue
                for bb in (0, 1):
                    nxt.append((word + (bb,), upd(c[0], c[1], bb)))
            frontier = nxt
        # slope of the non-returning continuations relative to the list slope, in powers of 3
        import math
        lo = hi = None
        for word, c in frontier:
            if c is None:
                continue
            k = round(math.log(c[0] / chart(s)[0], 3))
            lo = k if lo is None else min(lo, k)
            hi = k if hi is None else max(hi, k)
        out.append((s, kind, st, rets, mass, len(frontier), lo, hi))
    return out


# ---------------------------------------------------------------- engine B
def v3(n):
    k = 0
    while n % 3 == 0:
        n //= 3
        k += 1
    return k


def cylinder(bits, s, r3):
    """w = w0 + M t realises the stream prefix `bits` from v0 = 729 w, with w = r3 mod 3^s."""
    w0, c, d = 0, 729, 0
    for i, b in enumerate(bits):
        m = 8 ** (i + 1)
        for u in range(8):
            if (c * (w0 + 8 ** i * u) + d + b * 8 ** i) % m == 0:
                w0 += 8 ** i * u
                break
        else:
            raise ValueError
        c, d = 9 * c, 9 * d + b * 8 ** i
    K = len(bits)
    M2, M3 = 8 ** K, 3 ** s
    if M3 > 1:
        w0 = w0 + M2 * (((r3 - w0) * pow(M2, -1, M3)) % M3)
    M = M2 * M3
    av, bv = c * M // M2, (c * w0 + d) // M2
    assert (c * w0 + d) % M2 == 0
    return w0, M, av, bv


def sieve(bits, s, r3, cap_nodes=400000):
    """Cheapest Y = alpha t + beta below x0 that is an ancestor of 3 v_K - 7 or 5 v_K - 5.
    Returns (alpha/alpha0 as Fraction, alpha, beta, which) or None; 'cap' if the node cap is hit."""
    w0, M, av, bv = cylinder(bits, s, r3)
    a0, b0 = 1024 * M, 1024 * w0 - 5
    tm = 0 if w0 > 0 else 1
    best = None
    stack = [(3 * av, 3 * bv - 7, "A"), (5 * av, 5 * bv - 5, "B")]
    seen = set()
    while stack:
        al, be, tag = stack.pop()
        if (al, be) in seen:
            continue
        seen.add((al, be))
        if len(seen) > cap_nodes:
            return "cap"
        if (al, be) != (a0, b0) and al <= a0 and al * tm + be < a0 * tm + b0:
            if w0 == 0:
                assert be <= -5, ("sign control broken", bits, s, r3, al, be)
            if best is None or (al, be) < (best[1], best[2]):
                best = (Fr(al, a0), al, be, tag)
        k = v3(al)
        if al * 2 ** k > a0 * 3 ** k:          # even with every remaining trit spent it stays above x0
            continue
        if al % 3:
            continue
        if (2 * be - 1) % 3 == 0:
            stack.append((2 * al // 3, (2 * be - 1) // 3, tag))
        if be % 3:
            stack.append((2 * al, 2 * be, tag))
    return best


def check_merge(bits, s, r3, res, tests=(0, 1, 2, 5)):
    """Independent forward check of one reported comparison on actual integers."""
    w0, M, _, _ = cylinder(bits, s, r3)
    _, al, be, tag = res
    for t in tests:
        if w0 == 0 and t == 0:
            continue
        w = w0 + M * t
        x, Y = 1024 * w - 5, al * t + be
        assert 0 < Y < x
        orb = set()
        v = 512 * w
        for i in range(3 + len(bits)):
            b = 0 if i < 3 else bits[i - 3]
            assert (9 * v + b) % 8 == 0
            v = (9 * v + b) // 8
        target = 3 * v - 7 if tag == "A" else 5 * v - 5
        y = Y
        for _ in range(40 * (len(bits) + 6)):
            if y == target:
                break
            y = (3 * y + 1) // 2 if y % 2 else y // 2
        assert y == target, (bits, s, r3, res, t)
    return True


if __name__ == "__main__":
    for name in LISTS:
        print("replay", name, replay(name))
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    for name in LISTS:
        print("\n== first violations of list", name, "rule", LISTS[name][:2], "clock", N)
        for s, kind, st, rets, mass, nopen, lo, hi in violations(name, N):
            rets.sort(key=lambda w: (len(w), w))
            ex = ["".join(map(str, w)) for w in rets[:5]]
            print(" state", s, kind, "| returns:", len(rets), "share", float(mass),
                  "| open at clock:", nopen, "slope 3^[%s,%s]" % (lo, hi), "| e.g.", ex)
    print("\n== ancestor sieve (opening 000, then word, then every continuation of length c; w mod 3^s)")
    rows = [("len1 '10'", (1, 0)), ("len2 '110'", (1, 1, 0)), ("len3 '1110'", (1, 1, 1, 0)),
            ("isolated zero '1101'", (1, 1, 0, 1)), ("'010'", (0, 1, 0)), ("'0110'", (0, 1, 1, 0)),
            ("'01110'", (0, 1, 1, 1, 0)), ("'0111101'", (0, 1, 1, 1, 1, 0, 1)),
            ("control: empty word", ())]
    C, S = (0, 2, 4), (0, 1, 2, 3, 4)
    for label, base in rows:
        print(label)
        for c in C:
            line = []
            for s in S:
                tot = hit = caps = 0
                surv = []
                for cont in product((0, 1), repeat=c):
                    for r3 in range(3 ** s):
                        tot += 1
                        r = sieve(base + cont, s, r3)
                        if r == "cap":
                            caps += 1
                        elif r is not None:
                            hit += 1
                            check_merge(base + cont, s, r3, r)
                        else:
                            surv.append(("".join(map(str, cont)), r3))
                line.append("s=%d: %d/%d%s" % (s, hit, tot, (" cap%d" % caps) if caps else ""))
                if c == C[-1] and s == S[-1]:
                    keep = surv[:6]
            print("   c=%d  " % c + "   ".join(line))
        print("   survivors at c=%d, s=%d (continuation, w mod 3^%d):" % (C[-1], S[-1], S[-1]), keep)
