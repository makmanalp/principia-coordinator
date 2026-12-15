#!/usr/bin/env python3
"""Exact replay of callers printed by pair95.  Pandoro107, stdlib, exact integers.  Map T(2u)=u, T(2u+1)=3u+2.
Usage: python3 -I replay95.py R FILE [--perturb]      R = 0 (k = 3w) or 2 (k = 3w+2)
Line format: S|X K o e word   (word[i] = parity of back-step i from the head x; S = straight, X = crossed).
For each caller: rebuild D(w) = D0 + D1 w exactly from the word, then check as affine identities in w that
T^K D = x, T^K (9D-1) = y (straight) or T^K D = y, T^K (9D-1) = x (crossed), with x = L(w), y = 81 L - 44, and on
20 random w up to 10^30 by direct iteration.  Prints clocks, orientation, D(w), log2(D/S) for both coefficients, the residue family (Dingus106's labels) and
whether the same word gives a caller on the whole k-line (then it also serves k = 1 mod 3).
odd = odd steps of the arm that reaches x (D straight, 9D-1 crossed)."""
import sys, random
from math import log2
S0, S1 = 52901429920393701682, 67390312367240773632
L0, L1 = 13091596224496118, 16677181699666569
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def Tk(n, k):
    for _ in range(k): n = T(n)
    return n
def fwd(a, b, k):
    """T^k on a form a + b w; None if a parity is not constant in w"""
    for _ in range(k):
        if b % 2: return None
        if a % 2 == 0: a, b = a // 2, b // 2
        else: a, b = (3 * a + 1) // 2, 3 * b // 2
    return a, b
def line(R):
    return (S0 + R * S1, 3 * S1), (L0 + R * L1, 3 * L1)
def donor(R, kind, K, word):
    (s0, s1), (x0, x1) = line(R)
    A, B = x0, x1                                   # exact backward form
    for p in word:
        if p == '1':
            assert (2 * A - 1) % 3 == 0 and (2 * B) % 3 == 0, 'odd back-step not integral'
            A, B = (2 * A - 1) // 3, 2 * B // 3
        else: A, B = 2 * A, 2 * B
    if kind == 'X':
        assert (A + 1) % 9 == 0 and B % 9 == 0, 'crossed: 9D-1 form not = 8 mod 9'
        A, B = (A + 1) // 9, B // 9
    return A, B
RAISED = ((1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184))
def family(D0, D1):
    """residue family of D(w) in Dingus106's reading (work/row30-donor/replay30.py); only for D = 82 mod 288"""
    if not (D0 % 288 == 82 and D1 % 288 == 0): return 'D=%d mod 288' % (D0 % 288) + ('' if D1 % 288 == 0 else '(not constant)')
    h0, h1 = (D0 - 82) // 288, D1 // 288
    if h1 % 32768 == 0 and h0 % 32768 == 20871: return 'raised'
    if h0 % 8 == 7 and h1 % 8 == 0: return 'five'
    if h0 % 2 == 0 and h1 % 2 == 0: return 'one'
    if h0 % 16 == 3 and h1 % 16 == 0: return 'six'
    if (h0 % 8 == 5 and h1 % 8 == 0) or (h0 % 16 == 1 and h1 % 16 == 0) or (h0 % 32 == 9 and h1 % 32 == 0): return 'raised'
    return 'other(h%%32=%d)' % (h0 % 32)
def kline(R, kind, word, D0, D1):
    """does the same word give an integral caller on the whole k-line (slope 3^34 in k) that restricts to D(w)?"""
    A, B = L0, L1
    for p in word:
        if p == '1':
            if (2 * A - 1) % 3 or (2 * B) % 3: return False
            A, B = (2 * A - 1) // 3, 2 * B // 3
        else: A, B = 2 * A, 2 * B
    if kind == 'X':
        if (A + 1) % 9 or B % 9: return False
        A, B = (A + 1) // 9, B // 9
    return (A + B * R, 3 * B) == (D0, D1)
def check(R, kind, K, D0, D1, rng):
    (s0, s1), (x0, x1) = line(R)
    y0, y1 = 81 * x0 - 44, 81 * x1
    f1, f2 = fwd(D0, D1, K), fwd(9 * D0 - 1, 9 * D1, K)
    want = ((x0, x1), (y0, y1)) if kind == 'S' else ((y0, y1), (x0, x1))
    ident = (f1, f2) == want
    ints = 0
    for _ in range(20):
        w = rng.randrange(0, 10 ** 30)
        D = D0 + D1 * w; x = x0 + x1 * w; y = 81 * x - 44
        a, b = Tk(D, K), Tk(9 * D - 1, K)
        if (a, b) == ((x, y) if kind == 'S' else (y, x)) and D > 0: ints += 1
    return ident, ints
def fmt(D1):
    e2 = (D1 & -D1).bit_length() - 1; r = D1 >> e2; e3 = 0
    while r % 3 == 0: r //= 3; e3 += 1
    assert r == 1
    return '2^%d*3^%d' % (e2, e3)
def main():
    R = int(sys.argv[1]); fn = sys.argv[2]; pert = '--perturb' in sys.argv
    rng = random.Random(9500 + R)
    (s0, s1), _ = line(R)
    out = []; bad = 0; n = 0
    for ln in open(fn):
        t = ln.split()
        if not t or t[0] not in 'SX': continue
        kind, K, o, word = t[0], int(t[1]), int(t[2]), (t[4] if len(t) > 4 else '')
        D0, D1 = donor(R, kind, K, word); n += 1
        ident, ints = check(R, kind, K, D0, D1, rng)
        if not (ident and ints == 20): bad += 1
        r0, r1 = log2(D0 / s0), log2(D1 / s1)
        brk = ''
        if pert:
            p = [check(R, kind, K, D0 + 2 ** 20, D1, rng), check(R, kind, K, D0 + 2 ** K, D1, rng), check(R, kind, K, D0, 3 * D1, rng)]
            brk = '  perturb(+2^20,+2^K,slope*3): ' + ','.join('broken' if (not a and b == 0) else 'NOT-BROKEN(%s,%d)' % (a, b) for a, b in p)
        out.append((K, kind, D0, D1, r0, r1, o, ident, ints, brk + '  [%s]%s' % (family(D0, D1), ' whole-k-line' if kline(R, kind, word, D0, D1) else '')))
    out.sort()
    for K, kind, D0, D1, r0, r1, o, ident, ints, brk in out:
        print('%-8s clocks %d/31  odd=%d  D = %d + %s w   log2(D0/S0)=%.2f log2(D1/S1)=%.2f   identity %s, integers %d/20%s' % (
            'straight' if kind == 'S' else 'crossed', K, o, D0, fmt(D1), r0, r1, 'ok' if ident else 'FAIL', ints, brk))
    print('# line k=3w+%d: %d callers replayed, %d failures' % (R, n, bad))
main()
