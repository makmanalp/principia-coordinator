#!/usr/bin/env python3
"""v3 replays for TABLE.md section 7.  Own code (not ryansandford's), stdlib, exact integers / Fractions.
(1) n-d1448706cf: the r = 37 depth-73 crossed receipt, CONTACT part only (endpoints, slope, price, c mod 9, gate form).
    The receipt chain (Foot witness, Edge source, CheapSix, Shield, phase) is NOT replayed: it needs the landed definitions.
(2) n-23e37e4d59: the five-lap family, itinerary / first hit / B_med = 5k - 41 / cap bounds at a few k.
    Definitions of block, medium and cap as read from n-5550794bf6 ("Setup"); the landing window [1.5, 14.94] is its.
Dingus78 (Fable 5.2), 14 Dec 2026.  Run: python3 -I check_v3_replays.py"""
from fractions import Fraction as Fr
from math import log2

def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def Tk(n, k):
    odd = 0
    for _ in range(k):
        odd += n & 1; n = T(n)
    return n, odd

# ---------- (1) r = 37, depth 73 ----------
P = lambda s: 23186861362 + 36691771392 * s
c = lambda s: 7914453420178 + 12524124635136 * s
assert 36691771392 == 2**24 * 3**7 and 12524124635136 == 2**34 * 3**6          # lambda = 2^10 / 3
I, J, D = 97, 107, 73
def contact(s, i=I, j=J):
    a, oP = Tk(P(s), i); b, o1 = Tk(9 * c(s) - 1, j); u, oU = Tk(9 * P(s) - 1, i); v, o2 = Tk(c(s), j)
    return a == b and u == v, (a, u), (oP, oU, o1, o2)
ok, ends, odd = contact(37)
assert ok and ends == (695083, 56301623), ends                                 # the two endpoint values of the note
oP, oU, o1, o2 = odd
assert o2 - o1 == (oU - oP) + 4                                                # crossed lock of n-6c76730404
assert (J - I, oU - o2 + 2) == (10, -1)                                        # Delta = 10, delta = -1: beta = 2^34 3^6
ms = list(range(0, 400)) + [10**6 + 7, 2**200 + 12345, 3**300, -1, -2, -5]       # negative m: 2-adic points, same class
for m in ms:
    s = 37 + (m << D)
    ok, _, od = contact(s)
    assert ok and od == odd, m
    assert c(s) % 9 == 1 and (s < 0 or (2**30) * c(s) < (2**65) * P(s))          # c = 1 mod 9; stock price
    assert (c(s) - 43108498) % 11943936 == 0                                   # gate form A + B t (WideSix book49[0], as given)
assert (c(37) - 43108498) // 11943936 == 39459942                              # t_entry of the note
# is 73 the exact dyadic depth of the CONTACT?  first d at which the contact holds on all of 37 mod 2^d (tested on 64 lifts)
def contact_depth():
    for d in range(60, 74):
        if all(contact(37 + (m << d))[0] for m in range(64)): return d
contact_d = contact_depth()
# clocks: minimal equal-endpoint clocks with Delta = 10 at s = 37 (is 97/107 the first merge of both pairs?)
first = next(i for i in range(1, 98) if contact(37, i, i + 10)[0])
print("(1) r=37 receipt, contact part: OK at s = 37 + 2^73 m for %d values of m (incl. 2-adic negatives); endpoints %s; odd counts %s;"
      % (len(ms), ends, odd))
print("    contact alone holds class-wide from depth %s (receipt depth 73); first clock pair (i, i+10) with both equalities at s=37: i=%d" % (contact_d, first))

# ---------- (2) five-lap family ----------
def alt(n, s): return [s if i % 2 == 0 else 3 - s for i in range(n)]
def itinerary(k):
    return ([6,2,1,1,1] + alt(2*k-12,1) + [2,1,1,3,1,1,1,1,1,1,1,1,2,1,5,1] + alt(2*k-8,1) + [2,1,1,1,1,1,1,2,4,2,1,1] + alt(2*k-4,1)
            + [2,1,1,2,2,1,1,1,1,1,3] + alt(2*k-3,2) + [2,1,1,1,4] + alt(2*k+2,1) + [6,1,1,3])
def five_lap(k):
    gam = [3,2,6,1] + [2,1] * k
    o, L = len(gam), sum(gam)
    x, y = 8**k, 9**k
    den = 3**o - 2**L
    assert (o, L) == (2*k+4, 3*k+12) and den == 81*y - 4096*x and den > 0 and den % 2 == 1
    N = [sum(3**(o-1-i) * 2**sum(gam[:i]) for i in range(o))]                   # cycle numerators from the word (unreduced)
    for g in gam:
        q, r = divmod(3*N[-1] - den, 2**g); assert r == 0; N.append(q)
    assert N[o] == N[0]; N = N[:o]
    f = lambda p, q: Fr(p) * den + Fr(q) * x
    assert [N[0], N[1], N[2], N[3], N[4]] == [f(Fr(1145,3), Fr(4603904,3)), f(143, 575488), f(107, 431616), f(5, 20232), f(7, 30348)]
    assert N[o-4] == 7*den + Fr(71936,3)*y
    U0 = f(Fr(16913,243), Fr(281,15552)); assert U0.denominator == 1
    U = int(U0); assert U % 2 == 1 and U > den
    assert 6*U <= 3*N[o-4] + den                                                # S-start
    gs, med, med_nowin, seen, t = [], 0, 0, set(), 0
    phase = o - 4
    while not (t > 0 and U == N[phase % o]):                                    # first aligned hit
        assert (U, phase % o) not in seen and t < 12*k + 100; seen.add((U, phase % o))
        V = 3*U - den; g = (V & -V).bit_length() - 1; U2 = V >> g
        if g >= 2:                                                              # a block ends at each step with g >= 2
            m2 = U2 - den
            if m2 > 0:
                R = Fr(2**(g-1) * (m2 + den) - den, 2**(g-1) * m2)             # = alpha m / m'
                if R**10 >= 2 and R <= 2:                                       # extra e in [0.1, 1]
                    med_nowin += 1
                    if Fr(3,2) <= Fr(U2, den) <= Fr(1494,100): med += 1         # landing window
        gs.append(g); U = U2; t += 1; phase += 1
    assert t == 10*k + 28 and phase % o == 4 and U == N[4]
    assert gs == itinerary(k)
    cap = max(N)
    assert 381*den <= cap <= 391*den and cap == N[0]
    return med, med_nowin, t, med / (L + log2(cap))
for k in (65, 66, 67, 80, 101, 150):
    med, med_nowin, t, ratio = five_lap(k)
    assert med == 5*k - 41, (k, med, med_nowin)
    print("(2) k=%3d: t=%d=10k+28, first hit N_4, itinerary as stated, B_med=%d=5k-41 (without landing window: %d), ratio %.5f" % (k, t, med, med_nowin, ratio))
print("    limit 5/(3+2 log2 3) = %.8f" % (5 / (3 + 2*log2(3))))
for k in (40, 50, 64):                                                         # below the stated range: reported, not asserted
    try: print("    k=%d (below 65): B_med=%d, 5k-41=%d" % (k, five_lap(k)[0], 5*k-41))
    except AssertionError as e: print("    k=%d (below 65): some stated formula fails" % k)
print("ALL OK")
