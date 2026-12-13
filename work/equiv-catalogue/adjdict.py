#!/usr/bin/env python3
"""Exact-integer checks for the adjacency dictionary of CATALOGUE.md (stdlib only).

T is the shortcut map.  Adj(n) is the pair (n, n+1).  A pair link (u, v) is
"conjugate" to Adj(n) when T^i(n) = T^i'(u) and T^j(n+1) = T^j'(v) hold as
identities of affine forms in the parameter (forced steps only), so that for
every T-invariant P:  (P(u) <-> P(v))  <->  (P(n) <-> P(n+1)).

Part 1 checks the stated identities on a range of parameters.
Part 2 searches, for a given pair of affine forms, an adjacency representative.
"""
from fractions import Fraction as Fr
import itertools, sys

def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def Tk(n, k):
    for _ in range(k): n = T(n)
    return n

def check(name, f, rng=range(1, 400)):
    bad = [t for t in rng if not f(t)]
    print(('OK   ' if not bad else 'FAIL ') + name + ('' if not bad else f'  first bad t={bad[0]}'))
    return not bad

ok = True
# --- Part 1: identities ------------------------------------------------------
ok &= check('Adj(8j) ~ S(j)=(j,9j+2): T^3(8j)=j, T^3(8j+1)=9j+2',
            lambda j: Tk(8*j, 3) == j and Tk(8*j+1, 3) == 9*j+2)
ok &= check('Adj(4b-1) ~ Q(b)=(b,9b-1): T^2(4b)=b, T^2(4b-1)=9b-1',
            lambda b: Tk(4*b, 2) == b and Tk(4*b-1, 2) == 9*b-1)
ok &= check('Adj(2c-2) ~ crest(c)=(c-1,3c-1): T(2c-2)=c-1, T(2c-1)=3c-1',
            lambda c: T(2*c-2) == c-1 and T(2*c-1) == 3*c-1, range(2, 400))
ok &= check('crest(4y+1) ~ S(y): T^2(4y)=y, T^2(12y+2)=9y+2',
            lambda y: Tk(4*y, 2) == y and Tk(12*y+2, 2) == 9*y+2)
for G in range(1, 8):
    ok &= check(f'Level G={G}: Adj(2^(G+1)u-2): T(n)=2^G u-1, n+1=2^(G+1)u-1',
                lambda u: T(2**(G+1)*u-2) == 2**G*u-1)
    # crest form of LevelAt G (c=3^G m, c=1 mod 4) against the binary form, exchange of G factors
    ok &= check(f'exchange G={G}: T^G(2^G u-1)=3^G u-1 (u any)',
                lambda u: Tk(2**G*u-1, G) == 3**G*u-1)
ok &= check('index conjugation Adj(4a+1) ~ Adj(3a+1): T^2(4a+1)=3a+1, T^2(4a+2)=3a+2',
            lambda a: Tk(4*a+1, 2) == 3*a+1 and Tk(4*a+2, 2) == 3*a+2)
ok &= check('free: Adj(8j+4): T^3(8j+4)=T^3(8j+5)=3j+2',
            lambda j: Tk(8*j+4, 3) == Tk(8*j+5, 3) == 3*j+2, range(0, 400))
ok &= check('free: Adj(16f+2): T^4(16f+2)=T^4(16f+3)=9f+2',
            lambda f: Tk(16*f+2, 4) == Tk(16*f+3, 4) == 9*f+2, range(0, 400))
ok &= check('E family: S(4w) ~ Adj(32w): T^5(32w)=w, T^5(32w+1)=27w+2 (w odd)',
            lambda w: Tk(32*w, 5) == w and Tk(32*w+1, 5) == 27*w+2, range(1, 400, 2))
ok &= check('adj_iff form: Adj(3x+1) ~ Adj(4x+1)',
            lambda x: Tk(4*x+1, 2) == 3*x+1 and Tk(4*x+2, 2) == 3*x+2)
ok &= check('8x+7 chain (kolpakov): x=F(y), y=x+1: 8x+7 = 8y-1; T^3(8y-1)=27y-1',
            lambda x: Tk(8*(x+1)-1, 3) == 27*(x+1)-1)
ok &= check('K exact: P(3^g w-1)->P(3^(g+2) w-1) is two crest jumps: c=3^g w, then 3c',
            lambda w: all((3**g*w) * 3 * 3 - 1 == 3**(g+2)*w - 1 for g in range(4)))
ok &= check('Q(b) as composite: 9b-1 = 3(3b-1)+2  [L-(b) then L+(3b-1)]',
            lambda b: 3*(3*b-1)+2 == 9*b-1)
for e in range(1, 7):
    ok &= check(f'MulPow e={e}: Adj(4^(e+1) u), u odd: T^(2e+2)(m)=u, T^(2e+3)(m+1)=T(3^e u)',
                lambda u: Tk(4**(e+1)*u, 2*e+2) == u and Tk(4**(e+1)*u+1, 2*e+3) == T(3**e*u), range(1, 400, 2))
    ok &= check(f'L_(e+1), e={e}: Adj(2*4^e s): T^(2e+1)(m)=s, T^(2e+1)(m+1)=3^(e+1)s+2',
                lambda s_: Tk(2*4**e*s_, 2*e+1) == s_ and Tk(2*4**e*s_+1, 2*e+1) == 3**(e+1)*s_+2)
ok &= check('Q(b) append form: T^2(4b-1)=9b-1 (SparsePairSufficientSet: R(B) and R(4B-1))',
            lambda b: Tk(4*b-1, 2) == 9*b-1)
ok &= check('profile214 in tower form (OneFamilyTowerForm): w=12k+1: T^2(10+144k)=9w-1, T(9(10+144k)-1)=27(6w-1)-1',
            lambda k: Tk(10+144*k, 2) == 9*(12*k+1)-1 and T(9*(10+144*k)-1) == 27*(6*(12*k+1)-1)-1, range(0, 400))
ok &= check('anton single_iff: v=48i+41: T^4(9v-1)=T(18i+15), T^4(729v-1)=T(1458i+1245)',
            lambda i: Tk(9*(48*i+41)-1, 4) == T(18*i+15) and Tk(729*(48*i+41)-1, 4) == T(1458*i+1245), range(0, 400))
ok &= check('six mod eight (DreamingOfClouds) = level 2: x=8u-2: T(x)=4u-1, x+1=8u-1',
            lambda u: T(8*u-2) == 4*u-1)
ok &= check('bottom link (erichou) R(b)->R(2b+1), b odd = Adj(2b): T(2b)=b',
            lambda b: T(2*b) == b, range(3, 400, 2))

# --- Part 2: search an adjacency representative for a pair of affine forms ----
class Aff:
    """n(t) = (A t + B), A,B integers, t >= 0."""
    __slots__ = ('A', 'B')
    def __init__(s, A, B): s.A, s.B = A, B
    def key(s): return (s.A, s.B)
    def fwd(s):
        if s.A % 2: return None           # parity not forced
        if s.B % 2 == 0: return Aff(s.A // 2, s.B // 2)
        return Aff(3 * s.A // 2, (3 * s.B + 1) // 2)
    def back(s):
        out = [Aff(2 * s.A, 2 * s.B)]
        A, B = 2 * s.A, 2 * s.B - 1       # (2x-1)/3, needs integrality and oddness for all t
        if A % 3 == 0 and B % 3 == 0 and (A // 3) % 2 == 0 and (B // 3) % 2 == 1:
            out.append(Aff(A // 3, B // 3))
        return out
    def __repr__(s): return f'{s.A}t+{s.B}'

def cloud(a, depth=7):
    seen = {a.key(): (a, '')}
    frontier = [(a, '')]
    for _ in range(depth):
        nxt = []
        for x, w in frontier:
            cand = []
            f = x.fwd()
            if f is not None: cand.append((f, w + 'T'))
            for i, b in enumerate(x.back()): cand.append((b, w + ('D' if i == 0 else 'U')))
            for c, w2 in cand:
                if c.key() not in seen and abs(c.A) < 10**9:
                    seen[c.key()] = (c, w2); nxt.append((c, w2))
        frontier = nxt
    return seen

def adjacency_rep(u, v, depth=7):
    cu, cv = cloud(u, depth), cloud(v, depth)
    res = []
    for (A, B), (x, w) in cu.items():
        for d in (1, -1):
            if (A, B + d) in cv:
                y, w2 = cv[(A, B + d)]
                n = x if d == 1 else y
                res.append((len(w) + len(w2), n, d, w, w2))
    res.sort(key=lambda r: r[0])
    return res[:3]

if __name__ == '__main__':
    pairs = {
        'anton single_iff (18i+15, 1458i+1245)': (Aff(18, 15), Aff(1458, 1245)),
        'erichou profile214 Q(10+144k)=(10+144k, 89+1296k)': (Aff(144, 10), Aff(1296, 89)),
        'matthewhart nine progression (9t+2, 81t+20)': (Aff(9, 2), Aff(81, 20)),
        'anton AllOddExit (8z, 8z+1), z=3s+2': (Aff(24, 16), Aff(24, 17)),
        'anton nineMulAddTwo (z, 9z+2), z=3s+2': (Aff(3, 2), Aff(27, 20)),
        'E forward (w, 27w+2), w=2s+1': (Aff(2, 1), Aff(54, 29)),
    }
    for name, (u, v) in pairs.items():
        r = adjacency_rep(u, v)
        print(name, '->', [(f'Adj({n})', f'dir{d}', wu, wv) for _, n, d, wu, wv in r] or 'no adjacency representative within depth 7')
    print('ALL IDENTITIES OK' if ok else 'SOME IDENTITY FAILED')
