#!/usr/bin/env python3
"""Ray 29 helper finder and merge test.  Stdlib, exact integers.  Own code (Dingus29); nothing from notes is executed.
Buyer B(t) = 5004055690642 + 2^24 3^11 t (Row314RepriceLower.DirectImages.ray29).  Price (Lean, Row314UnitContacts.price29):
old(B t) = L*B t, L = K*2^30, for every t.  A helper c is paid below the buyer if it is a Ticket (Row314PositiveFloor.Ticket:
c%2304=2098, not Raised, Floor LowDonors c) with c < 2^30*B(t)  (Row314PositiveFloor.cheap).
Tickets used here: Row314FloorTable.interior (c congruent to a receipt gate of a PathData book modulo its slope, Low form)
and Row314FloorTable.direct (c = Donors gate value at a natural index, Low form).
Vertices: affine forms c + 3^k s in the class parameter s (t = t0 + 2^h s), slope odd after forced shortcut steps.
A helper f links T(f) and T(9f-1).  Arms: T(B), T(9B-1)."""
import sys, os, re
from pathlib import Path
from math import gcd
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'shield-rays'))
from common import interior_books, read, v as val
LEAN = os.path.join(here, '..', 'neighbour-rays', 'lean-inputs')
B0, B1 = 5004055690642, 2**24 * 3**11
RAISED = [(1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184)]
POW3 = [3**i for i in range(200)]

def T(a, s):
    """forced shortcut steps until the slope is odd; returns (const, k) with slope 3^k, and the number of steps"""
    assert a > 0 and s > 0
    n = 0
    while s % 2 == 0:
        if a % 2: a, s = 3 * a + 1, 3 * s
        a //= 2; s //= 2; n += 1
    k = val(s, 3); assert s == 3**k
    return a, k, n
def Tn(a, s, n):
    """exactly n forced steps on the form a + s u (needs 2^n | s); returns (const, slope)"""
    for _ in range(n):
        assert s % 2 == 0
        if a % 2: a, s = 3 * a + 1, 3 * s
        a //= 2; s //= 2
    return a, s

def load_catalog():
    """ticket classes: (kind, name, x, y) meaning c = x mod y (Interior: congruence only; Direct: c = x + y*u, u >= 0)"""
    inside = interior_books(LEAN)
    valid = set(re.findall(r'(?:Path) : PathData (b\w+)', read(LEAN, 'JointInteriorCore')))
    cat = []
    for k in sorted(valid):
        for i, (a, s, clk, fl) in enumerate(inside[k]):
            if s % 2304 == 0 and a % 2304 == 2098: cat.append(('I', '%s[%d]' % (k, i), a % s, s))
    for i, a, s in re.findall(r'\| gate(\d+) \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)', read(LEAN, 'DirectSupport')):
        a, s = int(a), int(s)
        if s % 2304 == 0 and a % 2304 == 2098: cat.append(('R', 'gate%s' % i, a, s))
    return cat

class Finder:
    def __init__(self, kinds='IR'):
        self.cat = [c for c in load_catalog() if c[0] in kinds]
        # tab[side][beta][residue mod 3^beta] = list of (catalog index, xr, a, b, o)
        self.tab = [{}, {}]
        for idx, (kind, name, x, y) in enumerate(self.cat):
            a, b = val(y, 2), val(y, 3); assert y == 2**a * 3**b
            rep = x if x > 0 else x + y
            for side, (c0, s0) in enumerate([(rep, y), (9 * rep - 1, 9 * y)]):
                xr, sl = Tn(c0, s0, a); beta = val(sl, 3); assert sl == 3**beta
                self.tab[side].setdefault(beta, {}).setdefault(xr % sl, []).append((idx, xr, a, rep))
        self.betas = [sorted(self.tab[0]), sorted(self.tab[1])]
        self.amin = min(val(y, 2) for _, _, x, y in self.cat)
        # for the pruning bound: entries (beta, a, b3) with b3 = exponent of 3 in the helper slope d when q = beta
        self.shape = sorted({(beta, a, val(self.cat[idx][3], 3)) for side in (0, 1) for beta, tb in self.tab[side].items()
                             for lst in tb.values() for idx, xr, a, rep in lst})
    def bound(self, Dmax, kmax):
        """M[q] = largest back-depth i at which a node with remaining 3-exponent <= q can still give a helper with slope <= Dmax"""
        im = [-1] * (kmax + 1)
        for q in range(kmax + 1):
            best = -1
            for beta, a, b3 in self.shape:
                if beta > q: break
                # d = 2^(i+a) 3^(q-beta+b3) <= Dmax
                rest = Dmax // (2**a * 3**(q - beta + b3))
                if rest >= 1: best = max(best, rest.bit_length() - 1)
            im[q] = best
        M = im[:]
        for q in range(1, kmax + 1): M[q] = max(M[q], M[q - 1])
        return M
    def low(self, f, d):
        if f % 2304 != 2098 or d % 2304: return False
        return all((f - h) % gcd(d, p) != 0 for h, p in RAISED)
    def search(self, c, k, t0, h, imax=None):
        """all helpers f + d s (s >= 0) on the class t = t0 + 2^h s with T(f) = (c,k) or T(9f-1) = (c,k).
        Returns list of (f, d, side, catalog index); side 0: T(f) = vertex, side 1: T(9f-1) = vertex."""
        Dmax = 2**30 * B1 * 2**h; Fmax = 2**30 * (B0 + B1 * t0)
        M = self.bound(Dmax, k)
        if imax is not None: M = [min(x, imax) for x in M]
        tab = self.tab; betas = self.betas; nodes = 0
        bmin = min(betas[0][0], betas[1][0])
        out = []; stack = [(c, 0, k)]
        while stack:
            w, i, q = stack.pop(); nodes += 1
            for side in (0, 1):
                tb = tab[side]
                for beta in betas[side]:
                    if beta > q: break
                    hit = tb[beta].get(w % POW3[beta])
                    if hit:
                        for idx, xr, a, rep in hit:
                            kind, name, x, y = self.cat[idx]
                            u = (w - xr) // POW3[beta]                      # exact
                            if side == 0: f = rep + y * u; d = 2**(i + a) * 3**(q - beta) * (y // 2**a)
                            else:
                                f = rep + y * u; d9 = 2**(i + a) * 3**(q - beta) * (9 * y // 2**a)
                                d = d9 // 9
                            if f <= 0 or f >= Fmax or d > Dmax: continue
                            if kind == 'R' and (f < x or (f - x) % y or d % y): continue
                            if (f - x) % y or d % y: continue
                            if not self.low(f, d): continue
                            out.append((f, d, side, idx))
            if i < M[q]:
                r = w % 3
                if r == 1: stack.append((2 * w, i + 1, q))
                elif r == 2:
                    stack.append((2 * w, i + 1, q))
                    if q >= 1:
                        z = (2 * w - 1) // 3
                        if z % 3: stack.append((z, i + 1, q - 1))
        self.nodes = nodes
        return out
    def check_helper(self, f, d, idx, t0, h):
        """independent re-check of every premise of a helper on the class t0 mod 2^h"""
        kind, name, x, y = self.cat[idx]
        assert f > 0 and d > 0 and f % 9 == 1 and d % 9 == 0
        assert f % 2304 == 2098 and d % 2304 == 0
        for hh, p in RAISED: assert (f - hh) % gcd(d, p) != 0
        assert (f - x) % y == 0 and d % y == 0
        if kind == 'R': assert f >= x
        assert f < 2**30 * (B0 + B1 * t0) and d <= 2**30 * B1 * 2**h
        return True

def arms(t0, h):
    b, s = B0 + B1 * t0, B1 * 2**h
    x = T(b, s); y = T(9 * b - 1, 9 * s)
    return (x[0], x[1]), (y[0], y[1])
def child(vtx, bit):
    c, k = vtx
    c += bit * POW3[k]
    if c & 1: c = 3 * c + 1; k += 1
    return (c >> 1, k)
