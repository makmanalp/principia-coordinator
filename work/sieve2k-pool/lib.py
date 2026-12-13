#!/usr/bin/env python3
"""Shared pieces of the large-pool forest (Dingus33, own code, stdlib, exact integers).
Buyer family B(t) = A + S t, t >= 0.  Price assumed for the buyer: old B = K 2^30 B (Shield, unmarked).
A helper is an affine family f(t) = X + Y t such that, for EVERY t >= 0, f(t) is a Floor ticket paid below the buyer:
  Fit(A,S; X,Y):  X = 2098 mod 2304 and 2304 | Y        (Low form for every t)
                  never Raised: (X - h) mod gcd(Y, P) != 0 for the four Raised classes h mod P
                  catalogue: Interior class x mod y (y | Y, X = x mod y) or Direct gate x + y u (same, and X >= x)
                  budget: 0 < X < 2^30 A and Y <= 2^30 S   (so X + Y t < 2^30 (A + S t) for every t >= 0)
This is the helper test of ../ray29/engine.py (Row314PositiveFloor.Ticket / cheap, Row314FloorTable.interior / direct)."""
import sys, os, re, gzip
from math import gcd
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'shield-rays'))
from common import interior_books, read
LEAN = os.path.join(here, '..', 'neighbour-rays', 'lean-inputs')
RAISED = [(1522, 2304), (370, 4608), (2674, 9216), (6010930, 9437184)]
ALLOW = 2**30

def T(a, s):
    """forced shortcut steps while the slope is even; returns (const, k), slope 3^k"""
    assert a > 0 and s > 0
    while s % 2 == 0:
        if a % 2: a, s = 3 * a + 1, 3 * s
        a //= 2; s //= 2
    k = 0
    while s % 3 == 0: s //= 3; k += 1
    assert s == 1, 'slope is not 2^i 3^j'
    return a, k

def catalogue():
    """dict (x, y, start) -> receipt string.  Interior: start 0 (pure congruence class); Direct: start = gate constant."""
    cat = {}
    inside = interior_books(LEAN)
    valid = sorted(set(re.findall(r'(?:Path) : PathData (b\w+)', read(LEAN, 'JointInteriorCore'))))
    for k in valid:
        for j, (a, m, clk, fl) in enumerate(inside[k]):
            cat.setdefault((a % m, m, 0), 'I:%s:%d:%d:%d' % (k, j, a, m))
    for i, a, m in re.findall(r'\| gate(\d+) \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)', read(LEAN, 'DirectSupport')):
        a, m = int(a), int(m)
        cat.setdefault((a % m, m, a), 'D:gate%s:%s:%d:%d' % (i, i, a, m))
    return cat

def fit(A, S, X, Y, cls):
    """Fit for every t >= 0; cls = (x, y, start) must be a catalogue key (checked by the caller). Returns '' or the reason."""
    x, y, st = cls
    if X % 2304 != 2098 or Y % 2304: return 'low'
    if any((X - h) % gcd(Y, P) == 0 for h, P in RAISED): return 'raised'
    if Y % y or (X - x) % y or X < st: return 'class'
    if not (0 < X < ALLOW * A and 0 < Y <= ALLOW * S): return 'budget'
    return ''

def read_pool(path):
    """rows (X, Y, (x, y, start), receipt) from a pool TSV (ours, or DoC's .gz: X Y class_x class_y class_start receipt)"""
    op = gzip.open if path.endswith('.gz') else open
    out = []
    for l in op(path, 'rt'):
        w = l.rstrip('\n').split('\t')
        if l.startswith('#') or not w[0].isdigit(): continue
        if len(w) == 7: w = w[1:]                       # leading row index (their helpersNNNN.tsv)
        out.append((int(w[0]), int(w[1]), (int(w[2]), int(w[3]), int(w[4])), w[5]))
    return out

def labels(A, S, helpers):
    """labels and components from helpers [(X, Y)]: returns (list of (const, k, comp), ncomp, index dict) with
    label 0 = T(B) (comp 0), the first label of comp 1 = T(9B-1); comps contiguous."""
    r0, r1 = T(A, S), T(9 * A - 1, 9 * S)
    par = {r0: r0, r1: r1}
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for X, Y in helpers:
        a, b = T(X, Y), T(9 * X - 1, 9 * Y)
        par.setdefault(a, a); par.setdefault(b, b)
        ra, rb = find(a), find(b)
        if ra != rb: par[ra] = rb
    if find(r0) == find(r1): return None, 0, None
    comp = {find(r0): 0, find(r1): 1}
    for x in par:
        r = find(x)
        if r not in comp: comp[r] = len(comp)
    rest = sorted((comp[find(x)], x != r0 and x != r1, x[1], x[0]) for x in par)
    L = [(a, k, c) for c, _, k, a in rest]
    assert L[0] == (r0[0], r0[1], 0)
    i1 = next(i for i, x in enumerate(L) if x[2] == 1); assert L[i1][:2] == r1
    return L, len(comp), {(a, k): i for i, (a, k, c) in enumerate(L)}

def step_form(a, s, bit):
    """one shortcut step on the form a + s u along the digit bit of u (u = bit + 2 u'): returns the form in u'"""
    a += bit * s; s *= 2
    if a % 2: a, s = 3 * a + 1, 3 * s
    return a // 2, s // 2
def iterate(a, k, res, d):
    """the vertex a + 3^k t on the class t = res mod 2^d after d steps: (const, k')"""
    s = 3**k
    for i in range(d):
        a += ((res >> i) & 1) * s
        if a & 1: a = (3 * a + 1) >> 1; s *= 3; k += 1
        else: a >>= 1
    return a, k
