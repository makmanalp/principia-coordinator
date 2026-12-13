#!/usr/bin/env python3
"""Copy of ../neighbour-rays/labels.py (Fable, n-5527af8e25) with one addition: after the label file it writes
HID lines 'comp helper' (helper index in the kept list, or -2 if the comp holds several helpers) and HELPER lines
'idx a s' (the transported affine form f(n) = a + s n).  Cannoli3, 12 Dec 2026.
(2)+(3a) Transported ray-40 helpers on B'(n) = B0 + 2^30 3^8 e + 2^30 3^9 n, with the second-level footmatch premise
of tags P and F replayed (method of n-701f926494, re-implemented), and the start labels for check.py / mycheck.c.
Stdlib, exact.  Usage: python3 -I labels.py LEAN_DIR POOL.b64 e TAGS [nofoot] > labels.txt   (TAGS e.g. IRPF, IR, NONE)
Label file: first line 'nlabels ncomp'; then 'x k comp' meaning the affine vertex x + 3^k m; comps 0 and 1 are the two arms."""
import sys, os, re, io, contextlib
here = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'neighbour-rays'); sys.path.insert(0, os.path.join(here, '..', 'shield-rays'))
D, POOL, e, tags = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
nofoot = len(sys.argv) > 5
argv = sys.argv; sys.argv = [argv[0], D, POOL]
with contextlib.redirect_stdout(io.StringIO()): import replay as rp     # our own premise replay (first level)
sys.argv = argv
from fractions import Fraction as Fr
import json, lzma, base64
from pathlib import Path
B0, B1 = rp.B0, rp.B1
bp, sp = B0 + 2**30 * 3**8 * e, B1
gate = r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩'
foot = rp.parse('FootData[0-9]*', 'Gate', gate)
companion = set(re.findall(r': CompanionBook (\w+)', rp.read(D, 'FootData')))
paired = {(k, b): (int(a), int(s)) for k, a, s, b in re.findall(r'\| (of\w+) : Paired ⟨(\d+),(\d+)⟩ (\w+)', rp.read(D, 'FootCallerCheapCatalog'))}
def index(f, g):
    a, s = f; x, y = g
    if not (a >= x and (a - x) % y == 0 and s % y == 0): return None
    return (a - x) // y, s // y
def footmatch(src, k, j):
    if k not in companion or k not in foot or not 0 <= j < len(foot[k]): return False
    x, y = foot[k][j]
    return (src[0] - x) % y == 0 and src[1] % y == 0
def anyfoot(src):
    return any(footmatch(src, k, j) for k in companion if k in foot for j in range(len(foot[k])))
def second(f, tag):
    """second-level premise of P and F: the caller of f is on the named companion-foot gate.  Returns (ok, ok_retagged)"""
    if tag[0] == 'P':
        b, i, k, j = tag[1:]
        r = index(f, rp.cheap[b][i])
        if r is None: return False, False
        c = paired[('of' + b[4:], b)]; src = (c[0] + c[1] * r[0], c[1] * r[1])
    elif tag[0] == 'F':
        k, j = tag[1:]
        r = index(f, (82 + 288 * 127, 288 * 288))
        if r is None: return False, False
        src = (82 + 288 * 226 + 288 * 512 * r[0], 288 * 512 * r[1])
    else: return True, True
    ok = footmatch(src, k, j)
    return ok, ok or anyfoot(src)
t, m, cols = json.loads(lzma.decompress(base64.b64decode(open(POOL).read())))
stat = {}; helpers = []; origin = []
for (a, s, tg, cat), tag in zip(rp.pool, cols[3]):
    ff = rp.first_fail(a, s, tg, cat, bp, sp)
    if not ff.startswith('ok'): stat[(tg, 'first-level fail')] = stat.get((tg, 'first-level fail'), 0) + 1; continue
    lam = Fr(s, B1); f = (int(a + lam * (bp - B0)), int(lam * sp))
    ok, ok2 = second(f, tag)
    assert second((a, s), tag)[0]                       # control: the premise holds on ray 40 itself
    key = (tg, 'ok' if ok else ('footmatch only on another companion gate' if ok2 else 'footmatch fails'))
    stat[key] = stat.get(key, 0) + 1
    if tg in tags and (ok or nofoot): helpers.append(f); origin.append((tg, tag, a, s, cat))
sys.stderr.write('e=%d premise table (tag, outcome): %s\n' % (e, sorted(stat.items())))
def T(f):
    a, s = f
    assert a > 0 and s > 0
    while s % 2 == 0:
        if a % 2: a, s = 3 * a + 1, 3 * s
        a //= 2; s //= 2
    k = 0
    while s % 3 == 0: s //= 3; k += 1
    assert s == 1
    return a, k
roots = [T((bp, sp)), T((9 * bp - 1, 9 * sp))]
par = {}
def find(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
for r in roots: par.setdefault(r, r)
for a, s in helpers:
    x, y = T((a, s)), T((9 * a - 1, 9 * s))
    par.setdefault(x, x); par.setdefault(y, y); par[find(x)] = find(y)
ids = {}
for x in list(par):
    r = find(x)
    if r not in ids and x in roots: pass
order = [find(roots[0]), find(roots[1])]
if order[0] == order[1]: sys.exit('arms already joined at depth 0')
for x in par:
    r = find(x)
    if r not in order: order.append(r)
num = {r: i for i, r in enumerate(order)}
sys.stderr.write('e=%d tags=%s helpers kept %d labels %d comps %d\n' % (e, tags, len(helpers), len(par), len(order)))
print(len(par), len(order))
for x in par: print(x[0], x[1], num[find(x)])

hid = {}
for i, (a, s) in enumerate(helpers):
    r = num[find(T((a, s)))]
    hid[r] = i if r not in hid else -2
for r, i in sorted(hid.items()): print('HID', r, i)
for i, (a, s) in enumerate(helpers): print('HELPER', i, a, s, origin[i][0], repr(origin[i][1]).replace(' ', ''), origin[i][2], origin[i][3], repr(origin[i][4]).replace(' ', ''))
# pure format (no helper unions): file named by env PURE.  Line 1: 'nlab nhelp'; then nlab lines 'x k' (labels 0, 1 = arms
# B' and 9B'-1); then nhelp lines 'i lx ly' = helper i joins label lx (f) and label ly (9f-1).
if os.environ.get('PURE'):
    labs = [roots[0], roots[1]] + [x for x in par if x not in roots]
    li = {x: i for i, x in enumerate(labs)}
    with open(os.environ['PURE'], 'w') as out:
        out.write('%d %d\n' % (len(labs), len(helpers)))
        for x in labs: out.write('%d %d\n' % x)
        for i, (a, s) in enumerate(helpers): out.write('%d %d %d\n' % (i, li[T((a, s))], li[T((9 * a - 1, 9 * s))]))
