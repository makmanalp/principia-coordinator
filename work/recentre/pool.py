#!/usr/bin/env python3
"""Our 4,023 transported helpers (n-5527af8e25, e = 2, footmatch replayed) restricted to line nine.
Re-uses our own replay (work/shield-rays/replay.py) and the second-level footmatch of work/neighbour-rays/labels.py.
Stdlib, exact.  Usage: python3 -I pool.py LEAN_DIR POOL.b64 > transported_l9.tsv
Columns: X Y tagc tag(json) cat_a cat_s   (helper f = X + Y m on line nine B = A9 + S9 m)."""
import sys, os, re, io, json, lzma, base64, contextlib
here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(here, '..', 'shield-rays'))
D, POOL = sys.argv[1], sys.argv[2]
argv = sys.argv; sys.argv = [argv[0], D, POOL]
with contextlib.redirect_stdout(io.StringIO()): import replay as rp
sys.argv = argv
from fractions import Fraction as Fr
B0, B1 = rp.B0, rp.B1
e = 2; bp, sp = B0 + 2**30 * 3**8 * e, B1
A9, S9 = 83382330748690, 190210142896128
assert A9 == bp + 2 * sp and S9 == 9 * sp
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
def second(f, tag):
    if tag[0] == 'P':
        b, i, k, j = tag[1:]
        r = index(f, rp.cheap[b][i])
        if r is None: return False
        c = paired[('of' + b[4:], b)]; src = (c[0] + c[1] * r[0], c[1] * r[1])
    elif tag[0] == 'F':
        k, j = tag[1:]
        r = index(f, (82 + 288 * 127, 288 * 288))
        if r is None: return False
        src = (82 + 288 * 226 + 288 * 512 * r[0], 288 * 512 * r[1])
    else: return True
    return footmatch(src, k, j)
t, m, cols = json.loads(lzma.decompress(base64.b64decode(open(POOL).read())))
n = 0
for (a, s, tg, cat), tag in zip(rp.pool, cols[3]):
    if not rp.first_fail(a, s, tg, cat, bp, sp).startswith('ok'): continue
    lam = Fr(s, B1); f = (int(a + lam * (bp - B0)), int(lam * sp))
    if not second(f, tag): continue
    X, Y = f[0] + 2 * f[1], 9 * f[1]
    assert Fr(X) == a + lam * (A9 - B0) and Fr(Y) == lam * S9
    print(X, Y, tg, json.dumps(tag, separators=(',', ':')), cat[0], cat[1], sep='\t'); n += 1
sys.stderr.write('helpers %d\n' % n)
