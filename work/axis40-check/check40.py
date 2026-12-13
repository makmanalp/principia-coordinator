"""Independent check of anton's common ray-40 export (axis40.zip, ZIP sha256 38869d5c...) with OUR code.

usage: python3 -I check40.py DATA_DIR LEAN_DIR [--no-replay]
  DATA_DIR  the extracted archive (only its data tables are read; nothing in it is run or imported)
  LEAN_DIR  Lean ledger sources (Row314InteriorBooks*, Row314JointInteriorCore, Row314DirectSupport,
            Row314JointCheapData*, Row314FootData*, Row314FootCallerCheapCatalog)

1. price: every helper row X Y permit. The permit is used only as a POINTER into the Lean books (tag, book, index);
   the gate, caller and foot forms are re-read from the Lean text, then our Shield/Low2304 plug-in (principia.affine.pools)
   tests low residue, not Raised, class membership and the 2^30 budget for every z >= 0; P/F also get the caller-on-foot test.
2. labels: our principia.affine.labels.build on the helpers (row order); closed-label set and component partition compared.
3. replay: principia.affine.checks.replay (integer replay, BFS helper paths, sample orbits), tiling (mass exactly 1),
   rd_curve, and the address sha256 recomputed from our own canonical DFS ordering of the leaves.
Own code (Pandoro40). Stdlib + principia.affine only.
"""
import hashlib, json, os, re, sys, time
from collections import Counter

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..')))
from principia.affine.forms import T, iterate                      # noqa: E402
from principia.affine.labels import build                          # noqa: E402
from principia.affine.pools import get_price                       # noqa: E402
from principia.affine import checks                                # noqa: E402

A, S = 5889309568786, 7044820107264
data, lean = sys.argv[1], sys.argv[2]
do_replay = '--no-replay' not in sys.argv
t0 = time.time()


def log(*a):
    print('[%6.1fs]' % (time.time() - t0), *a, flush=True)


def lean_text(pattern):
    names = sorted(n for n in os.listdir(lean) if re.fullmatch(pattern, n))
    assert names, pattern
    return names, ''.join(open(os.path.join(lean, n), encoding='utf8').read() for n in names)


GATE = r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩'


def books(pattern, kind):
    out = {}
    for n in lean_text(pattern)[0]:
        for name, row in re.findall(r'def (\w+) : List ' + kind + r' := \[([^\n]+)', open(os.path.join(lean, n), encoding='utf8').read()):
            assert name not in out, name
            out[name] = [(int(a), int(m)) for a, m in re.findall(GATE, row)]
    return out


interior = books(r'Row314InteriorBooks.*\.lean', 'Receipt')
cheap = books(r'Row314JointCheapData\d*\.lean', 'Gate')
foot = books(r'Row314FootData\d+\.lean', 'Gate')
pathdata = set(re.findall(r'Path : PathData (\w+)', lean_text(r'Row314JointInteriorCore\.lean')[1]))
companion = set(re.findall(r'CompanionBook (\w+)', lean_text(r'Row314FootData\.lean')[1]))
paired = {b: (int(a), int(s)) for a, s, b in re.findall(r'Paired ⟨(\d+),(\d+)⟩ (\w+)', lean_text(r'Row314FootCallerCheapCatalog\.lean')[1])}
direct = {int(j): (int(x), int(y)) for j, x, y in
          re.findall(r'gate(\d+) \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)', lean_text(r'Row314DirectSupport\.lean')[1])}
log('lean books: interior %d (PathData %d), cheap %d, foot %d (companion %d), paired %d, direct %d' % (
    len(interior), len(pathdata), len(cheap), len(foot), len(companion), len(paired), len(direct)))

price = get_price('shield')                       # Low2304: low 2098 mod 2304, not Raised, class, X<2^30 A, Y<=2^30 S


def on_gate(X, Y, g, natural):
    a, m = g
    return (X - a) % m == 0 and Y % m == 0 and (X >= a or not natural)


def on_foot(c0, c1, k, j):
    if k not in companion or k not in foot or not 0 <= j < len(foot[k]):
        return False
    a, m = foot[k][j]
    return (c0 - a) % m == 0 and c1 % m == 0      # Foot is a residue test


permits = json.load(open(os.path.join(data, 'permits.json')))
helpers, fails, tags, gate_disagree = {}, [], Counter(), 0
rows = open(os.path.join(data, 'used_helpers_closed.tsv')).read().split('\n')
order = []
for ln, row in enumerate(rows[1:], start=2):
    if not row.strip():
        continue
    X, Y, pid = map(int, row.split())
    tag, g_claim = permits[pid][0], tuple(permits[pid][1])
    kind = tag[0]
    why = ''
    if kind == 'I':
        name, j = tag[1], tag[2]
        g = interior[name][j] if name in pathdata and name in interior and 0 <= j < len(interior[name]) else None
        cls = (g[0], g[1], 0) if g else None
        if g is None or not on_gate(X, Y, g, False):
            why = 'interior'
    elif kind == 'R':
        g = direct.get(tag[1])
        cls = (g[0], g[1], g[0]) if g else None
        if g is None or not on_gate(X, Y, g, True):
            why = 'direct'
    elif kind in ('P', 'F'):
        if kind == 'P':
            name, i, k, j = tag[1:]
            g = cheap[name][i] if name in cheap and 0 <= i < len(cheap[name]) else None
            f = paired.get(name)
        else:
            k, j = tag[1:]
            g, f = (82 + 288 * 127, 288 * 288), (82 + 288 * 226, 288 * 512)    # Floor: b = parent(127+288t), Foot(parent(226+512t))
        cls = (g[0], g[1], g[0]) if g else None
        if g is None or f is None or not on_gate(X, Y, g, True):
            why = kind + '-gate'
        else:
            q, s = (X - g[0]) // g[1], Y // g[1]
            if not on_foot(f[0] + f[1] * q, f[1] * s, k, j):
                why = kind + '-foot'
    else:
        why, cls, g = 'tag', None, None
    if g is not None and g != g_claim:
        gate_disagree += 1
    if not why:
        why = price.fit(A, S, X, Y, cls)          # '' when accepted
    if why:
        fails.append((ln, X, Y, pid, tag, why))
    assert (X, Y) not in helpers, ('duplicate helper', ln)
    helpers[(X, Y)] = (cls, '%s:%s' % (kind, pid))
    order.append((X, Y))
    tags[kind] += 1
log('helpers %d, tags %s, price/permit failures %d, permit gate != Lean gate: %d' % (len(helpers), dict(tags), len(fails), gate_disagree))
for f in fails[:20]:
    log('  FAIL line %d X=%d Y=%d permit %d %s: %s' % f)
assert not fails, 'price/permit failures'

# 2. labels and components
lab = build(A, S, order)
assert lab is not None, 'arms joined at depth 0'
ours = {(a, k): c for a, k, c in lab.L}


def read_labels(name):
    with open(os.path.join(data, name)) as fh:
        n, c = map(int, fh.readline().split())
        L = [tuple(map(int, l.split())) for l in fh if l.strip()]
    assert len(L) == n
    return L, c


closed, nc_closed = read_labels('labels_closed.txt')
pruned, nc_pruned = read_labels('labels_pruned.txt')
log('our labels %d in %d components; his closed %d / %d comps, pruned %d / %d' % (
    len(lab.L), lab.ncomp, len(closed), nc_closed, len(pruned), nc_pruned))
assert set(ours) == {(a, k) for a, k, c in closed}, 'closed label set differs'
m = {}
for a, k, c in closed:
    assert m.setdefault(c, ours[(a, k)]) == ours[(a, k)], ('component split', a, k)
assert len(set(m.values())) == len(m) == lab.ncomp, 'component partition differs'
assert m[0] == 0 and m[1] == 1, 'arm components'
for a, k, c in pruned:
    assert (a, k) in ours and m[c] == ours[(a, k)], ('pruned label component', a, k)
log('closed labels and component partition identical to ours; pruned labels consistent')

# edges_closed: a spanning forest using every helper once, orientation per kind
pos = {(a, k): i for i, (a, k, c) in enumerate(closed)}
seen_h, heads = set(), 0
for i, row in enumerate(open(os.path.join(data, 'edges_closed.tsv')).read().split('\n')[1:]):
    if not row.strip():
        continue
    slot, kind, p, X, Y = row.split()
    assert int(slot) == i
    if kind == '1':
        heads += 1
        continue
    p, X, Y = int(p), int(X), int(Y)
    u, v = T(X, Y), T(9 * X - 1, 9 * Y)
    want = (u, v) if kind == '2' else (v, u)
    assert (closed[i][:2], closed[p][:2]) == want and p < i and (X, Y) in helpers and (X, Y) not in seen_h, ('edge', i)
    seen_h.add((X, Y))
assert len(seen_h) == len(helpers) and heads == lab.ncomp
log('edges_closed: %d tree edges (every helper once), %d heads' % (len(seen_h), heads))

# 3. witness
leaves, wits, joins, lens, used_lab = [], [], 0, Counter(), set()
W = [(a, k) for a, k, c in pruned]
idx = lab.index
bad_clock = 0
with open(os.path.join(data, 'wit_pruned.txt')) as fh:
    cur = None
    for line in fh:
        w = line.split()
        if w[0] == 'L':
            if cur is not None:
                wits.append(cur)
            leaves.append((int(w[1]), int(w[2])))
            cur = []
        else:
            p, q, t, u, v = map(int, w[1:])
            if t != leaves[-1][1]:
                bad_clock += 1
            cur.append((p, q, t, u, v))
            joins += 1
            used_lab.update((p, q))
    wits.append(cur)
log('witness: %d leaves, %d joins, joins with t != d: %d' % (len(leaves), joins, bad_clock))
assert bad_clock == 0
conv = []
for (r, d), ch in zip(leaves, wits):
    comp = 1
    for p, q, t, u, v in ch:
        assert m[v] == ours[W[q]] == comp and m[u] == ours[W[p]], ('chain component', r, d, p, q)
        assert iterate(*W[p], r, d) == iterate(*W[q], r, d), ('join forms differ', r, d, p, q, iterate(*W[p], r, d), iterate(*W[q], r, d))
        comp = ours[W[p]]
    assert comp == 0, ('chain does not reach the B arm', r, d)
    lens[len(ch)] += 1
    conv.append([(idx[W[p]], idx[W[q]]) for p, q, t, u, v in reversed(ch)])   # our direction: T(B) side -> T(9B-1) side
comps_used = {ours[W[x]] for x in used_lab}
log('longest chain %d; distinct labels in joins %d in %d components' % (max(lens), len(used_lab), len(comps_used)))

print('tiling:', checks.tiling(leaves), flush=True)
rd = checks.rd_curve(leaves)
print('R_d (d, R_d, leaves_d):', ' '.join('%d:%d/%d' % x for x in rd), flush=True)
print('R16..25:', ' '.join(str(x[1]) for x in rd[16:26]), flush=True)


def dfs_key(rd):
    r, d = rd
    return ''.join(str((r >> i) & 1) for i in range(d))           # low bit first, zero child first


canon = sorted(leaves, key=dfs_key)
assert canon == leaves, 'leaf order is not canonical DFS order'
txt = ''.join('%d %d\n' % x for x in canon).encode()
log('address sha256 (our canonical text) %s; his leaves_rd.txt %s' % (
    hashlib.sha256(txt).hexdigest(), checks.sha256_file(os.path.join(data, 'leaves_rd.txt'))))

if do_replay:
    used, st = checks.replay(A, S, helpers, leaves, conv)
    log('integer replay PASSED:', st)
log('done')
