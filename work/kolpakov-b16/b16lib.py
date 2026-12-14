"""Independent reader of the landed Lean text (stdlib only). Dingus80, 14 Dec 2026.
Objects, by Lean name:
  Row314CompFiveHeaders{0..4}.h*, Row314CompFiveHeaders.headerCore/header   -> header()
  Row314CompFivePackets{0..13}.raw*/chunk*, Row314EnvelopePacked.decode/materialize -> nodes()
  Row314AffineTerminals.Terminal (book.get = the materialized node list)    -> terminals()
  Row314CompFiveSelectorChapter{0,1}.root*/prior*/tree*, Row314CompFiveLocateChapter{0,1}.choices*/take*,
  Row314EnvelopeLocate.locate, Row314CompFiveLocate.pick = take46            -> Selector
Every decoded node is re-checked against the Lean `Valid` walk conditions (connects, Rebases, 2^clocks | slope).
"""
import re, os, sys
from math import gcd
HERE = os.path.dirname(os.path.abspath(__file__))
PATHS = dict(l.split() for l in open(os.path.join(HERE, 'lean_paths.txt')))
def src(stem): return open(PATHS[stem], encoding='utf8').read()

def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def endpoint(f, j):
    c, s = f; k = 0
    for _ in range(j):
        if c % 2: k += 1
        c = T(c)
    return (c, 3 ** k * (s // 2 ** j))
def upper(f): return (9 * f[0] - 1, 9 * f[1])
def value(f, u): return f[0] + f[1] * u

_hdr = None
def header():
    """list of 4865 claims ((c,s),fee), following headerCore's if-tree literally."""
    global _hdr
    if _hdr is not None: return _hdr
    blocks = {}
    for k in range(5):
        t = src('Row314CompFiveHeaders%d' % k)
        for m in re.finditer(r'def h(\d+) \(i : ℕ\) : Option Claim := \(#\[(.*?)\] : Array Claim\)\[i\]\?', t, re.S):
            blocks[int(m.group(1))] = [((int(a), int(b)), int(c)) for a, b, c in
                                       re.findall(r'⟨⟨(\d+),\s*(\d+)⟩,\s*(\d+)⟩', m.group(2))]
    t = src('Row314CompFiveHeaders')
    core = re.search(r'def headerCore \(i : ℕ\) : Option Claim :=\s*(.*?)\n\s*\ndef header', t, re.S).group(1)
    toks = re.findall(r'\(|\)|if|then|else|i<\d+|h\d+ \(i%\d+\)', core)
    pos = [0]
    def parse():
        tk = toks[pos[0]]
        if tk == '(':
            pos[0] += 1; e = parse(); assert toks[pos[0]] == ')'; pos[0] += 1; return e
        if tk == 'if':
            n = int(toks[pos[0] + 1][2:]); assert toks[pos[0] + 2] == 'then'; pos[0] += 3
            a = parse(); assert toks[pos[0]] == 'else'; pos[0] += 1; b = parse(); return ('if', n, a, b)
        m = re.match(r'h(\d+) \(i%(\d+)\)', tk); pos[0] += 1
        return ('h', int(m.group(1)), int(m.group(2)))
    tree = parse(); assert pos[0] == len(toks)
    assert re.search(r'def header \(i : ℕ\) : Option Claim := if i < 4865 then headerCore i else none', t)
    def ev(e, i):
        while e[0] == 'if': e = e[2] if i < e[1] else e[3]
        b = blocks[e[1]]; j = i % e[2]
        return b[j] if j < len(b) else None
    _hdr = [ev(tree, i) for i in range(4865)]
    assert all(h is not None for h in _hdr)
    return _hdr

def inverse(k, bits, f):
    while k:
        c, s = f
        f = (2 * c, 2 * s) if bits % 2 == 0 else ((2 * c - 1) // 3, (2 * s) // 3)
        k -= 1; bits //= 2
    return f

_nodes = None
def nodes():
    """list of 4865 nodes: dict(claim, clock, deps, edges=[(form, clocks, back, prior)])."""
    global _nodes
    if _nodes is not None: return _nodes
    H = header(); out = [None] * 4865
    for k in range(14):
        t = src('Row314CompFivePackets%d' % k)
        raws = {int(m.group(1)): m.group(2) for m in re.finditer(r'def raw(\d+) : List Packet := \[(.*?)\]\s*\n\s*\ndef chunk', t, re.S)}
        for m in re.finditer(r'def chunk(\d+) : List Node := materialize header (\d+) raw(\d+)', t):
            assert m.group(1) == m.group(3)
            i = int(m.group(2))
            for a, b, c in re.findall(r'⟨(\d+),\[([\d,\s]*)\],\[([\d,\s]*)\]⟩', raws[int(m.group(1))]):
                clock = int(a); deps = [int(x) for x in b.replace(' ', '').split(',') if x]
                words = [int(x) for x in c.replace(' ', '').split(',') if x]
                n = H[i]; base = 2 * (len(deps) + 1)
                v = endpoint(n[0], clock); edges = []
                assert n[0][0] > 0 and n[0][1] % 2 ** clock == 0
                for w in words:
                    bits, tag = divmod(w, base)
                    j = bits.bit_length() - 1 if bits else 0
                    s = inverse(j, bits, v); back = tag % 2 == 1
                    g = ((s[0] + 1) // 9, s[1] // 9) if back else s
                    prior = None if tag // 2 == 0 else tag // 2 - 1
                    entry = endpoint(upper(g) if back else g, j)
                    assert entry == v, ('connects', i)                 # Lean: connects
                    assert g[0] > 0 and g[1] % 2 ** j == 0, ('ValidEdge', i)
                    v = endpoint(g if back else upper(g), j)
                    edges.append((g, j, back, prior))
                assert v == endpoint(upper(n[0]), clock), ('walk end', i)
                assert all(d < i for d in deps)
                assert out[i] is None
                out[i] = dict(claim=n, clock=clock, deps=deps, edges=edges); i += 1
    assert all(o is not None for o in out)
    _nodes = out
    return out

_term = None
def terminals():
    """T[i] = sorted set of (C, S, root_node, root_edge): Terminal book header i u c  <=>  c = C + S*u for one of them."""
    global _term
    if _term is not None: return _term
    H = header(); N = nodes(); Tm = []
    for i, n in enumerate(N):
        acc = set(); fee, f = n['claim'][1], n['claim'][0]
        claims = [H[j] for j in n['deps']]          # filterMap header (all deps < 4865)
        for ei, (g, j, back, prior) in enumerate(n['edges']):
            if prior is None:
                # Lean Cost, bare edge
                assert g[0] % 576 == 82 and g[1] % 576 == 0 and g[0] <= fee * f[0] and g[1] <= fee * f[1], ('Cost', i)
                acc.add((g[0], g[1], i, ei))
            else:
                d = claims[prior]; (dc, ds), dfee = d
                off = (g[0] - dc) // ds; st = g[1] // ds
                assert g[0] >= dc and dc + ds * off == g[0] and ds * st == g[1], ('Rebases', i)
                assert dfee * g[0] <= fee * f[0] and dfee * g[1] <= fee * f[1], ('Cost via', i)
                for jdep in n['deps']:
                    if H[jdep] == d:
                        for (C, S, rn, re_) in Tm[jdep]:
                            acc.add((C + S * off, S * st, rn, re_))
        Tm.append(sorted(acc))
    _term = Tm
    return Tm

class Selector:
    def __init__(self):
        self.root, self.prior, self.tree, self.choice = {}, {}, {}, {}
        for ch in (0, 1):
            t = src('Row314CompFiveSelectorChapter%d' % ch)
            for m in re.finditer(r'def root(\d+) : Claim := ⟨⟨(\d+), (\d+)⟩, (\d+)⟩', t):
                self.root[int(m.group(1))] = ((int(m.group(2)), int(m.group(3))), int(m.group(4)))
            for m in re.finditer(r'private def prior(\d+) : Array Claim := (.*)', t):
                self.prior[int(m.group(1))] = [int(x) for x in re.findall(r'push root(\d+)', m.group(2))]
            for m in re.finditer(r'private def tree(\d+) : Tree := (.*)', t):
                self.tree[int(m.group(1))] = self._parse(m.group(2))
            t = src('Row314CompFiveLocateChapter%d' % ch)
            for m in re.finditer(r'private def choices(\d+) : Directory := (.*)\ndef take(\d+) : ℕ → Option Contact :=\s*\n\s*locate Row314CompFiveData.header prior(\d+) choices(\d+) tree(\d+) root(\d+)', t):
                assert len(set(m.group(k) for k in (1, 3, 4, 5, 6, 7))) == 1
                self.choice[int(m.group(1))] = [int(x) for x in re.findall(r'push take(\d+)', m.group(2))]
        assert set(self.root) == set(self.tree) == set(self.prior) == set(self.choice) == set(range(47))
        self.H = header()
    def _parse(self, s):
        toks = re.findall(r'\(|\)|\.leaf|\.prior|\.two|\.three|\d+', s); p = [0]
        def go():
            if toks[p[0]] == '(':
                p[0] += 1; e = go(); assert toks[p[0]] == ')'; p[0] += 1; return e
            k = toks[p[0]]; p[0] += 1
            if k in ('.leaf', '.prior'):
                v = int(toks[p[0]]); p[0] += 1; return (k, v)
            return (k,) + tuple(go() for _ in range(2 if k == '.two' else 3))
        e = go(); assert p[0] == len(toks); return e
    @staticmethod
    def _param(d, n):   # parameter d n u = offset + stride*u, as (off, stride)
        (dc, ds), _ = d; (nc, ns), _ = n
        return ((nc - dc) // ds if nc >= dc else 0, ns // ds)
    # ---- concrete, literal transcription of `locate` ----
    def take(self, k, u):
        return self._loc(k, self.tree[k], self.root[k], u)
    def _loc(self, k, tr, n, u):
        while True:
            if tr[0] == '.leaf':
                d = self.H[tr[1]] if tr[1] < 4865 else None
                if d is None: return None
                o, s = self._param(d, n); return (tr[1], o + s * u)
            if tr[0] == '.prior':
                i = tr[1]
                if i >= len(self.prior[k]) or i >= len(self.choice[k]): return None
                d = self.root[self.prior[k][i]]; o, s = self._param(d, n)
                return self.take(self.choice[k][i], o + s * u)
            m = 2 if tr[0] == '.two' else 3
            r = u % m; (c, s), fee = n
            n = ((c + s * r, s * m), fee); tr = tr[1 + r]; u //= m
    def pick(self, t): return self.take(46, t)
    # ---- symbolic: all charts of take k on u = a + m*w, tracked as t = r + M*w ----
    def charts(self, k=46, r=0, M=1, a=None, m=None):
        if a is None: a, m = r, M
        out = []; self._sym(k, self.tree[k], self.root[k], r, M, a, m, out); return out
    def _sym(self, k, tr, n, r, M, a, m, out):
        if tr[0] == '.leaf':
            o, s = self._param(self.H[tr[1]], n); out.append((r, M, tr[1], o + s * a, s * m)); return
        if tr[0] == '.prior':
            i = tr[1]; d = self.root[self.prior[k][i]]; o, s = self._param(d, n)
            k2 = self.choice[k][i]
            self._sym(k2, self.tree[k2], self.root[k2], r, M, o + s * a, s * m, out); return
        q = 2 if tr[0] == '.two' else 3
        (c, s), fee = n
        if m % q == 0:
            e = a % q
            self._sym(k, tr[1 + e], ((c + s * e, s * q), fee), r, M, a // q, m // q, out)
        else:
            for x in range(q):          # w = x + q*w'
                a2 = a + m * x; e = a2 % q
                self._sym(k, tr[1 + e], ((c + s * e, s * q), fee), r + M * x, M * q, a2 // q, m, out)

def meets(c0, c1, r, M):
    """does c0 + c1*w (w>=0) hit r mod M?  returns (w0, period) or None"""
    g = gcd(c1, M)
    if (r - c0) % g: return None
    if c1 == 0: return (0, 1) if (c0 - r) % M == 0 else None
    Mg = M // g
    w0 = ((r - c0) // g * pow(c1 // g, -1, Mg)) % Mg if Mg > 1 else 0
    return (w0, Mg)
ROW_R, ROW_M = 34893586, 37748736     # B = 82 + 576*(60579 + 65536 j)
assert ROW_R == 82 + 576 * 60579 and ROW_M == 576 * 65536
