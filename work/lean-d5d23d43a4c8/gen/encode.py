#!/usr/bin/env python3
"""Encode grammar json + rows into michaelcole's OneFamilyEvenCoverCore format, replay it with an exact model
of the Lean functions, and write the Lean files. usage: encode.py rows.tsv g.json outdir CHUNK"""
import sys, json, os, hashlib
sys.setrecursionlimit(100000)
rows = [(int(a), int(b), w) for a, b, w in (l.split() for l in open(sys.argv[1]))]
G = json.load(open(sys.argv[2]))
out = sys.argv[3]; CHUNK = int(sys.argv[4])
os.makedirs(out, exist_ok=True)
rules = {int(k): tuple(v) for k, v in G['rules'].items()}
laws = {int(k): tuple(v) for k, v in G['laws'].items()}
words = {k: v for k, v in G['words'].items()}
nr = len(rules)
assert sorted(rules) == list(range(9, 9 + nr)) and 9 + nr <= 1024
K = 196609

# ---------- data ----------
grammar = 0
for i, (l, r) in rules.items():
    assert l < i and r < i and l < 1024 and r < 1024
    grammar |= (l | (r << 10)) << (20 * (i - 9))
nent = 9 + nr
table = [0] * ((nent + 31) // 32)
for i in range(9, nent):
    f = laws[i]
    assert all(0 <= x < 2 ** 32 for x in f)
    for j, x in enumerate(f):
        table[i // 32] |= x << (192 * (i % 32) + 32 * j)
# word stream with suffix sharing
stream = []
addr = {}
for w in sorted(set(words), key=lambda w: -len(words[w])):
    s = tuple(words[w])
    if s in addr:
        continue
    L = len(s)
    pos = len(stream)
    room = 2048 - pos % 2048
    if L > room or (L < room and L + 1 > room):
        stream += [0] * room; pos = len(stream); room = 2048
    stream += list(s)
    if L < room:
        stream.append(0)
    for i in range(L):
        addr.setdefault(s[i:], pos + i)
assert len(stream) <= 65534, len(stream)
nws = (len(stream) + 2047) // 2048
stream += [0] * (nws * 2048 - len(stream))
wchunks = [sum(stream[c * 2048 + j] << (10 * j) for j in range(2048)) for c in range(nws)]
waddr = {w: addr[tuple(words[w])] for w in words}

# ---------- tree ----------
leaf = {(r, h): w for r, h, w in rows}
def shape(r, h, L):
    if len(L) == 1 and L[0] == (r, h):
        return ('L', r, h)
    assert all(hh > h and hh % h == 0 and rr % h == r for rr, hh in L), (r, h)
    p = 2 if all((hh // h) % 2 == 0 for rr, hh in L) else 3
    assert all((hh // h) % p == 0 for rr, hh in L), (r, h)
    ch = []
    for i in range(p):
        sub = [x for x in L if x[0] % (p * h) == r + h * i]
        assert sub, (r, h, p, i)
        ch.append(shape(r + h * i, p * h, sub))
    return ('S', p, r, h, ch)
root = shape(0, 1, sorted(leaf))
assert root is not None
def nleaves(t):
    return 1 if t[0] == 'L' else sum(nleaves(c) for c in t[4])
def toklist(t):
    if t[0] == 'L':
        return [waddr[leaf[(t[1], t[2])]] + 2]
    return [0 if t[1] == 2 else 1] + [x for c in t[4] for x in toklist(c)]
assert nleaves(root) == len(rows)
# cut into chunks
chunks = []   # (r, h, tokens, leaves)
def cut(t):
    n = nleaves(t)
    if n <= CHUNK or t[0] == 'L':
        r, h = (t[1], t[2]) if t[0] == 'L' else (t[2], t[3])
        chunks.append((r, h, toklist(t), n))
        return ('C', len(chunks) - 1)
    return ('S', t[1], t[2], t[3], [cut(c) for c in t[4]])
skel = cut(root)

# ---------- exact replay of the Lean functions on the packed data ----------
def nth(T, i): return T[i] if i < len(T) else 0
def ent(T, i):
    c = nth(T, i // 32)
    return tuple((c >> (192 * (i % 32) + 32 * j)) % 2 ** 32 for j in range(6))
LET = {1: (2, 0, 1, 0, 0, 0), 2: (1, 0, 2, 0, 0, 0), 3: (2, 1, 3, 2, 0, 0), 4: (3, 2, 2, 1, 0, 0),
       5: (288, 10, 2592, 89, 288, 10), 6: (2592, 89, 288, 10, 288, 10), 7: (2, 1, 8, 5, 0, 0), 8: (8, 5, 2, 1, 0, 0)}
def letter(i): return LET.get(i, (0,) * 6)
def look(T, n, i):
    if not (9 <= i): return letter(i)
    if i + 1 <= n: return ent(T, i)
    return (0,) * 6
def nmod(a, m): return a if m == 0 else a % m
def ndiv(a, m): return 0 if m == 0 else a // m
def app(x, a, s):
    m, d, M, D, p, q = x
    if nmod(a, m) == d and nmod(s, m) == 0:
        return (M * ndiv(a, m) + D, M * ndiv(s, m), q + p * ndiv(a, m), p * ndiv(s, m))
    return None
def goodAt(g, T, i):
    e = ent(T, i)
    y = app(look(T, i, (g >> (20 * (i - 9))) % 1024), e[1], e[0])
    if y is None: return False
    z = app(look(T, i, (g >> (20 * (i - 9) + 10)) % 1024), y[0], y[1])
    if z is None: return False
    return e[2] == z[1] and e[3] == z[0] and y[2] <= e[5] and z[2] <= e[5] and y[3] <= e[4] and z[3] <= e[4]
assert all(goodAt(grammar, table, i) for i in range(9, 9 + nr))
def word(T, n, f, w, a, s, A, B):
    while True:
        if f == 0: return None
        f -= 1
        if w % 1024 == 0: return (a, s, A, B)
        y = app(look(T, n, w % 1024), a, s)
        if y is None: return None
        a, s, A, B, w = y[0], y[1], max(A, y[2]), max(B, y[3]), w // 1024
def leafOK(T, n, ws, off, r, h):
    y = word(T, n, 64, (nth(ws, off // 2048) >> (10 * (off % 2048))) % 2 ** 320, 4 * r + 3, 4 * h, 0, 0)
    if y is None: return False
    return 0 < y[0] < 4 * r + 3 and y[1] <= 4 * h and y[2] < K * (4 * r + 3) and y[3] <= K * 4 * h
def tree(T, n, ws, f, st, r, h):
    if f == 0 or not st: return None
    t, rest = st[0], st[1:]
    if t == 0:
        s1 = tree(T, n, ws, f - 1, rest, r, 2 * h)
        return None if s1 is None else tree(T, n, ws, f - 1, s1, r + h, 2 * h)
    if t == 1:
        s1 = tree(T, n, ws, f - 1, rest, r, 3 * h)
        if s1 is None: return None
        s2 = tree(T, n, ws, f - 1, s1, r + h, 3 * h)
        return None if s2 is None else tree(T, n, ws, f - 1, s2, r + 2 * h, 3 * h)
    return rest if leafOK(T, n, ws, t - 2, r, h) else None
def pack16(tks):
    tks = list(tks)
    return [sum(x << (16 * j) for j, x in enumerate(tks[c:c + 4096])) for c in range(0, len(tks), 4096)]
def toks(cs):
    o = []
    for c in cs:
        o += [(c >> (16 * j)) % 65536 for j in range(4096)]
    return o
from collections import deque
for (r, h, tk, n) in chunks:
    assert max(tk) < 65536
    st = toks(pack16(tk))
    # iterative-friendly: tree on a list copy (python slicing is O(n^2) for big lists; use small chunks)
    res = tree(table, 9 + nr, wchunks, 64, st[:len(tk)], r, h)
    assert res is not None, (r, h)
print('rules', nr, 'stream', len(stream), 'wchunks', nws, 'chunks', len(chunks),
      'sizes', sorted(c[3] for c in chunks)[-5:], 'tokens', sum(len(c[2]) for c in chunks))
json.dump({'grammar': hex(grammar), 'table': [hex(x) for x in table], 'nr': nr,
           'wchunks': [hex(x) for x in wchunks], 'chunks': [(r, h, [hex(x) for x in pack16(tk)], n) for r, h, tk, n in chunks],
           'skel': skel}, open(os.path.join(out, 'enc.json'), 'w'))
