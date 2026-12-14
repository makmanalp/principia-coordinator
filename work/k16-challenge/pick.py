#!/usr/bin/env python3
"""Symbolic reader of the landed selector `Row314CompFiveLocate.pick` (= take46).  Dingus73, stdlib, exact integers.
Written from the Lean text (Row314EnvelopeLocate.locate, Row314CompFiveSelectorChapter{0,1}, Row314CompFiveLocateChapter{0,1},
Row314CompFiveHeaders{0..4}); files are parsed as text, nothing is built or run.
pick(t) is defined for the companion-five caller 2098 + 2304 t.  select(r, m) returns, for the progression t = r + m j (j >= 0),
the exact list of pieces (t0, t1, i, z0, z1): on t = t0 + t1 j the selected node is i with parameter z = z0 + z1 j.
Every piece is checked: header_i(z) = 2098 + 2304 t as affine forms in j."""
import re, os, sys
def parse_tree(s):
    toks = re.findall(r'\.leaf|\.prior|\.two|\.three|\d+', s)
    it = iter(toks)
    def rd():
        t = next(it)
        if t == '.leaf': return ('L', int(next(it)))
        if t == '.prior': return ('P', int(next(it)))
        if t == '.two': return ('2', rd(), rd())
        if t == '.three': return ('3', rd(), rd(), rd())
        raise ValueError(t)
    tr = rd(); assert next(it, None) is None
    return tr
def load(D):
    rd = lambda nm: open(os.path.join(D, nm + '.lean'), encoding='utf8').read()
    hdr = '\n'.join(rd('Row314CompFiveHeaders%d' % i) for i in range(5))
    H = [(int(a), int(s), int(f)) for a, s, f in re.findall(r'^\s*⟨⟨(\d+),(\d+)⟩,(\d+)⟩', hdr, re.M)]
    assert len(H) == 4865
    sel = rd('Row314CompFiveSelectorChapter0') + '\n' + rd('Row314CompFiveSelectorChapter1')
    root = {int(n): (int(a), int(s), int(f)) for n, a, s, f in re.findall(r'def root(\d+) : Claim := ⟨⟨(\d+), ?(\d+)⟩, ?(\d+)⟩', sel)}
    pidx = {int(n): [int(x) for x in re.findall(r'root(\d+)', body)] for n, body in re.findall(r'def prior(\d+) : Array Claim := (.*)', sel)}
    prior = {n: [root[x] for x in v] for n, v in pidx.items()}
    tree = {int(n): parse_tree(body) for n, body in re.findall(r'def tree(\d+) : Tree := (.*)', sel)}
    loc = rd('Row314CompFiveLocateChapter0') + '\n' + rd('Row314CompFiveLocateChapter1')
    choice = {int(n): [int(x) for x in re.findall(r'take(\d+)', body)] for n, body in re.findall(r'def choices(\d+) : Directory := (.*)', loc)}
    assert set(root) == set(prior) == set(tree) == set(choice) == set(range(47)), (len(root), len(prior), len(tree), len(choice))
    for n in range(47): assert pidx[n] == choice[n] and all(c < n for c in choice[n])   # prior claim k is root of take_k
    return H, root, prior, tree, choice
def rebase(d, n):
    """offset, stride of Row224HeightThreeDAG (natural-number arithmetic), with the Rebases check"""
    off, st = (n[0] - d[0]) // d[1] if n[0] >= d[0] else 0, n[1] // d[1]
    assert d[0] + d[1] * off == n[0] and d[1] * st == n[1], ('Rebases fails', d, n)
    return off, st
def select(S, N, r, m, t=None):
    """u = r + m j runs through take_N; t = (t0, t1) is the caller-side progression carried along. Yields (t0,t1,i,z0,z1)."""
    H, root, prior, tree, choice = S
    if t is None: t = (r, m)
    yield from walk(S, N, tree[N], root[N], r, m, t)
def walk(S, N, tr, n, r, m, t):
    H, root, prior, tree, choice = S
    if tr[0] == 'L':
        d = H[tr[1]]; off, st = rebase(d, n)
        yield (t[0], t[1], tr[1], off + st * r, st * m)
    elif tr[0] == 'P':
        d = prior[N][tr[1]]; off, st = rebase(d, n)
        yield from select(S, choice[N][tr[1]], off + st * r, st * m, t)
    else:
        p = int(tr[0])
        if m % p == 0: subs = [(r, m, t)]
        else: subs = [(r + m * k, m * p, (t[0] + t[1] * k, t[1] * p)) for k in range(p)]
        for r2, m2, t2 in subs:
            k = r2 % p
            yield from walk(S, N, tr[1 + k], (n[0] + n[1] * k, n[1] * p, n[2]), r2 // p, m2 // p, t2)
def pick(S, r, m):
    out = []
    for t0, t1, i, z0, z1 in select(S, 46, r, m):
        a, s, f = S[0][i]
        assert (a + s * z0, s * z1) == (2098 + 2304 * t0, 2304 * t1), 'pick_spec address fails'
        out.append((t0, t1, i, z0, z1))
    return out
if __name__ == '__main__':
    S = load(sys.argv[1]); r, m = int(sys.argv[2]), int(sys.argv[3])
    assert S[1][46][:2] == (2098, 2304)
    for t0, t1, i, z0, z1 in sorted(pick(S, r, m)):
        print('t = %d + %d j : node %d, z = %d + %d j, header %d + %d z, fee %d' % (t0, t1, i, z0, z1, S[0][i][0], S[0][i][1], S[0][i][2]))
