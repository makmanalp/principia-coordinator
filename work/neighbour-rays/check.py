#!/usr/bin/env python3
"""Stdlib reference merge checker (own implementation of the method stated in n-701f926494).
Vertices are affine x + 3^k m in the class parameter m.  At a node: if the two arms (comps 0, 1) are joined, the class is
certified.  Otherwise split m = bit + 2m', take one forced shortcut step at every vertex, and join vertices that coincide.
Usage: python3 -I check.py LIMIT [CLASSES] < labels.txt     CLASSES: lines 'residue bits' = restrict to n = residue mod 2^bits
Prints: leaves, certified mass (in units 2^-LIMIT), open nodes at LIMIT, visited nodes, histogram depth:leaves."""
import sys
limit = int(sys.argv[1])
trie = None
if len(sys.argv) > 2:
    trie = {}
    for line in open(sys.argv[2]):
        if line.startswith('#') or not line.strip(): continue
        r, b = map(int, line.split()[:2]); node = trie
        for i in range(b):
            if node.get('full'): break
            node = node.setdefault((r >> i) & 1, {})
        else: node.clear(); node['full'] = True
it = iter(sys.stdin.read().split()); n, nc = int(next(it)), int(next(it))
labs = [(int(next(it)), int(next(it)), int(next(it))) for _ in range(n)]
pw = [3**i for i in range(400)]
stat = dict(leaves=0, mass=0, open=0, nodes=0); hist = {}
sys.setrecursionlimit(10000)
def visit(d, labs, lo, hi, node):
    stat['nodes'] += 1
    if lo == hi:
        stat['leaves'] += 1; stat['mass'] += 1 << (limit - d); hist[d] = hist.get(d, 0) + 1; return
    if d == limit: stat['open'] += 1; return
    for bit in (0, 1):
        sub = node
        if node is not None and not node.get('full'):
            if bit not in node: continue
            sub = node[bit]
        par = {}
        def find(x):
            while par.get(x, x) != x: x = par[x]
            return x
        seen = {}
        for x, k, c in labs:
            if bit: x += pw[k]
            if x & 1: x = (3 * x + 1) >> 1; k += 1
            else: x >>= 1
            o = seen.get((x, k))
            if o is None: seen[(x, k)] = c
            elif o != c:
                a, b = find(o), find(c)
                if a != b: par[a] = b
        nxt = [(x, k, find(c)) for (x, k), c in seen.items()]
        visit(d + 1, nxt, find(lo), find(hi), sub)
visit(0, labs, 0, 1, trie)
print('leaves %d mass %d/%d open %d nodes %d hist %s' % (stat['leaves'], stat['mass'], 1 << limit, stat['open'], stat['nodes'],
      ' '.join('%d:%d' % kv for kv in sorted(hist.items()))))
