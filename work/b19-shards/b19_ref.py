#!/usr/bin/env python3
"""B19 row 4 shard count: stdlib reference, written from ROW4-SPEC.md only (kolpakov package, read as DATA).

usage: python3 -I b19_ref.py GRID.tsv.gz R K0 K1 [--dump FILE] [--all-masks] [--row 4]
                             [--drop-mask I] [--bump-form J DELTA]

Predicate (spec, restated). Row = fifth line of the table: header (row id 4, depth D=37, forms 14,
issuer flag 1, issuer ports 2); 14 pairs (a_j, e_j) with F_j(t) = a_j + 3^e_j t; a count 6341 and
that many pairs (alpha, m), m a power of two; then ncomp=4, lower=2, upper=3, and the component of
each of the forms 2..13.  Shard r: t = r + 256 k, 0 <= k < 2^29.
  OLD(k): t = alpha mod m for at least one listed pair.
  For the other k: E_j = (T^D F_j(t), T^D F_j(t + 2^D)), T(x) = x/2 (x even), (3x+1)/2 (x odd).
  NEW(k): E_0 == E_1 (issuer equality), or lower and upper are connected in the graph on the
          components whose edges are {comp(i), comp(j)} for forms 2 <= i < j <= 13 with E_i == E_j.
Output line: 1024+r (=256*row+r), 29, #OLD, #NEW for k in [K0, K1).  --dump writes one byte per k:
0 unpaid, 1 old, 2 new.  Everything here is literal big-integer arithmetic; no shortcuts.
"""
import sys, gzip, hashlib

def T(x):
    return (3*x + 1)//2 if x & 1 else x//2

def Tk(x, k):
    for _ in range(k):
        x = T(x)
    return x

def load(path, row=4):
    lines = gzip.open(path, 'rb').read().decode('ascii').split('\n')
    x = [int(v) for v in lines[row].split()]
    rid, depth, nf, flag, nports = x[:5]
    assert rid == row
    forms = [(x[5+2*j], x[6+2*j]) for j in range(nf)]
    p = 5 + 2*nf
    nm = x[p]
    masks = [(x[p+1+2*i], x[p+2+2*i]) for i in range(nm)]
    q = p + 1 + 2*nm
    ncomp, lower, upper = x[q:q+3]
    comp = x[q+3:]
    assert len(comp) == nf - nports and all(0 <= c < ncomp for c in comp)
    assert all(m > 0 and m & (m-1) == 0 and 0 <= a < m for a, m in masks)
    return dict(row=rid, depth=depth, forms=forms, flag=flag, nports=nports, masks=masks,
                ncomp=ncomp, lower=lower, upper=upper, comp=comp)

def is_old(G, t, masks):
    return any((t - a) % m == 0 for a, m in masks)

def is_new(G, t):
    D = G['depth']
    E = [(Tk(a + 3**e*t, D), Tk(a + 3**e*(t + (1 << D)), D)) for a, e in G['forms']]
    if G['flag'] and E[0] == E[1]:
        return True
    np_ = G['nports']; nf = len(E)
    parent = list(range(G['ncomp']))
    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v
    for i in range(np_, nf):
        for j in range(i+1, nf):
            if E[i] == E[j]:
                a, b = find(G['comp'][i-np_]), find(G['comp'][j-np_])
                if a != b:
                    parent[a] = b
    return find(G['lower']) == find(G['upper'])

def main():
    a = sys.argv[1:]
    row = int(a[a.index('--row')+1]) if '--row' in a else 4
    G = load(a[0], row)
    r, k0, k1 = int(a[1]), int(a[2]), int(a[3])
    if '--drop-mask' in a:
        del G['masks'][int(a[a.index('--drop-mask')+1])]
    if '--bump-form' in a:
        i = a.index('--bump-form'); j = int(a[i+1]); d = int(a[i+2])
        G['forms'][j] = (G['forms'][j][0] + d, G['forms'][j][1])
    masks = G['masks']
    if '--all-masks' not in a:
        # a mask can only hit the shard if alpha = r mod min(m,256); the others are skipped
        masks = [(al, m) for al, m in masks if (al - r) % min(m, 256) == 0]
    out = bytearray()
    old = new = 0
    for k in range(k0, k1):
        t = r + 256*k
        if is_old(G, t, masks):
            old += 1; out.append(1)
        elif is_new(G, t):
            new += 1; out.append(2)
        else:
            out.append(0)
    print(256*G['row'] + r, 29, old, new, 'k', k0, k1, 'classes_sha256', hashlib.sha256(bytes(out)).hexdigest())
    if '--dump' in a:
        open(a[a.index('--dump')+1], 'wb').write(bytes(out))

if __name__ == '__main__':
    main()
