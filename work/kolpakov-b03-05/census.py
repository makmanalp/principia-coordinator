"""Occurrences and selected sources on a height-one tile B = R + M*j  (generalises Dingus80's kolpakov-b16/census.py;
the decoder b16lib.py is imported unchanged, only the tile parameter is new).  Pandoro93, stdlib, exact integers.
Usage: python3 -I census.py TILE        TILE in B03 B04 B05 B16   -> TILE.census.json, prints a summary."""
import sys, json, os
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'kolpakov-b16'))
from b16lib import header, nodes, terminals, Selector, meets
TILES = {  # name: (u residue, u modulus)  ->  B = 82 + 576 u
    'B03': (7, 8), 'B04': (11, 16), 'B05': (19, 32), 'B16': (60579, 65536)}
def tile(name):
    a, m = TILES[name]; return 82 + 576 * a, 576 * m
if __name__ == '__main__':
    name = sys.argv[1]; R, M = tile(name)
    H = header(); N = nodes(); Tm = terminals(); S = Selector()
    print('tile %s: B = %d + %d j  (u = %d mod %d), B mod 4608 = %d' % (name, R, M, TILES[name][0], TILES[name][1], R % 4608))
    occ = []
    for i, n in enumerate(N):
        for ei, (g, j, back, prior) in enumerate(n['edges']):
            if prior is None:
                hit = meets(g[0], g[1], R, M)
                if hit: occ.append(dict(node=i, edge=ei, form=g, u=hit))
    print('primitive edges (of 24307) meeting the tile:', len(occ), ' distinct nodes:', len(set(o['node'] for o in occ)))
    ch = S.charts()
    assert sum(Fraction(1, c[1]) for c in ch) == 1
    sel = []; nrec = 0
    for r, M2, i, p0, p1 in ch:
        for (C, Sl, rn, re_) in Tm[i]:
            nrec += 1
            c0, c1 = C + Sl * p0, Sl * p1
            hit = meets(c0, c1, R, M)
            if hit:
                w0, per = hit
                B0, B1 = c0 + c1 * w0, c1 * per
                assert (B0 - R) % M == 0 and B1 % M == 0
                sel.append(dict(node=i, root=(rn, re_), chart=(r, M2), t=(r + M2 * w0, M2 * per),
                                owner=(2098 + 2304 * (r + M2 * w0), 2304 * M2 * per), buyer=(B0, B1),
                                j=((B0 - R) // M, B1 // M), fee=H[i][1]))
    print('Used terminal records over charts: %d ; selected (record, tile) incidences: %d' % (nrec, len(sel)))
    print('distinct selected nodes (issuers):', len(set(s['node'] for s in sel)),
          ' distinct roots:', len(set(tuple(s['root']) for s in sel)),
          ' distinct owner progressions:', len(set(tuple(s['owner']) for s in sel)),
          ' distinct (owner, buyer) pairs:', len(set((tuple(s['owner']), tuple(s['buyer'])) for s in sel)))
    occroots = set((o['node'], o['edge']) for o in occ); selroots = set(tuple(s['root']) for s in sel)
    print('occurrence roots never selected on the tile:', len(occroots - selroots), ' selected roots not occurrences:', len(selroots - occroots))
    json.dump(dict(tile=name, R=R, M=M, occ=occ, sel=sel), open(os.path.join(HERE, name + '.census.json'), 'w'))
