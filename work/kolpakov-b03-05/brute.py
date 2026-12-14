"""Pointwise control of census.py on a tile (Dingus80's kolpakov-b16/brute.py with the tile as a parameter): for many t, run
the literal `locate` (pick t), list every Terminal value at the selected node and parameter, keep those on the tile, and compare
with the prediction from TILE.census.json.  Also: Keep superset pointwise (cats.keep_at) vs the class prediction.
Usage: python3 -I brute.py TILE [T]"""
import sys, os, json, random
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'kolpakov-b16'))
from b16lib import Selector, terminals, header
import cats
name = sys.argv[1]; T = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
C = json.load(open(os.path.join(HERE, name + '.census.json'))); R, M = C['R'], C['M']; sel = C['sel']
S = Selector(); Tm = terminals(); H = header()
bykey = {}
for s in sel: bykey.setdefault(s['t'][1], {}).setdefault(s['t'][0] % s['t'][1], []).append(s)
random.seed(314)
ts = list(range(T)) + [random.randrange(10 ** e) for e in (8, 12, 16, 20) for _ in range(1500)]
for s in random.sample(sel, 300): ts += [s['t'][0] + s['t'][1] * w for w in (0, 1, 2, random.randrange(10 ** 9))]
seen = pred = 0; bad = []; kc = {}; keepbad = 0; keepn = 0
for t in ts:
    i, z = S.pick(t); (c, sl), fee = H[i]; O = 2098 + 2304 * t
    assert c + sl * z == O
    got = sorted(set(Cc + Sl * z for Cc, Sl, _, _ in Tm[i] if (Cc + Sl * z - R) % M == 0))
    hit = [s for p, D in bykey.items() for s in D.get(t % p, ()) if t >= s['t'][0]]
    exp = sorted(set(s['buyer'][0] + s['buyer'][1] * ((t - s['t'][0]) // s['t'][1]) for s in hit))
    seen += len(got); pred += len(exp)
    if got != exp: bad.append((t, got[:3], exp[:3]))
    if got and keepn < 1500:      # Keep: pointwise congruence superset vs the class prediction on this owner
        for s in hit:
            if s['node'] == i:
                o = tuple(s['owner']); w = (t - s['t'][0]) // s['t'][1]
                if o not in kc: kc[o] = cats.keep_classes(*o)
                cls = any((w - s0) % sp == 0 for _, _, s0, sp in kc[o]); pt = bool(cats.keep_at(O))
                keepn += 1; keepbad += cls != pt
print('%s: t values %d: tile terminals found %d, predicted %d, mismatches %d %s' % (name, len(ts), seen, pred, len(bad), bad[:2]))
print('Keep: pointwise keep_at vs class prediction on %d (owner, t) incidences: disagreements %d' % (keepn, keepbad))
