"""Brute-force cross-check of the symbolic census: for many integers t, run the literal `locate` (pick t), list every
Terminal value at the selected node and parameter, and compare the ones on the row with the prediction of the seven sources.
Usage: python3 -I brute.py [T]"""
import sys, os, json, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from b16lib import *
S = Selector(); Tm = terminals(); H = header()
sel = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'selected.json')))
T = int(sys.argv[1]) if len(sys.argv) > 1 else 150000
random.seed(16)
ts = list(range(T)) + [random.randrange(10 ** e) for e in (8, 10, 13, 16, 20) for _ in range(4000)]
for s in sel: ts += [s['t'][0] + s['t'][1] * w for w in list(range(25)) + [random.randrange(10 ** 9) for _ in range(25)]]
seen = pred = 0; bad = []
for t in ts:
    i, z = S.pick(t)
    (c, sl), fee = H[i]
    assert c + sl * z == 2098 + 2304 * t                      # pick_spec, pointwise
    got = sorted(set(C + Sl * z for C, Sl, _, _ in Tm[i] if (C + Sl * z - ROW_R) % ROW_M == 0))
    exp = sorted(set(s['buyer'][0] + s['buyer'][1] * ((t - s['t'][0]) // s['t'][1]) for s in sel
                     if t >= s['t'][0] and (t - s['t'][0]) % s['t'][1] == 0))
    seen += len(got); pred += len(exp)
    if got != exp: bad.append((t, got, exp))
print('t values %d (0..%d, random up to 1e20, source classes): row terminals found %d, predicted %d, mismatches %d %s' % (
    len(ts), T - 1, seen, pred, len(bad), bad[:2]))
