import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'ray29'))
import engine
from engine import Finder, T, POW3
Bc, Bs = int(sys.argv[1]), int(sys.argv[2])
engine.B0, engine.B1 = Bc, Bs
F = Finder()
print('catalogue', len(F.cat), 'shape', len(F.shape), 'betas', F.betas, 'amin', F.amin)
from collections import Counter
print(sorted(Counter((a, b3) for beta, a, b3 in F.shape).items())[:40])
for (t0, h) in [(0, 0), (int(sys.argv[3]), int(sys.argv[4]))]:
    X, Y = engine.arms(t0, h)
    for nm, V in (('X', X), ('Y', Y)):
        M = F.bound(2**30 * Bs * 2**h, V[1])
        for imax in (20, 28, 36, 44, None):
            t = time.time(); r = F.search(V[0], V[1], t0, h, imax)
            print(t0, h, nm, 'k', V[1], 'Mmax', max(M), 'imax', imax, 'helpers', len(r), 'nodes', F.nodes, '%.2fs' % (time.time() - t)); sys.stdout.flush()
            if F.nodes > 3000000: break
