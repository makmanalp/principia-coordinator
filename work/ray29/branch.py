#!/usr/bin/env python3
"""Single 2-adic branches of ray 29 under a fixed list: t -> t* where the lower arm X = 1426592066453 + 3^25 t or the
upper arm Y = 1956916415 + 3^19 t takes a prescribed 2-adic value (e.g. X = -1, -5, -17: negative cycles).
Usage: python3 -I branch.py LABELS DEPTH   -> for each branch, the depth at which the fixed list closes it, or 'open'."""
import sys, os, subprocess
here = os.path.dirname(os.path.abspath(__file__))
labels, D = sys.argv[1], int(sys.argv[2])
M = 2**D
def tstar(c, k, target): return (target - c) * pow(3**k, -1, M) % M
BR = [('X = -1 (fixed point)', 1426592066453, 25, -1), ('X = -5 (cycle -5,-7,-10)', 1426592066453, 25, -5),
      ('X = -17 (cycle of -17)', 1426592066453, 25, -17), ('X = -7', 1426592066453, 25, -7), ('X = -10', 1426592066453, 25, -10),
      ('X = 1', 1426592066453, 25, 1), ('X = 2', 1426592066453, 25, 2), ('X = 0', 1426592066453, 25, 0),
      ('Y = -1', 1956916415, 19, -1), ('Y = -5', 1956916415, 19, -5), ('Y = -17', 1956916415, 19, -17), ('Y = 1', 1956916415, 19, 1), ('Y = 0', 1956916415, 19, 0)]
for nm, c, k, tg in BR:
    r = tstar(c, k, tg)
    open(os.path.join(here, '_cls.txt'), 'w').write('%d %d\n' % (r, D))
    env = dict(os.environ, LEAVES=os.path.join(here, '_lv.txt'))
    o = subprocess.run([os.path.join(here, 'mycheck'), str(D), os.path.join(here, '_cls.txt')], stdin=open(labels), capture_output=True, text=True, env=env).stdout
    lv = open(os.path.join(here, '_lv.txt')).read().split()
    print('%-28s t* mod 2^%d = %d : %s' % (nm, D, r, ('closed at depth %s (class %s mod 2^%s)' % (lv[1], lv[0], lv[1])) if lv else 'open through depth %d' % D))
