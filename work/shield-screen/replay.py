"""Replay against anton's landed theorems (read as text):
  PowerThreadClass.shield_iff   : Shield (8481923924050 + 9393093476352 s) <-> s % 19683 = 13495
  PowerGate504Demand.classification : InChart b ∧ Shield b <-> On b   (InChart: b % 286654464 = 104988754;
      On = A n, D n or ray n with G t = 18641790802 + 11019960576 t, A n = G(5017+8192 n), D n = G(355225+524288 n),
      ray n = G(11503513 + 16777216 n))"""
import sys, random
sys.path.insert(0, 'work/shield-screen')
from member import *
def show(tag, cl, expect):
    S, complete = shield_on(cl, depth=3)
    S = S.prune()
    got = sorted(S.items()); expect = sorted(expect)
    print(tag, 'class', cl, '->', len(got), 'progression(s), complete =', complete)
    for g in got: print('   start', g[0], 'step', g[1])
    print('   expected', expect, 'MATCH' if got == expect else 'MISMATCH')
    return got == expect
G = lambda t: 18641790802 + 11019960576 * t
ok1 = show('PowerThreadClass', (8481923924050, 9393093476352), [(8481923924050 + 9393093476352 * 13495, 9393093476352 * 19683)])
ok2 = show('PowerGate504Demand', (104988754, 286654464),
           [(G(5017), 11019960576 * 8192), (G(355225), 11019960576 * 524288), (G(11503513), 11019960576 * 16777216)])
# pointwise cross-check of the two engines on random points of both classes
random.seed(56); bad = 0; hits = 0
for _ in range(4000):
    s = random.randrange(10**7); b = 8481923924050 + 9393093476352 * s
    if random.random() < .3: s = 13495 + 19683 * random.randrange(10**4); b = 8481923924050 + 9393093476352 * s
    r = shield(b); hits += bool(r)
    if r != (s % 19683 == 13495): bad += 1
print('pointwise test on anton class: 4000 points,', hits, 'in Shield, disagreements', bad)
print('RESULT', 'PASS' if ok1 and ok2 and bad == 0 else 'FAIL')
