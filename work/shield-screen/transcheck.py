"""Does the Transition closure add anything to S0?  Sample callers b = f'(t) on the 71 Registered forms; whenever
Shield(b), test every Transition image c = r.gate(t), c = 82 mod 576, for membership in S0."""
import sys, random, json
sys.path.insert(0, 'work/shield-screen')
from member import *
random.seed(71); N = int(sys.argv[1])
tr = [(f0, f1, [(g[0], g[1]) for g in L[nm] if g[0] % 576 == 82 and g[1] % 576 == 0], ctor) for f0, f1, nm, ctor in R['trans']]
on = hit = img = new = 0; ex = []; wnew = 0.0; again = 0
onfoot = 0
for _ in range(N):
    f0, f1, gs, ctor = random.choice(tr)
    t = random.randrange(2**80); b = f0 + f1 * t
    on += 1
    if not s0(b): continue
    hit += 1
    for g0, g1 in gs:
        c = g0 + g1 * t; img += 1
        if not s0(c):
            new += 1; wnew += 576 / g1
            again += any((c - h0) % h1 == 0 for h0, h1, _, _ in tr)
            if len(ex) < 5: ex.append((ctor, b, c))
est = 71 * wnew / on
print('round-1 additions: union-bound estimate of relative measure in H1 = %.3g; new images that are again Transition callers: %d' % (est, again))
print('sampled callers', on, 'in S0', hit, 'images', img, 'images outside S0', new, ex)
json.dump({'N': on, 'callers_in_S0': hit, 'images': img, 'images_outside_S0': new, 'examples': ex, 'round1_added_rel_estimate': est, 'new_images_again_callers': again}, open('work/shield-screen/out_transcheck.json', 'w'))
