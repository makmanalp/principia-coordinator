import sys, time
sys.path.insert(0, '<repo>/work/doofus6')
from hop import *
words = [(0, 8), (18, 32), (10, 64), (90, 128), (186, 256), (14, 16), (61, 256), (3, 4)]
comp = [r for r in range(256) if not any(r % m == a for a, m in words)]
t0 = time.time(); nh = 0; nl = 0
from collections import Counter
lc = Counter()
for r in comp:
    hits, leads = search(r, 256)
    nh += len(hits); nl += len(leads)
    for h in hits: print('HIT', r, h)
    for l in leads: lc[(l[0], v(l[4], 2), v(l[4], 3))] += 1
print('time', time.time() - t0, 'hits', nh, 'leads', nl)
print(sorted(lc.items())[:60])
