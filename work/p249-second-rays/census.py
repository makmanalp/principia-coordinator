"""Census of first merge points for launch 0 over random model trunks (3x+1 or q,c).
python3 -I census.py N seed Hmin Hmax kmin kmax nexc [q c]"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gains import merge_points
from collections import Counter

N, seed, Hmin, Hmax, kmin, kmax, nexc = (int(v) for v in sys.argv[1:8])
q = int(sys.argv[8]) if len(sys.argv) > 8 else 3
c = int(sys.argv[9]) if len(sys.argv) > 9 else 1
rnd = random.Random(seed)
kinds = Counter()
ex = {}
for _ in range(N):
    spec = [(rnd.randint(Hmin, Hmax), rnd.randint(kmin, kmax)) for _ in range(nexc)]
    mp, starts = merge_points(spec, q, c)
    if not mp:
        kinds['clean'] += 1
        continue
    # first merge point and best gain
    t, g, s, w = mp[0]
    gmax = max(m[1] for m in mp)
    pos_in_seg = t - starts[s]          # 1-based offset inside excursion s's block (gap then run)
    gl = 2 if q == 3 else 1
    if s == 0 and pos_in_seg == gl + 1:
        kind = 'intrinsic rho_1'
    elif s == 0:
        kind = f'seg0 offset {pos_in_seg}'
    elif pos_in_seg == gl:
        kind = f'right after gap of excursion {s}'
    else:
        kind = f'excursion {s} offset {pos_in_seg}'
    # does a later merge point give strictly more gain than the first?
    later_more = any(m[1] > g for m in mp)
    kinds[kind] += 1
    if later_more:
        kinds['  (later merge with larger gain)'] += 1
    ex.setdefault(kind, (spec, t, g, gmax))
for k, v in sorted(kinds.items()):
    print(f"{v:6d}  {k}   e.g. {ex.get(k)}")
