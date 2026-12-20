"""Fraction of random model trunks whose launch 0 is clean (no longer word to any trunk point), by number of excursions.
python3 -I cleanfrac.py N seed Hmin Hmax kmin kmax maxexc [q c]   (one sample = one trunk of maxexc excursions;
reports clean-after-j for j = 1..maxexc on the same trunks, so the column is monotone)"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gains import merge_points

N, seed, Hmin, Hmax, kmin, kmax, X = (int(v) for v in sys.argv[1:8])
q = int(sys.argv[8]) if len(sys.argv) > 8 else 3
c = int(sys.argv[9]) if len(sys.argv) > 9 else 1
rnd = random.Random(seed)
first_seg = [0] * (X + 1)       # first_seg[s] = # trunks whose first merge lies in excursion s (X = never)
for _ in range(N):
    spec = [(rnd.randint(Hmin, Hmax), rnd.randint(kmin, kmax)) for _ in range(X)]
    mp, starts = merge_points(spec, q, c)
    first_seg[mp[0][2] if mp else X] += 1
clean = N
for j in range(X):
    clean -= first_seg[j]
    print(f"excursions in the future of launch 0: {j + 1}: clean {clean}/{N} = {clean / N:.3f}", flush=True)
