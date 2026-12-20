"""Escape-like model trunks: k_i = ceil(u_i * H_i), u_i uniform in [umin, umax] (u > 1.71 keeps the average exponent
below log2 3).  python3 -I cleanfrac_esc.py N seed Hmin Hmax umin umax maxexc [q c]"""
import sys, os, random, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gains import merge_points

N, seed, Hmin, Hmax = (int(v) for v in sys.argv[1:5])
umin, umax = float(sys.argv[5]), float(sys.argv[6])
X = int(sys.argv[7])
q = int(sys.argv[8]) if len(sys.argv) > 8 else 3
c = int(sys.argv[9]) if len(sys.argv) > 9 else 1
rnd = random.Random(seed)
first_seg = [0] * (X + 1)
for _ in range(N):
    spec = []
    for _ in range(X):
        H = rnd.randint(Hmin, Hmax)
        spec.append((H, math.ceil(rnd.uniform(umin, umax) * H)))
    mp, starts = merge_points(spec, q, c)
    first_seg[mp[0][2] if mp else X] += 1
clean = N
for j in range(X):
    clean -= first_seg[j]
    print(f"excursions: {j + 1}: clean {clean}/{N} = {clean / N:.3f}", flush=True)
