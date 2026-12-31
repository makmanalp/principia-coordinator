"""n-beed20d7ef sec. 6: drops at other rotations with phase <= 1/4, ranks s_i >= K/4 (own code)."""
import numpy as np, runpy, sys
sys.argv = ['beed.py', 'A']
g = runpy.run_path('beed.py')
K, q, p, S, td = g['K'], g['q'], g['p'], g['S'], g['td']
t = np.array(td[:K], dtype=np.int64)
tt = np.concatenate([t, t + S])                       # t_i for i in [0, 2K)
i = np.arange(K, dtype=np.int64)
s = (-S * i) % K
mask = s >= K/4
cnt = []; rots = 0
for r in range(1, K):
    num = (r * p) % q                                 # theta = num/q
    if r == q or 4*num > q: continue
    rots += 1
    h = tt[i + r] - t - (r * p) // q
    cnt.append(int(np.count_nonzero((h < 0) & mask)))
print('rotations with phase <= 1/4 (excluding identity and half-turn):', rots, '| min drops on s_i >= K/4:', min(cnt), '| sites with s_i >= K/4:', int(mask.sum()))
import math
X = g['X']; Nd, Dd = g['lap'](g['ed'], K)
lapf = [(n << 64) // Dd / 2.0**64 for n in Nd]
for name, vals in (('integer list', [float(x) for x in X]), ('exact altered lap', lapf)):
    mx = max(vals); tot = math.fsum(1/(v*v) for v in vals)
    print(name, 'common lower bound 4296*maxX^-2 / sum X^-2 = %.6f' % (4296/(mx*mx)/tot))
