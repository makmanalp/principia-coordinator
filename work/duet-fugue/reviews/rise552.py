"""Replay of n-552e4aa291 §5 (prescribed rise mod R=243), own numpy script (float64 cubes; see notes)."""
import numpy as np, math, sys
sys.path.insert(0, '.')
from paths552 import records, GROUPS
R = 243
SU = {'A': 8, 'B': 16}
TWO67 = float(2 ** 67)

def prep(g):
    recs, p, m = records(GROUPS[g])
    pinv = pow(p, -1, m)
    byr = {}
    for (A, Z) in recs:
        r = (pinv * Z) % m; u = (pinv * A) % m
        byr.setdefault(r, []).append((u, Z))
    out = []
    for r in range(m):
        L = byr.get(r, [])
        if not L: out.append(None); continue
        us = np.array([u for u, _ in L]); Zs = [Z for _, Z in L]
        n = len(L)
        J1, J2 = np.meshgrid(np.arange(n), np.arange(n), indexing='ij')
        J1 = J1.ravel(); J2 = J2.ravel()
        D = (us[J2] - us[J1]) % m
        order = np.argsort(D, kind='stable')
        J1, J2, D = J1[order], J2[order], D[order]
        starts = np.flatnonzero(np.r_[True, D[1:] != D[:-1]])
        # weight index for k = 0..R-1: ((p*(r+m*k) - Z)/m) mod R
        IDX = np.empty((R, n), dtype=np.int64)
        for j, Z in enumerate(Zs):
            for k in range(R):
                e = r + m * k
                num = p * e - Z
                assert num % m == 0
                IDX[k, j] = (num // m) % R
        out.append((J1, J2, starts, IDX))
    return dict(m=m, p=p, rows=out)

def apply(G, x, s):
    m = G['m']; x = np.asarray(x, dtype=np.float64)
    best = np.zeros(R, dtype=np.int64)
    for r, row in enumerate(G['rows']):
        if row is None: continue
        J1, J2, starts, IDX = row
        W = x[IDX]                           # R x n
        P = W[:, J1] * W[:, J2]              # R x n^2 (exact: <= 2^32 each)
        S = np.add.reduceat(P, starts, axis=1)  # exact sums (< 2^53)
        T = np.ceil(S ** 3 / TWO67).sum(axis=1)  # float approx of sum of ceilings
        val = (TWO67 * T) ** (1 / 6) / s
        y = np.ceil(val - 1e-9).astype(np.int64)
        res = r % R
        best[res] = max(best[res], int(y.max()))
    return best

if __name__ == '__main__':
    G = {g: prep(g) for g in ('A', 'B')}
    x0 = np.full(R, 65536)
    t = apply(G['A'], x0, SU['A'])
    t = apply(G['B'], t, SU['B'])
    ws = int(sum((i + 1) * int(v) for i, v in enumerate(t)))
    print('test vector min', t.min(), 'max', t.max(), 'weighted sum', ws, '(claimed 8391, 43068, 861191432)', flush=True)
    beta_u = 1.584963
    out = {}
    for name, seq, fac, claim in (('C', 'BA', 8 * 16, (2532096, 33889)), ('CA', 'BAA', 8 * 8 * 16, (16048128, 33889))):
        y = t.copy()
        for g in reversed(seq):
            y = apply(G[g], y, SU[g])
        ratios = [(int(y[i]) * fac, int(t[i])) for i in range(R)]
        i_max = max(range(R), key=lambda i: ratios[i][0] / ratios[i][1])
        num, den = ratios[i_max]
        g = math.gcd(num, den)
        print(f'{name}: max restored ratio {num}/{den} = {num/den:.6f} at index {i_max} (claimed {claim[0]}/{claim[1]} = {claim[0]/claim[1]:.6f}); 6log3 = {6*math.log(num/den,3):.4f}', flush=True)
        out[name] = 6 * math.log(num / den, 3)
    rate = 0.25 * (23.560 * (27 - 17 * beta_u) + 33.644 * (12 * beta_u - 19))
    print(f'prescribed-rise rate with upper beta: {rate:.9f} (claimed <= .492140326 < .4921404)')
