"""Replay of n-552e4aa291 §4 (summed moment F_W(q) operator), own script (numpy float64 + exact checks)."""
import numpy as np, math, sys
from fractions import Fraction as Fr
TILES = {'S': (4, 3, [0, 1]), 'P': (8, 9, [0, 2, 5])}
def tile_rows(al):
    return sorted({(b - a, a - 2 * b + c) for a in al for b in al for c in al})
def records(word):
    recs = [(0, 0)]; p_tot = 1; m_tot = 1
    for t in word:
        p, m, al = TILES[t]
        R = tile_rows(al)
        recs = [(p * A + m_tot * d, p * Z + m_tot * z) for (A, Z) in recs for (d, z) in R]
        p_tot *= p; m_tot *= m
    return recs, p_tot, m_tot
GROUPS = {'A': 'SPP', 'B': 'SPPP'}
QMAX = 18

def build(gname):
    recs, p, m = records(GROUPS[gname])
    pinv = pow(p, -1, m)
    byr = {}
    for (A, Z) in recs:
        r = (pinv * Z) % m; u = (pinv * A) % m
        byr.setdefault(r, []).append((u, Z))
    for r, L in byr.items():
        assert len({u for u, _ in L}) == len(L), 'non-unique record at r'
    arrs = {r: (np.array([u for u, _ in L], dtype=np.int64), np.array([Z for _, Z in L], dtype=object)) for r, L in byr.items()}
    pre = []
    for q in range(QMAX + 1):
        keys = []; idxs = []
        for r, (u1, Z1) in arrs.items():
            r2 = (r + q) % m
            if r2 not in arrs: continue
            u2, Z2 = arrs[r2]
            D = (u2[None, :] - u1[:, None]) % m
            num = p * q + Z1[:, None] - Z2[None, :]
            num = np.array(num.tolist(), dtype=object)
            assert all(int(v) % m == 0 for v in num.flat), 'q-prime not integral'
            QP = np.abs(np.array([int(v) // m for v in num.flat], dtype=np.int64)).reshape(num.shape)
            IDX = np.where(QP > QMAX, 0, QP)
            keys.append((r * m + D).ravel()); idxs.append(IDX.ravel())
        pre.append((np.concatenate(keys).astype(np.int64), np.concatenate(idxs).astype(np.int8)))
    return dict(recs=len(recs), m=m, p=p, pre=pre)

def apply(G, x, exact_ints=False):
    m = G['m']; out = []
    for q in range(QMAX + 1):
        keys, idx = G['pre'][q]
        vals = np.asarray(x, dtype=np.float64)[idx]
        s = np.bincount(keys, weights=vals, minlength=m * m)
        tot = float((s ** 3).sum()) if not exact_ints else int(sum(int(v) ** 3 for v in s if v))
        out.append(tot)
    return out

def step(G, x):
    tots = apply(G, x)
    y = [math.ceil(t ** (1 / 3) * (1 - 1e-15)) for t in tots]
    y = [min(v, y[0]) for v in y]
    return y

if __name__ == '__main__':
    print('tile rows S', len(tile_rows([0, 1])), 'P', len(tile_rows([0, 2, 5])), flush=True)
    G = {g: build(g) for g in ('A', 'B')}
    for g in ('A', 'B'):
        print('group', g, 'records', G[g]['recs'], 'modulus', G[g]['m'], flush=True)
    for g, claim in (('A', 8505391), ('B', 1874116013)):
        keys, idx = G[g]['pre'][0]
        s = np.bincount(keys, minlength=G[g]['m'] ** 2).astype(np.int64)
        tot = int((s.astype(object) ** 3).sum())
        print(f'all-ones unrooted zero entry {g}: {tot} (claimed {claim}) match {tot == claim}', flush=True)
    v = [1000, 424, 212, 147, 70, 45, 29, 16, 9, 9, 8, 13, 25, 44, 67, 127, 164, 212, 340]
    beta = math.log2(3)
    res = {}
    for name, seq, claimz, claimlog in (('41', 'BAABABA', 830022960511300737823, 112.671), ('53', 'BAABABABA', 141729053227827602273045920, 145.570)):
        x = list(v)
        for g in reversed(seq):
            x = step(G[g], x)
        ratios = [x[i] / v[i] for i in range(len(v))]
        z = x[0]
        lg = 3 * math.log(z / 1000, 3)
        print(f'return {name}: final zero entry {z:.15e} (claimed {claimz:.15e}, rel diff {abs(z - claimz) / claimz:.2e}); '
              f'3log3(z/1000)={lg:.6f} (<= {claimlog}); argmax ratio index {max(range(len(v)), key=lambda i: ratios[i])}', flush=True)
        res[name] = lg
    rate = 112.671 * (53 * 1.584963 - 84) + 145.570 * (65 - 41 * 1.584963)
    print(f'rate with upper beta: {rate:.9f} (claimed <= 2.746786859 < 2.746787)')
    # clock decomposition into returns CACC, CACCC with A=SPP, B=SPPP, C=BA
    Bt = [math.ceil(t * beta) for t in range(0, 300001)]
    c = ''.join(str(Bt[t] - Bt[t - 1]) for t in range(1, 300001))
    i = c.index('22'); s = c[i:]
    toks = []; k = 0
    while k < len(s) - 2:
        if s[k:k + 2] == '22': toks.append('S'); k += 1
        elif s[k:k + 2] == '21': toks.append('P'); k += 2
        else: break
    w = ''.join(toks)
    grp = w.replace('SPPP', 'B').replace('SPP', 'A')
    grp = grp[grp.index('BA'):]
    g2 = grp.replace('BA', 'C')
    rets = g2.split('CAC')
    print('group word sample', g2[:60])
