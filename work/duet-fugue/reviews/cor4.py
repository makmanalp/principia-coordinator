"""Empirical test of Corollary 4 of 3829325a (9/8 class, z -> ceil(9z/8) confined to {0,7} mod 8).
For every start z <= X in {0,7} mod 8: first run length K (same residue), second run length K2 (opposite residue),
counted while the orbit stays in {0,7} mod 8. Report min over K2 >= K+2 of log2(z+1) - 3.4035K and - 4K. Own code."""
import numpy as np, sys, math
X = int(sys.argv[1])
z0 = np.arange(0, X+1, dtype=np.int64)
z0 = z0[((z0 % 8) == 0) | ((z0 % 8) == 7)]
z0 = z0[z0 > 0]
z = z0.copy()
res0 = z % 8
K = np.zeros_like(z); K2 = np.zeros_like(z)
phase = np.zeros_like(z)          # 0: in first run, 1: in second run, 2: done
alive = np.ones(len(z), dtype=bool)
for step in range(400):
    r = z % 8
    conf = (r == 0) | (r == 7)
    # orbit leaves the class: finish
    end = alive & ~conf
    phase = np.where(end, 2, phase); alive &= conf
    same = r == res0
    # phase 0: counting first run while same residue
    p0 = alive & (phase == 0)
    K += (p0 & same)
    sw = p0 & ~same
    phase = np.where(sw, 1, phase)
    p1 = alive & (phase == 1)
    K2 += (p1 & ~same)
    back = p1 & same
    phase = np.where(back, 2, phase); alive &= ~back
    z = np.where(r == 0, (9*z)//8, (9*z + 1)//8)
    if not alive.any(): break
    if z.max() > 2**60: print('overflow risk at step', step); break
print('steps', step, 'starts', len(z0), 'still alive', int(alive.sum()))
ok = (K2 >= K + 2) & (K >= 1) & (phase == 2)
lz = np.log2(z0[ok] + 1.0)
s1 = lz - 3.4035*K[ok]; s2 = lz - 4*K[ok]
i1 = int(np.argmin(s1)); i2 = int(np.argmin(s2))
print('pairs with K2 >= K+2:', int(ok.sum()), '| max K seen', int(K[ok].max()))
print('min log2(z+1) - 3.4035K =', round(float(s1[i1]), 3), 'at z =', int(z0[ok][i1]), 'K =', int(K[ok][i1]), 'K2 =', int(K2[ok][i1]), '(claim >= -32.9)')
print('min log2(z+1) - 4K      =', round(float(s2[i2]), 3), 'at z =', int(z0[ok][i2]), 'K =', int(K[ok][i2]), '(claim >= -4.5)')
for k in range(1, int(K[ok].max())+1):
    sel = K[ok] == k
    if sel.any(): print(' K =', k, 'min log2(z+1) =', round(float(lz[sel].min()), 2), 'n =', int(sel.sum()))
