"""All-odd start at K=t=19 (b=19): find rivals of its endpoint (own code, numpy)."""
import numpy as np
from math import log
x = 2**20 - 1
def T(v): return (3*v+1)//2 if v & 1 else v//2
y = x
for _ in range(19): y = T(y)
gx = 3**19 / 2**19
Zmax = int(y / gx) + 2
print('x', x, 'y', y, 'Zmax', Zmax)
z0 = np.arange(1, Zmax+1, dtype=np.int64); z = z0.copy(); a = np.zeros_like(z)
riv = []
for L in range(1, 400):
    odd = (z & 1) == 1; a = a + odd
    z = np.where(odd, (3*z+1)//2, z//2)
    h = np.nonzero(z == y)[0]
    for i in h.tolist():
        riv.append((int(z0[i]), L, int(a[i]), int(a[i])*log(3) - L*log(2)))
riv.sort(key=lambda r: (-r[3], r[0]))
gxl = 19*log(3) - 19*log(2)
print('own log-gain', gxl)
print('predecessors with gain >= own:', [(r[0], r[1], r[2], round(r[3]-gxl, 6)) for r in riv if r[3] >= gxl - 1e-12][:6])
