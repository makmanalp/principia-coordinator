# Own computation (Sonata) of the raw signed sum R_H of F. Franz's n-8be38715a5, by ordinary peaks.
# Ordinary map F(x) = x/2, 3x+1. At ceiling H a positive start y is marked (h = 1) iff it does not reach 1 inside [1, H], i.e. iff the
# largest value on its ordinary path to 1 exceeds H. L = floor((floor(H/2) + 1)/3), m(y) = floor(log2(y^2)),
#   R_H = sum over 1 <= y < 3L of (3 [y = 2 mod 3] - 1) m(y) h(y) / y^2.
# So y contributes on heights 6 floor(y/3) + 4 <= H < peak(y). Integer units 2^-56 (each term floored in absolute value).
# Check by direct evaluation at small H in exact rationals (below), including H = 9231 and 9232.
import sys, math
from fractions import Fraction as Fr
import numpy as np
E = int(sys.argv[1]); HMAX = 2**E
Y = 3*((HMAX//2 + 1)//3)                       # y < Y
y = np.arange(0, Y, dtype=np.int64); cur = y.copy(); peak = y.copy(); idx = np.nonzero(y > 1)[0]
while len(idx):
    c = cur[idx]; n = np.where(c & 1 == 1, 3*c + 1, c >> 1)
    peak[idx] = np.maximum(peak[idx], n); cur[idx] = n; idx = idx[n > 1]
def mfun(v): return (v*v).bit_length() - 1
# exact direct evaluation for the check
def R_direct(H):
    L = (H//2 + 1)//3; tot = Fr(0)
    for v in range(1, 3*L):
        if int(peak[v]) > H: tot += Fr((2 if v % 3 == 2 else -1)*mfun(v), v*v)
    return tot
for H in (9231, 9232, 16384, 32768):
    if H <= HMAX: print("direct exact R_%d = %.7f" % (H, float(R_direct(H))))
# difference array in integer units
SC = 56
yy = y[2:].astype(object) if False else None
ys = np.arange(2, Y, dtype=np.int64)
m = np.floor(2*np.log2(ys.astype(np.float64)) + 1e-12).astype(np.int64)
# exact m for safety near powers: fix with integer test
sq = ys.astype(np.float64)**2
fixup = np.nonzero(np.abs(2*np.log2(ys.astype(np.float64)) - np.round(2*np.log2(ys.astype(np.float64)))) < 1e-9)[0]
for i in fixup: m[i] = mfun(int(ys[i]))
w = np.floor((m.astype(np.float64) * 2.0**SC) / sq).astype(np.int64)          # float64 division: relative error 2^-52, see note below
sign = np.where(ys % 3 == 2, 2, -1).astype(np.int64)
start = 6*(ys//3) + 4; stop = np.minimum(peak[2:], HMAX + 1)
ok = (stop > start) & (start <= HMAX)
D = np.zeros(HMAX + 2, dtype=np.int64)
np.add.at(D, start[ok], (sign*w)[ok]); np.add.at(D, stop[ok], -(sign*w)[ok])
R = np.cumsum(D)[:HMAX + 1]
active = np.zeros(HMAX + 2, dtype=np.int32); np.add.at(active, start[ok], 1); np.add.at(active, stop[ok], -1); act = np.cumsum(active, dtype=np.int32)[:HMAX + 1]; del active, D, w, sq, m, sign, start, stop, ok, cur
for H in (9231, 9232, 16384, 32768): print("units: R_%d = %.7f (active terms %d)" % (H, R[H]/2.0**SC, act[H]))
# rigorous sign: |error| <= 3 * (active terms) units from flooring plus the float rounding of each weight (relative 2^-52 of weights < 2^SC ... use margin below)
margin = 3*act.astype(np.int64) + 16
neg = R < -margin; unsure = ~(neg | (R > margin)); del margin
s = np.sign(R[64:]); flips = (np.nonzero(s[1:] != s[:-1])[0] + 65).tolist()
print("sign changes of R_H for 64 <= H <= 2^%d (first height with the new sign): %s" % (E, flips[:20]), "; heights with uncertain sign beyond 9232:", int(unsure[9232:].sum()))
print("R_H < 0 (beyond the error margin) for all 9232 <= H <= 2^%d: %s" % (E, bool(neg[9232:].all())))
for e in range(14, E):
    seg = slice(2**e, 2**(e + 1)); v = np.arange(2**e, 2**(e + 1))*(R[seg]/2.0**SC)/32
    print("octave [2^%d, 2^%d): H R_H / 32 ranges over [%.7f, %.7f]" % (e, e + 1, v.min(), v.max()))
