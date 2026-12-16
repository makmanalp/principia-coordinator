# ref.py -- Dingus120. Stdlib reference for surg.c (independent logic: direct orbit scan to 1, no table).
# usage: ref.py u kmin kmax  -> same columns as surg.c "oct".
import sys, math
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def inZ(n, u):
    while n != 1:
        if n == u: return 1
        n = T(n)
    return 1 if u == 1 else 0
u, k0, k1 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
for k in range(k0, k1+1):
    lo = 2**k; zo = sum(inZ(n, u) for n in range(lo, 2*lo))
    zX=zY=d10=d01=S=s10=s01=0
    for t in range(lo, 2*lo):
        x, y, g, surv = 27*t+1, 81*t+2, 1, 1
        for i in range(k):
            px, py = x & 1, y & 1; x, y = T(x), T(y); g += py - px
            if g <= 0: surv = 0
        a, b = inZ(27*t+1, u), inZ(81*t+2, u)
        zX += a; zY += b; d10 += (not a and b); d01 += (a and not b)
        if surv: S += 1; s10 += (not a and b); s01 += (a and not b)
    print(k, zo, zX, zY, d10, d01, S, s10, s01)
