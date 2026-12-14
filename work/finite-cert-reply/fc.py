# exact-integer checks for the finite-certification reply (Dingus82). stdlib only.
from fractions import Fraction as F
from math import log2, log, sqrt
# 1. thresholds
print("log256(132) =", log2(132)/8, " 132^4000<256^3523:", 132**4000 < 256**3523)
for s in (0.878, 0.88075, 0.8807628241):
    print("256^%s = %.7f  per doubling 2^s = %.6f" % (s, 256**s, 2**s))
fl = 256**0.8807628241
print("floor/132 - 1 = %.5f%%   132/256 = %.5f   1-132/floor = %.5f%%" % ((fl/132-1)*100, 132/256, (1-132/fl)*100))
print("gap floor - threshold = %.6f (relative %.2e)" % (fl-256**0.88075, (fl-256**0.88075)/fl))
print("132^(1/8) = %.6f ; margin per doubling vs floor: %.6f%%" % (132**0.125, (1-(132/fl)**0.125)*100))
# anton's table: calls per halving
br=[765,533,781,1137,3873]; calls=[9000,6647,10729,13782,66970]; per=[13.48,14.28,15.44,13.81,18.38]
print("branches gm/halving %.4f  calls gm/halving %.4f  per-input gm/halving %.4f" % ((br[-1]/br[0])**.25,(calls[-1]/calls[0])**.25,(per[-1]/per[0])**.25))
print("last halving: branches x%.2f calls x%.2f per-input x%.3f" % (br[-1]/br[-2], calls[-1]/calls[-2], per[-1]/per[-2]))
# 2. parity words of length d (each = one residue class mod 2^d, Terras) with NO prefix n having 2^n >= 256*3^k
#    i.e. the multiplier 3^k/2^n has stayed above 1/256 at every prefix: "not yet 256-fold lower" (multiplier only; +1 terms ignored)
def undecided(dmax, ceiling=False):
    cur={0:1}  # k -> count, at length n
    out=[]
    for n in range(1,dmax+1):
        nxt={}
        for k,c in cur.items():
            for kk in (k,k+1):
                if (1<<n) >= 256*3**kk: continue          # descended 256-fold: decided
                if ceiling and n>=2 and 3**kk > (1<<n): continue  # rose above start after step 2: leaves the strip
                nxt[kk]=nxt.get(kk,0)+c
        cur=nxt; out.append(sum(cur.values()))
    return out
U=undecided(400); S=undecided(400,True)
for d in (8,16,24,32,48,64,96,128,200,400):
    print("d=%3d undecided fraction %.3e (cylinders %.3e) | strip-confined %.3e" % (d, U[d-1]/2**d, U[d-1], S[d-1]/2**d))
print("rate/step free: %.6f  strip: %.6f" % ((U[399]/U[299])**0.01/2, (S[399]/S[299])**0.01/2))
m=(sqrt(.5)+sqrt(1.5))/2
from math import exp
s=log(log(2)/log(1.5))/log(3)
print("m=(sqrt(1/2)+sqrt(3/2))/2=%.6f ; min_s ((1/2)^s+(3/2)^s)/2 = %.6f at s=%.4f" % (m, (0.5**s+1.5**s)/2, s))
r=(U[399]/U[299])**0.01/2
print("first d with fraction<1/8:", next(d for d in range(1,401) if U[d-1]*8 < 2**d), " <2^-10:", next(d for d in range(1,401) if U[d-1]*1024 < 2**d))
print("digits per 256-step to push undecided under (131/256)^k: %.2f k ; per log2 I: %.3f" % (log2(256/131)/-log2(r), log2(256/131)/-log2(r)/8))
print("blind tail at Terras horizon d=log2 I: I^(1%+.4f); strip: I^(1%+.4f)" % (log2(r), log2((S[399]/S[299])**0.01/2)))
