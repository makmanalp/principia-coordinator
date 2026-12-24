"""Check every numerical constant of sections 5-8 and 11 of erichou's outline with rigorous enclosures."""
from fractions import Fraction as Fr
import sys
sys.path.insert(0, "<repo>/work/p439-eric-outline")
from ivl import log, add, scale, neg, LOG2

w1, w2, w3 = Fr(507, 1024), Fr(512, 1024), Fr(517, 1024)
L2 = LOG2; L3 = log(3); L5 = log(5)
def show(name, iv, bound, less=True):
    ok = iv[1] < bound if less else iv[0] > bound
    print(f"{name:34s} in [{float(iv[0]):.9f},{float(iv[1]):.9f}]  {'<' if less else '>'} {bound} ({float(bound):.6f}) : {'OK' if ok else 'FAIL'}  margin {float(bound-iv[1] if less else iv[0]-bound):.3e}")
    return ok
res = []
res.append(show("log 2 > 2/3", L2, Fr(2,3), less=False))
res.append(show("log 2", L2, Fr(6932,10000)))
res.append(show("log 3", L3, Fr(10987,10000)))
res.append(show("log 5", L5, Fr(16095,10000)))
c = add(scale(Fr(7,15), L2), scale(Fr(3,10), L3), scale(Fr(1,6), L5))
# also via the defining combination
c2 = add(scale(Fr(1,2), L2), scale(Fr(1,3), L3), scale(Fr(1,5), L5), scale(Fr(-1,30), log(30)))
res.append(show("c (Chebyshev const)", c, Fr(138203,150000)))
res.append(show("c (5-term form)", c2, Fr(138203,150000)))
res.append(show("(6/5)c + E(16384)/16384 bound", add(scale(Fr(6,5), c), (Fr(1703,131072),)*2), Fr(28,25)))
d = add((Fr(28,25),)*2, scale(Fr(527,1024), L2), scale(Fr(5,1024), L3))
res.append(show("d", d, Fr(1483,1000)))
fm = add(scale(w1, log(3551)), scale(w2, log(3575)), scale(w3, log(3600)), neg(log(2375)))
res.append(show("f_-", fm, Fr(4501,1000)))
res.append(show("d + f_-", add(d, fm), Fr(6)))
# exact E(16384) pieces
import math
res.append(2**28 < 6**11); print("2^28 < 6^11:", 2**28 < 6**11)
res.append(show("8 log2 + 1", add(scale(Fr(8), L2), (Fr(1),)*2), Fr(131,20)))
print("5*(13/2)*(131/20) =", Fr(5)*Fr(13,2)*Fr(131,20), "== 1703/8:", Fr(5)*Fr(13,2)*Fr(131,20) == Fr(1703,8))
res.append(show("(2769/1000) - d  > 9/7", add((Fr(2769,1000),)*2, neg(d)), Fr(9,7), less=False))
print("643*7 > 9*500:", 643*7 > 9*500)
print("integer comparisons:", 2**125 < 15**32, (2**14)**2 < 6**11, (2**16)**4 < 6**25, 4*2**35 > 15*(2**32+2), 2**3 < 3**2, 100**5 < 2**8*33**5)
# (37/42) e^-12288 > 2^-18433  <=>  log(37/42) - 12288 > -18433 log 2
lhs = add(log(Fr(37,42)), (Fr(-12288),)*2); rhs = scale(Fr(-18433), L2)
print("(37/42)e^-12288 > 2^-18433:", lhs[0] > rhs[1], " gap (nats):", float(lhs[0]-rhs[1]))
# 8/5 log2 - log3 > 1/100 (Corollary A')
res.append(show("(8/5)log2 - log3 > 1/100", add(scale(Fr(8,5), L2), neg(L3)), Fr(1,100), less=False))
# exp(8) > 6125/24 for I2/I1 > 1/2 at P >= 10000
print("2^8 > 6125/24:", 256 > Fr(6125,24))
print("ALL", all(res))
