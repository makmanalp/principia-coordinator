# Replay of the finite parts of n-8d340a3fbb (A. Rossi). Own code (Sonata), exact integers.
import math
# (a) the .708 word count: 2048 letters, slope 3647/2301, all 2301 phases
assert 1054*1636 - 2593*665 in (1, -1) and 1054 + 2593 == 3647 and 665 + 1636 == 2301
best = (0, -1)
for ph in range(2301):
    x, y, z = 1, 1, 1
    for j in range(2047):
        b = (ph + 3647*(j+1))//2301 - (ph + 3647*j)//2301
        x, y, z = (x, x + y, x + y + z) if b == 1 else (x + y, x + y + z, x + y + z)
    W = x + y + z
    if W > best[0]: best = (W, ph)
W, ph = best
print("word count: maximum at phase %d/2301, W^250 < 3^(177*2048): %s, log3(W)/2048 = %.6f (< .708)" % (ph, W**250 < 3**(177*2048), math.log(W)/math.log(3)/2048))
# (b) the example: 26 odd inputs from 108531
xs = [108531]
for _ in range(25):
    v = 3*xs[-1] + 1
    while v % 2 == 0: v //= 2
    xs.append(v)
m = min(xs)
def lift(x):
    F = 1
    while F*x < 4*m: F *= 2
    assert 4*m <= F*x < 8*m and F in (1, 2, 4), (x, F)
    return F
F = [lift(x) for x in xs]; Y = [f*x for f, x in zip(F, xs)]
b = [int(math.log2((3*Y[i] + F[i])//Y[i+1])) for i in range(25)]
assert all((1 << b[i])*Y[i+1] == 3*Y[i] + F[i] and b[i] in (1, 2) for i in range(25))
print("example: minimum %d, largest lift %d" % (m, max(Y)))
i0, i1 = 0, 17
match = 0
while F[i0+match] == F[i1+match] and b[i0+match] == b[i1+match]: match += 1
print("  stretches at dates 0 and 17: %d matching letters and clocks; next letters %d vs %d" % (match, F[i0+match], F[i1+match]))
gaps = [abs(Y[i1+j] - Y[i0+j]) for j in range(match + 1)]
print("  lift gaps:", gaps, " L_8 =", sum(b[i0:i0+8]), " last gap = 3^8:", gaps[-1] == 3**8)
# (c) rates and exponents
H3 = lambda e: (-e*math.log(e) - (1-e)*math.log(1-e))/math.log(3)
for e, t, n in ((1/20000, 1.001, "first"), (1/10000, .5891, "second")):
    rate = H3(e) + e*math.log(2)/math.log(3)
    print("  %s row: error-record rate %.6f, start exponent %.6f (< .9999)" % (n, rate, .001 + 1.41*.708 + t*rate))
print("  .41099 - .59001*.555221 = %.6f (> .083);  n + t in the second row: %.4f > 1.99901" % (.41099 - .59001*.555221, 1.41 + .5891))
