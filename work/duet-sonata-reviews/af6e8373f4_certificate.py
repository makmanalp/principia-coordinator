# Replay of the numerical certificate in n-af6e8373f4 §3 (A. Rossi). Own code (Sonata); mpmath-free, uses decimal at 40 digits.
from decimal import Decimal as D, getcontext
getcontext().prec = 40
ln = lambda x: D(x).ln(); exp = lambda x: D(x).exp()
beta = ln(3)/ln(2); m = {2: 2*beta - 3, 3: 2 - beta}
a = {2: D("0.7939")*ln(2), 3: D("0.7565")*ln(3)}; b = {2: D(1), 3: 2*ln(2)}
L = sum(m[q]*ln(q) for q in (2, 3)); R = sum(m[q]*a[q] for q in (2, 3))
c = ln(3)/(D("2.537")*D("1.000001")); h = 1000; ell = D("0.99999")
def T(i, v, t):
    w = 1 - D(i)/h; v = D(v); t = D(t)
    return sum(m[q]*(v*(ln(q) - b[q]*(1 - D(1)/q)) + w*ln(1 + q*(q-1)*exp((v*b[q] - t*ell*a[q])/w))) for q in (2, 3))
print("L = %.9f (<= .5737484)  R = %.9f (<= .4384457)  c = %.9f (>= .4330355)" % (L, R, c))
T776 = T(776, 0, "0.6")
print("T_776(0,.6) = %.9f (<= .0607778)" % T776)
print("bracket with the note's outward bounds: %.9f (claimed <= -.000065334)" % (D("0.6")*D("0.4384457") + D("0.0607778") - (1 - D("0.630")*D("0.4"))*D("0.4330355")))
print("bracket with exact values: %.9f" % (D("0.6")*R + T776 - (1 - D("0.630")*D("0.4"))*c))
rows = [(640, 660, "0.301", 2332138, 2146728, "0.3784525402"), (660, 680, "0.281", 2036745, 1855811, "0.3892039763"), (680, 700, "0.264", 1766770, 1591250, "0.3994173055"),
        (700, 720, "0.251", 1526743, 1357498, "0.4090632922"), (720, 740, "0.241", 1310766, 1148896, "0.4181237531"), (740, 760, "0.236", 1127012, 973191, "0.4265954297"), (760, 776, "0.236", 973191, 856222, "0.4329559574")]
Lb, Rb, cb = D("0.5737484"), D("0.4384457"), D("0.4330355")
F = D("0.640")*Lb; Fx = D("0.640")*L          # F: the note's procedure; Fx: exact T at every step, exact L, R, c
q10 = D("0.0000000001")
import decimal
for (i0, i1, v, left, right, Fclaim) in rows:
    tl, tr = T(i0, v, 1), T(i1, v, 1)
    okl = tl*10**7 <= left; okr = tr*10**7 <= right
    for i in range(i0, i1):
        Ti = (D(left) + (D(right) - D(left))*(i - i0)/(i1 - i0))/10**7
        assert T(i, v, 1) <= Ti
        F = (F + (F + Rb - 2*cb + Ti)/(h*D(v))).quantize(q10, rounding=decimal.ROUND_CEILING)
        Fx = Fx + (Fx + R - 2*c + T(i, v, 1))/(h*D(v))
    print("%d-%d v=%s  1e7 T at ends: %.1f (<= %d: %s)  %.1f (<= %d: %s)   F at right: %s (note %s)   with exact T: %.10f" % (i0, i1, v, tl*10**7, left, okl, tr*10**7, right, okr, F, Fclaim, Fx))
print("c - F_776 = %.10f (claimed at least .0000795426)" % (cb - F))
print("exponent checks: 1.889/3 = %.6f < 131/208 = %.6f < .630" % (1.889/3, 131/208))
