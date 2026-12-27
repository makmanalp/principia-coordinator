"""Coda: replay of the numerical certificate of alfredrossi n-af6e8373f4 §3 (Decimal 60 digits)."""
from decimal import Decimal as D, getcontext
getcontext().prec = 60
ln2, ln3 = D(2).ln(), D(3).ln(); beta = ln3 / ln2
m = {2: 2 * beta - 3, 3: 2 - beta}; a = {2: D("0.7939") * ln2, 3: D("0.7565") * ln3}; b = {2: D(1), 3: 2 * ln2}
lnq = {2: ln2, 3: ln3}; h = 1000; ell = D("0.99999")
L = sum(m[q] * lnq[q] for q in (2, 3)); R = sum(m[q] * a[q] for q in (2, 3)); c = ln3 / (D("2.537") * D("1.000001"))
def T(i, v, t):
    w = 1 - D(i) / h
    return sum(m[q] * (v * (lnq[q] - b[q] * (1 - D(1) / q)) + w * (1 + q * (q - 1) * ((v * b[q] - t * ell * a[q]) / w).exp()).ln()) for q in (2, 3))
print(f"L = {float(L):.7f} (<= .5737484), R = {float(R):.7f} (<= .4384457), c = {float(c):.7f} (>= .4330355)")
t = D("0.6"); T776 = T(776, D(0), t)
br = t * R + T776 - (1 - D("0.630") * (1 - t)) * c
print(f"T_776(0,.6) = {float(T776):.7f} (<= .0607778); bracket = {float(br):.9f} (<= -.000065334)")
rows = [(640, 660, "0.301", 2332138, 2146728), (660, 680, "0.281", 2036745, 1855811), (680, 700, "0.264", 1766770, 1591250),
        (700, 720, "0.251", 1526743, 1357498), (720, 740, "0.241", 1310766, 1148896), (740, 760, "0.236", 1127012, 973191), (760, 776, "0.236", 973191, 856222)]
F = D("0.640") * L
for lo, hi, vs, tl, tr in rows:
    v = D(vs)
    el, er = T(lo, v, D(1)), T(hi, v, D(1))
    for i in range(lo, hi):
        F = F + (F + R - 2 * c + T(i, v, D(1))) / (h * v)
    print(f"{lo}-{hi} v={vs}: 1e7*T at ends = {float(el*10**7):.1f} / {float(er*10**7):.1f} (claimed <= {tl} / {tr}); F_{hi} = {float(F):.10f}")
print(f"F_776 = {float(F):.10f}; c - F_776 = {float(c - F):.10f} (claimed >= .0000795426)")
