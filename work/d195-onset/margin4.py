"""Margin of the four-rank block count of n-141b239d75 as a function of alpha (floats; data = the
fiber histograms printed in that note, section 4; no enumeration is redone here).

coefficient(alpha) = alpha * sum_l f_l * log_3 Z_l(1/alpha),  Z_l(t) = sum_s N_s s^(1+t),
f_5 = 7a - 11, f_7 = 8 - 5a, a = log_2 3.   margin = 1 - coefficient.
"""
import math

H5 = [13387, 9655, 7863, 4723, 2024, 930, 262, 79, 29, 1]
H7 = [772858, 610421, 507607, 348379, 185904, 114872, 54881, 30462, 13372, 6554, 2601, 1344, 392, 129, 75, 11, 5, 1]
a = math.log(3) / math.log(2)
f5, f7 = 7 * a - 11, 8 - 5 * a


def logZ(h, t):
    # log_3 sum N_s s^(1+t), computed stably
    m = max(math.log(n) + (1 + t) * math.log(s + 1) for s, n in enumerate(h))
    return (m + math.log(sum(math.exp(math.log(n) + (1 + t) * math.log(s + 1) - m) for s, n in enumerate(h)))) / math.log(3)


print("words", sum((s + 1) * n for s, n in enumerate(H5)), sum((s + 1) * n for s, n in enumerate(H7)))
print("alpha  coefficient  margin   log10 K0 if error budget E = 60 / 100 / 150 trits")
for al in (0.02, 0.05, 0.09, 0.105, 0.15, 0.1729, 0.2, 0.25, 0.3, 0.33, 0.35, 0.36, 0.37, 0.375, 0.38):
    c = al * (f5 * logZ(H5, 1 / al) + f7 * logZ(H7, 1 / al))
    mg = 1 - c
    row = "  ".join(f"{E / mg * math.log10(3):10.0f}" if mg > 0 else "       n/a" for E in (60, 100, 150))
    print(f"{al:6.4f}  {c:9.5f}  {mg:8.5f}   {row}")
