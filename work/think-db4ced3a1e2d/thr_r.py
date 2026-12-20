"""Check, over a box: 4-phase gain > 0 (h>=k) <=> gamma*(2^(h-k)-1) < 2*(1-2^-r)  [=> direction tested;
<= direction tested at k=1 where it is proved]."""
from fractions import Fraction as F
import sys
sys.path.insert(0, ".")
from dp import run  # noqa: E402

R, K, H = map(int, sys.argv[1:4])
gs = [F(1, 200), F(1, 50), F(1, 20), F(1, 7), F(1, 4), F(2, 7), F(2, 5), F(1, 2), F(3, 5), F(13, 20), F(2, 3), F(7, 10), F(3, 4), F(8, 9), F(26, 27), F(199, 200)]
tot = viol = conv_k1_bad = cases = 0
for g in gs:
    for r, k, h, _, gain in run(g, R, K, H):
        if h < k:
            continue
        cases += 1
        cond = g * (2 ** (h - k) - 1) >= 2 * (1 - F(1, 2 ** r))
        if cond and gain > 0:
            viol += 1
            print("VIOLATION", g, r, k, h, gain)
        if k == 1 and not cond and r + h >= 3 and gain <= 0:
            conv_k1_bad += 1
            print("k=1 necessity fails", g, r, k, h)
print(f"cases h>=k: {cases}; sufficiency violations: {viol}; k=1 necessity failures: {conv_k1_bad}")
