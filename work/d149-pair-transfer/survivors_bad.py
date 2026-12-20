"""Bad density carried by the survivors of the pair chain (worlds 3x-1, 3x+5, and 3x+1 as a zero check).
For a column pair P = 2^k n + r, Q = 2^k n + r' and j: among n < 2^j,
  surv = s_j 2^j   (classes n mod 2^j on which the two forms have not merged; exact DP, pairchain.surv_rel)
  b10, b01 = #{n : f(Pn)=1, f(Qn)=0}, #{n : f(Pn)=0, f(Qn)=1},  f = [orbit reaches 1] in the world.
Every bad n is a survivor, so (b10+b01)/surv <= 1.   Usage: python3 survivors_bad.py D K R1 R2 JMAX"""
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from pairchain import column_form, rel_of, surv_rel  # noqa: E402

d, k, r1, r2, jmax = (int(x) for x in sys.argv[1:6])
lim = 2 ** (k + jmax)
lab = bytearray(lim)
for x in range(1, lim):
    y, steps, seen = x, 0, None
    while True:
        y = y // 2 if y % 2 == 0 else (3 * y + d) // 2
        steps += 1
        if y <= x:
            break
        if steps > 2000:  # an orbit that enters a cycle lying above x (3x+5: x = 11, 171, 187)
            if seen is None:
                seen = set()
            if y in seen:
                break
            seen.add(y)
    if y > x:
        lab[x] = 1 if 1 in seen else 0
    else:
        lab[x] = (1 if x == 1 else 0) if y == x else lab[y]
s0 = rel_of(column_form(k, r1, d), column_form(k, r2, d))
sr = surv_rel(s0, jmax, d)[0]
dens = sum(lab) / lim
print(f"world 3x{d:+d} pair ({k}; {r1}, {r2}) rel {s0}; density of f=1 below 2^{k + jmax}: {dens:.4f}")
print("| j | s_j | b10/2^j | b01/2^j | (b10+b01)/surv | sqrt(j)*(b10+b01)/2^j |")
b10 = b01 = 0
n = 0
for j in range(1, jmax + 1):
    while n < 2**j:
        a, b = lab[2**k * n + r1], lab[2**k * n + r2]
        if a and not b:
            b10 += 1
        elif b and not a:
            b01 += 1
        n += 1
    if j % 2 == 0 and j >= 8:
        print(f"| {j} | {sr[j] / 2**j:.4f} | {b10 / 2**j:.4f} | {b01 / 2**j:.4f} | {(b10 + b01) / sr[j]:.4f} | {j**0.5 * (b10 + b01) / 2**j:.3f} |")
