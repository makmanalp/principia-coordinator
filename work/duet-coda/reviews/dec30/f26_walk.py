"""Coda's replay of n-f26c76b19c sec.5 (alfredrossi), written from the note's text.
Walk on indices u = 320 e + r  <->  z = 2^e (1 + r/320). Even bit: u -> u - 320. Odd bit: z -> (z + 1/6)(3 X0 + 1)/(2 X0),
X0 = 2^21, rounded UP to the grid. Kill after a step to index <= 0. Start one word at index 0.
P_d = surviving count / 2^d; f(u) = counts at depth 220. Bound:
(1+1/X) W4 ( sum_{d=t-4}^{220} P_d + 2 sum_u (u+320) f(u) / (53 * 2^220) ) + (t+12)/X,  X = 2^t, t = 33, 71."""
from fractions import Fraction as F
import math
X0 = 2 ** 21
MUL = F(3 * X0 + 1, 2 * X0)
def val(u):
    e, r = divmod(u, 320)
    return F(2) ** e * (1 + F(r, 320))
def up_index(z):
    # smallest index i with val(i) >= z (z > 0)
    e = z.numerator.bit_length() - z.denominator.bit_length()
    while F(2) ** e > z: e -= 1
    while F(2) ** (e + 1) <= z: e += 1
    frac = z / F(2) ** e - 1                    # in [0,1)
    r = math.ceil(frac * 320)
    if r == 320: e, r = e + 1, 0
    return 320 * e + r
cache = {}
def odd(u):
    if u not in cache: cache[u] = up_index((val(u) + F(1, 6)) * MUL)
    return cache[u]
rises = [odd(u) - u for u in range(0, 320)]
print("largest odd rise over the 320 indices at e=0:", max(rises))
counts = {0: 1}
Pd = {}
for d in range(1, 221):
    nxt = {}
    for u, c in counts.items():
        for v in (u - 320, odd(u)):
            if v > 0: nxt[v] = nxt.get(v, 0) + c
    counts = nxt
    Pd[d] = F(sum(counts.values()), 2 ** d)
f = counts
tail = F(2 * sum((u + 320) * c for u, c in f.items()), 53 * 2 ** 220)
W4 = max(sum(F(1, h) for h in range(16, 32) if h % 3 != a) for a in range(3))
for t in (33, 71):
    X = F(2) ** t
    S = sum(Pd[d] for d in range(t - 4, 221))
    bound = (1 + 1 / X) * W4 * (S + tail) + (t + 12) / X
    print(f"t={t}: bound = {float(bound):.12f}")
print("W4 =", float(W4), " max index at depth 220:", max(f), " survivors at 220:", sum(f.values()))
# mean increment under fair bits at large e: (-320 + rise)/2
big = [odd(u) - u for u in range(320 * 60, 320 * 61)]
print("odd rise at e=60: max", max(big), " mean increment (fair bits) <=", (-320 + max(rises)) / 2)
