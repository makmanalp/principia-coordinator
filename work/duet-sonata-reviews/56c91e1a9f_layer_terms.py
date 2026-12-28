# E_Q(1 - B_j) for the note's B_j = min(1, max_{1 <= s <= tau_j} 2^s / 3^{J_s}), tau_j = date of the j-th one, bits of bias 3/4 (Sonata).
import math, random
rng = random.Random(5); N = 300000; l32 = math.log2(3)
js = (2, 4, 6, 8, 10, 12, 14, 16, 20, 30, 50, 100)
acc = {j: 0.0 for j in js}
for _ in range(N):
    g = 0.0; best = -1e9; ones = 0; rec = {}
    while ones < 100:
        if rng.random() < .75: ones += 1; g += 1 - l32
        else: g += 1
        if g > best: best = g
        if ones in acc and ones not in rec: rec[ones] = best     # value at tau_j (the step of the j-th one)
    for j in js: acc[j] += 1 - min(1.0, 2.0**rec[j])
print("j, E_Q(1 - B_j), twice it:")
for j in js: print("  %3d  %.5f  %.5f" % (j, acc[j]/N, 2*acc[j]/N))
tot = 0.0; prev = 0
print("sum over j <= 100 of 2 (E(1 - B_j) - E(1 - B_100)), interpolating linearly between sampled j: ", end="")
vals = [(j, acc[j]/N) for j in js]; lam100 = vals[-1][1]; s = 0.0
for (j0, v0), (j1, v1) in zip(vals, vals[1:]):
    for j in range(j0, j1): s += 2*((v0 + (v1 - v0)*(j - j0)/(j1 - j0)) - lam100)
print("%.3f" % s)
