"""Coda: checks for alfredrossi 08b54678 (stdlib). Additive energy mod 2^B, E(S)=#{a-b=c-d}.
(i) q>=2 split: A'={3^-1(4y-1)}, C'={3^-1(4y-f)}, f in {2,4}: E(A'uC') <= E(A')+E(C')+4 sqrt(E(A')E(C')) (sum patterns vanish mod 4).
(ii) q=1 split: A'={3^-1(2y-1): y in A}, C'={3^-1(2y-2): y in C, y even}: E(A'uC') <= E(A')+E(C')+sqrt(24 E(A')E(C')).
(iii) the induction arithmetic for size and energy."""
import math, random
def energy(S, mod):
    r = [0] * mod
    S = list(S)
    for a in S:
        for b in S: r[(a - b) % mod] += 1
    return sum(x * x for x in r)
random.seed(11)
B = 9; mod = 1 << B; inv3 = pow(3, -1, mod)
worst = {"q2": 0.0, "q1": 0.0}; n = 0
for _ in range(3000):
    A = random.sample(range(mod), random.randint(1, 40)); C = random.sample(range(mod), random.randint(1, 40))
    f = random.choice((2, 4))
    Ap = {inv3 * (4 * y - 1) % mod for y in A}; Cp = {inv3 * (4 * y - f) % mod for y in C}
    if Ap & Cp: continue
    eA, eC, eU = energy(Ap, mod), energy(Cp, mod), energy(Ap | Cp, mod)
    worst["q2"] = max(worst["q2"], eU / (eA + eC + 4 * math.sqrt(eA * eC)))
    Ce = [y for y in C if y % 2 == 0] or [0]
    Ap = {inv3 * (2 * y - 1) % mod for y in A}; Cp = {inv3 * (2 * y - 2) % mod for y in Ce}
    eA, eC, eU = energy(Ap, mod), energy(Cp, mod), energy(Ap | Cp, mod)
    worst["q1"] = max(worst["q1"], eU / (eA + eC + math.sqrt(24 * eA * eC)))
    n += 1
print(f"random set pairs: {n}; max ratio LHS/RHS: q>=2 {worst['q2']:.4f}, q=1 {worst['q1']:.4f} (<= 1 means the bound held)")
# without the mod-4 separation (q>=2), the 4-pattern bound can fail: test sets of the same parity
bad = 0
for _ in range(2000):
    A = random.sample(range(0, mod, 2), random.randint(2, 30)); C = random.sample(range(1, mod, 2), random.randint(2, 30))
    eA, eC, eU = energy(A, mod), energy(C, mod), energy(set(A) | set(C), mod)
    if eU > eA + eC + 4 * math.sqrt(eA * eC) + 1e-9: bad += 1
print(f"control (only mod-2 separation): 4-pattern bound fails in {bad}/2000 cases")
# induction arithmetic
print("size q=1: (3/2)*2^(d-1)*(3/4)^(J+a-1) / (2^d (3/4)^(J+a)) =", (1.5 / 2) / 0.75)
print("energy q=1: (19/6)*6^(d-1)*(19/36)^(J+a-1) / (6^d (19/36)^(J+a)) =", (19 / 6 / 6) / (19 / 36))
print("energy q=2: 6*6^(d-1)/6^d =", 1.0)
H = lambda p: -p * math.log2(p) - (1 - p) * math.log2(1 - p)
print("tiling cost log3 per h: %.5f (<= .0025)" % (H(1e-4) / math.log2(3) + 15e-4))
e = .500005 * ((.04 + .99 * 1.91176) / 2 + 9 * .0025); print("exponent %.6f (< .49442: %s)" % (e, e < .49442))
print("2.00001(.01+.99*.49442) = %.6f (< .999)" % (2.00001 * (.01 + .99 * .49442)))
