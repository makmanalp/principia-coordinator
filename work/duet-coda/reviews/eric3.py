"""Coda: replay of erichou d9a9154d mask transfer (uncapped rows), numpy floats.
z,y in {0,1,2}^4; T_a f(z) = max_r sum_{y: y_i <= z_i + a, c(y1)+c(y2)-c(y3)-c(y4) = r mod 3} f(y);
V(z) = p^{sum z} q^{8-sum z}; iterate g = d^{2-a} T_a f for a in -2..2, keep coordinatewise-maximal vectors."""
import itertools, math
import numpy as np
Z = list(itertools.product(range(3), repeat=4))
def run(cfun, d, p, q, A, depth=48, label=""):
    c = [cfun(x) for x in range(3)]
    M = {}
    for a in range(-2, 3):
        for r in range(3):
            Mat = np.zeros((81, 81))
            for zi, z in enumerate(Z):
                for yi, y in enumerate(Z):
                    if all(y[k] <= z[k] + a for k in range(4)) and (c[y[0]] + c[y[1]] - c[y[2]] - c[y[3]]) % 3 == r:
                        Mat[zi, yi] = 1
            M[a, r] = Mat
    V = np.array([p ** sum(z) * q ** (8 - sum(z)) for z in Z], dtype=float)
    front = [V.copy()]; worst = 0.0; sizes = {}
    scale = d * d * A
    for k in range(1, depth + 1):
        new = []
        for f in front:
            for a in range(-2, 3):
                g = (d ** (2 - a)) * np.max(np.stack([M[a, r] @ f for r in range(3)]), axis=0) / scale
                new.append(g)
        # prune dominated (with tolerance)
        new.sort(key=lambda v: -v.sum())
        keep = []
        for v in new:
            if not any(np.all(v <= w * (1 + 1e-12)) for w in keep): keep.append(v)
        front = keep
        worst = max(worst, max(float(np.max(v / V)) for v in front))
        if k % 12 == 0: sizes[k] = len(front)
        if k == depth: print(f"   depth {k}: max ratio = {max(float(np.max(v / V)) for v in front):.6f}")
    print(f"{label}: frontier sizes at 12,24,36,48 = {[sizes[k] for k in (12,24,36,48)]}; max ratio to (d^2 A)^k V over all depths = {worst:.6f}")
run(lambda x: x % 3, 20, 2, 1, 43 / 25, label="spacing 2 (20,2,1,43/25)")
run(lambda x: pow(2, x, 3), 7, 5, 3, 3, label="spacing 1 (7,5,3,3)")
L3 = math.log(3)
for s, d, A in ((2, 20, 43 / 25), (1, 7, 3)):
    rate = math.log(A) / L3 + .585 / s * math.log(d) / L3
    print(f"spacing {s}: rate log3(A) + (.585/s) log3 d = {rate:.5f}; exponent 1-(3-rate)*.9999/3 = {1-(3-rate)*.9999/3:.5f}")
