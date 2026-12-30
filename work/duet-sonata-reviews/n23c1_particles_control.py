# Control for the particle estimate: start from uniformly random residues (random integers below 3^60); the exact answer is the
# trit mean of H_n, which is 1 for every n. A drift away from 1 would show a defect of the estimator.
import random
def run(N, npart, seed):
    rng = random.Random(seed); P = [rng.randrange(3**60) for _ in range(npart)]; est = 1.0; out = []
    for n in range(1, N + 1):
        ws = [(1.0 if z % 3 == 1 else (2.0 if z % 3 == 2 else 0.0)) for z in P]
        mean = sum(ws)/npart; est *= mean; out.append(est)
        alive = rng.choices(P, weights=ws, k=npart); newP = []
        for z in alive:
            g = 2 if z % 3 == 1 else 1
            while rng.random() < 0.25: g += 2
            newP.append(((z << g) - 1)//3)
        P = newP
    return out
res = [run(40, 200000, s) for s in range(4)]
for n in (1, 8, 16, 24, 28, 32, 36, 40):
    xs = [r[n - 1] for r in res]; m = sum(xs)/4; se = (sum((x - m)**2 for x in xs)/12)**0.5
    print("n=%d: %.4f±%.4f" % (n, m, se), end="  ")
print()
