"""Long-time Monte Carlo of the relative pair chain (imports pairchain.rel_children).
Usage: python3 mc_long.py D H0 B0 JMAX SAMPLES SEED
Prints survival at marks, the share of steps with b odd, visits to h=0, and a histogram of log3(U+1) at h<=1."""
import math
import random
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from pairchain import rel_children  # noqa: E402

d, h0, b0, jmax, samples, seed = (int(x) for x in sys.argv[1:7])
rng = random.Random(seed)
marks = [m for m in (16, 64, 256, 1024, 4096, 16384, 65536) if m <= jmax]
alive = [0] * len(marks)
odd_steps = tot_steps = zero_visits = 0
hmax_hist: dict[int, int] = {}
for _ in range(samples):
    s = (h0, b0)
    t_abs = None
    for j in range(1, jmax + 1):
        if s[1] & 1:
            odd_steps += 1
        tot_steps += 1
        s = rel_children(s, d)[rng.getrandbits(1)]
        if s[0] == 0:
            zero_visits += 1
            if s[1] == 0:
                t_abs = j
                break
    for i, m in enumerate(marks):
        if t_abs is None or t_abs > m:
            alive[i] += 1
print(f"world 3x{d:+d} start ({h0},{b0}) samples {samples} seed {seed}")
print("marks      ", marks)
print("survival   ", [round(a / samples, 4) for a in alive])
print("s*sqrt(j)  ", [round(a / samples * math.sqrt(m), 3) for a, m in zip(alive, marks)])
print("s*log2(j)  ", [round(a / samples * math.log2(m), 3) for a, m in zip(alive, marks)])
print(f"share of steps with b odd {odd_steps / tot_steps:.4f}; visits to h=0 per 1000 steps {1000 * zero_visits / tot_steps:.2f}")
