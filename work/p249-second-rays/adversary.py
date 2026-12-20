"""Greedy adversary: extend a model trunk excursion by excursion, keeping launch 0 clean (no strictly longer word from
-1 to any trunk point).  Heights forced upward: excursion i draws H from [H0 + step*i, H0 + step*i + width], k = ceil(u*H).
python3 -I adversary.py X H0 step width umin umax tries seed      (3x+1; only new points are checked each time)"""
import sys, os, random, math, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as R
from greedy import words_to
from gains import gap

X, H0, step, width = (int(v) for v in sys.argv[1:5])
umin, umax = float(sys.argv[5]), float(sys.argv[6])
tries, seed = int(sys.argv[7]), int(sys.argv[8])
rnd = random.Random(seed)
spec, x, t = [], R(-1), 0
rejected = []
t0 = time.time()
for i in range(X):
    lo = H0 + step * i
    ok = False
    rej = []
    for _ in range(tries):
        H = rnd.randint(lo, lo + width)
        k = math.ceil(rnd.uniform(umin, umax) * H)
        xx, tt, clean = x, t, True
        for e in gap(H, 3) + [1] * k:
            tt += 1
            xx = (3 * xx + 1) / 2 ** e
            if words_to(xx, 3, 1, nmin=tt + 1):
                clean = False
                break
        if clean:
            spec.append((H, k)); x, t = xx, tt; ok = True
            break
        rej.append(H)
    rejected.append(rej)
    print(f"excursion {i}: {'accepted ' + str(spec[-1]) if ok else 'NO clean extension'}; rejected heights {rej}; "
          f"trunk length {t}, denominator bits {x.denominator.bit_length()}, {time.time() - t0:.0f}s", flush=True)
    if not ok:
        break
