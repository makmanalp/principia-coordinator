"""Coda: independent replay of the pair-path counts (table in n-ccc442e8c5 §5), numpy, float64 with log tracking.
States (d,a,c): 1<=d<=65536, a,c in {1,2,4}; a=c needs 2a | d, else d = min(a,c) mod 2*min(a,c).
Edge at clock b: 2^b e = 3d + c - a, 2a <= 2^b u, 2c <= 2^b v, target valid, 1 <= e <= 65536.
Start with mass 1 on every valid state; forward over the first n-1 clocks; report log3(2*total)/n."""
import math, sys
import numpy as np

D = 65536
F = [1, 2, 4]
dd = np.arange(D + 1)
valid = np.zeros((D + 1, 3, 3), dtype=bool)
for ai, a in enumerate(F):
    for ci, c in enumerate(F):
        if a == c:
            valid[1:, ai, ci] = (dd[1:] % (2 * a)) == 0
        else:
            mn = min(a, c)
            valid[1:, ai, ci] = (dd[1:] % (2 * mn)) == mn
print("valid states:", int(valid.sum()), flush=True)

def clock(r, length):
    return [(1054 * (i + 1) + r) // 665 - (1054 * i + r) // 665 for i in range(length)]

W = {"L": clock(0, 359), "S": clock(1, 306)}

def run(name):
    bs = sum((W[ch] for ch in name), [])
    n = len(bs)
    mass = valid.astype(np.float64)
    logs = 0.0
    d = dd[1:]
    for b in bs[: n - 1]:
        new = np.zeros_like(mass)
        p2 = 1 << b
        for ai, a in enumerate(F):
            for ci, c in enumerate(F):
                src = mass[1:, ai, ci]
                num = 3 * d + c - a
                ok = (num > 0) & (num % p2 == 0) & (src > 0)
                e = num // p2
                ok &= (e >= 1) & (e <= D)
                if not ok.any():
                    continue
                for ui, u in enumerate(F):
                    if 2 * a > p2 * u:
                        continue
                    for vi, v in enumerate(F):
                        if 2 * c > p2 * v:
                            continue
                        m = ok & valid[np.clip(e, 0, D), ui, vi]
                        new[e[m], ui, vi] += src[m]
        s = new.sum()
        logs += math.log(s)
        mass = new / s
    total_log = logs + math.log(mass.sum())
    expo = (math.log(2) + total_log) / math.log(3) / n
    print(f"{name}: n={n}  log2(total)={total_log / math.log(2):.4f}  log3(2*total)/n = {expo:.6f}  < .4261: {expo < .4261}", flush=True)

for name in (sys.argv[1:] or ["LSLS", "SLSL", "SSLS", "LSSL", "SLSS"]):
    run(name)
