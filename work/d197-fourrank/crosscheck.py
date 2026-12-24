"""Float cross-check of onset.py, written separately from the row inequality (no intervals).
For log_3 K = x on a grid: least W with 5W + 2 floor(W phi) >= (1+alpha) x + nu, R = ceil(W alpha/(1+alpha)),
t = 1/alpha (then also the best R within 3 of it, t = (W-R)/R), and the margin  log_3 G - [log_3(W+1) + c(mu_3) + c(mu_7) + R Lbar].  Prints the last grid
point with a non-positive margin.  `python3 -I crosscheck.py`"""
import json
import math
import os

H = {int(k): v["hist"] for k, v in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "fibers.json"))).items()}
a = math.log2(3)
phi = (8 - 5 * a) / (2 * a - 3)
l3 = lambda v: math.log(v) / math.log(3)  # noqa: E731


def logZ(l, t):
    return l3(sum(n * (s + 1) ** (1 + t) for s, n in enumerate(H[l])))


def c(mu):
    return (1 + mu) * l3(1 + mu) - mu * l3(mu)


def margin(alpha, x, C=1.0, adaptive=False):
    d0 = (2 / 3) * math.log(2) / C          # D_0 <= d0 K^(1+alpha)
    need = (1 + alpha) * x + l3(2 * d0)
    W = max(1, int(need / (5 + 2 * phi)) - 2)
    while 5 * W + 2 * math.floor(W * phi) < need:
        W += 1
    r0 = math.ceil(W * alpha / (1 + alpha) - 1e-12)
    best = -1e99
    for R in ([r0] if not adaptive else range(max(1, r0 - 3), min(W, r0 + 3) + 1)):
        t = 1 / alpha if not adaptive else (W - R) / R
        k = 5 * R + 2 * math.floor(R * phi)
        lbar = (1 - phi) * logZ(5, t) + phi * logZ(7, t)
        out = x + l3(2 * a - 3) - l3(W + 1) - R * lbar
        for b in (3, 21):
            out -= c(b * d0 * 3 ** (alpha * x - k) / (2 * a - 3))
        best = max(best, out)
    return best


for adaptive in (False, True):
    for alpha in (0.3, 1 / 3, 0.37, 0.375):
        last_bad = None
        x = 20.0
        top = 30000.0
        while x < top:
            if margin(alpha, x, adaptive=adaptive) <= 0:
                last_bad = x
            x += 0.01 if x < 3000 else 0.05
        print(f"{'best R near W alpha/(1+alpha)' if adaptive else 'fixed t = 1/alpha':30s} alpha {alpha:.4f}: last grid x with margin <= 0: "
              f"{last_bad:.2f}  (log10 K = {last_bad * math.log10(3):.1f})")
