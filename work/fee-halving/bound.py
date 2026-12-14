#!/usr/bin/env python3
"""Per stage: the least phi with (measure of buyers that admit SOME first hop of slope ratio <= phi) >= 1.
Below that phi no Sheet-format table exists whose calls all have slope ratio <= phi.  Uses ./firsthop (DP)."""
import subprocess, sys, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def ep(c, K):
    o = 0
    for _ in range(K): o += c & 1; c = T(c)
    return c, o
LAM = 5.128; RATE = 0.96596
def run(g, y0, x0, h, mmax):
    out = subprocess.run([HERE + "/firsthop", str(g), str(y0), str(x0), str(h), str(mmax)], capture_output=True, text=True, check=True).stdout
    return [(int(a), int(b), float(c)) for a, b, c in (l.split() for l in out.splitlines())]
def stage(name, K, v0, tgt, mmax=600, which="first"):
    y, ov = ep(v0, K); y2, ov2 = ep(9 * v0 - 1, K); x, od = ep(tgt, K); x2, od2 = ep(9 * tgt - 1, K)
    if which == "first": g, yb = 2 + ov, y
    else: g, yb = 4 + ov2, y2
    items = []
    for (xb, h, arm) in ((x, 2 + od, "low"), (x2, 4 + od2, "up")):
        for (m, d, meas) in run(g, yb, xb, h, mmax):
            items.append((m - d * math.log2(3), meas, m, d, arm))
    items.sort()
    cum = 0.0; phi = None; small = {}
    marks = {b: 0 for b in (0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14)}
    for (lg, meas, m, d, arm) in items:
        for b in marks:
            if lg <= b + 1e-12: marks[b] += meas
        cum += meas
        if phi is None and cum >= 1.0: phi = lg
    # rigorous tail (words longer than mmax), valid for ratios <= 2^8 : Chernoff, both arms
    tail = sum(LAM ** (8 / math.log2(3) + (h - g)) * RATE ** (mmax + 1) / (1 - RATE) * 3.0 ** (g - h)
               for h in (2 + od, 4 + od2))
    print(f"{name:28s} {which:5s} K={K} v0={v0} tgt={tgt} label 3^{g} arms 3^{2+od},3^{4+od2} | "
          f"measure with ratio<=1:{marks[0]:.4f} <=2:{marks[1]:.4f} <=4:{marks[2]:.4f} <=16:{marks[4]:.4f} <=256:{marks[8]:.4f} "
          f"| least phi with measure>=1: 2^{phi:.2f} | tail(m>{mmax},ratio<=256) <= {tail:.2e}")
    import json
    print("JSON " + json.dumps(dict(stage=name, which=which, K=K, label_exp=g, arm_exps=[2 + od, 4 + od2], least_log2phi=round(phi, 3), tail256=tail, measure_at_log2phi={str(b): v for b, v in marks.items()})))
    return marks, phi
if __name__ == "__main__":
    ST = [("half 0->2 mod 4", 7, 82, 658), ("quarter 6->2 mod 8", 8, 1810, 658), ("eighth 2->10 mod 16", 9, 658, 2962),
          ("sixteenth 10->26 mod 32", 10, 2962, 7570), ("core 58->26 mod 64", 11, 82 + 288 * 58, 7570)]
    for k in range(7, 7 + int(sys.argv[1]) if len(sys.argv) > 1 else 7):
        ST.append((f"(tower) {26+2**(k-1)}->26 mod 2^{k}", k + 5, 82 + 288 * (26 + 2 ** (k - 1)), 7570))
    for s in ST:
        stage(*s, which="first")
        stage(*s, which="last")
