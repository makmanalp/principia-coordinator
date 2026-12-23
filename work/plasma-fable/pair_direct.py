#!/usr/bin/env python3
"""Direct integer experiment for the pair (n, 3n), n uniform in [2^b, 2^(b+1)) (3x+1, shortcut T).
Records: Pr[orbits never at the same site at the same time before reaching the 1-2 cycle] ("no synchronous meeting"),
Pr[no meeting with equal adjusted counts], and Pr[f_13 differs], Pr[f_5 differs].  Stdlib; exact integers.
Compare with the fair experiment survival at the same number of steps (tie_constant.py).
Usage: python3 -I pair_direct.py [b] [samples]"""
from __future__ import annotations
import random, sys

def run(n: int) -> tuple[bool, bool, int, int, int, int]:
    x, y = n, 3 * n
    dd = 1
    fx5 = fy5 = fx13 = fy13 = 0
    met_site = met_sync = False
    t = 0
    while not (x <= 2 and y <= 2):
        if x == 5: fx5 = 1
        if y == 5: fy5 = 1
        if x == 13: fx13 = 1
        if y == 13: fy13 = 1
        if x == y and x > 2:
            met_site = True
            if dd == 0:
                met_sync = True
        px, py = x & 1, y & 1
        x = (3 * x + 1) >> 1 if px else x >> 1
        y = (3 * y + 1) >> 1 if py else y >> 1
        dd += py - px
        t += 1
    return met_site, met_sync, fx5 != fy5, fx13 != fy13, t, 0

def main() -> None:
    b = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    s = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
    rng = random.Random(11)
    a = [0, 0, 0, 0]; tt = 0
    for _ in range(s):
        r = run(rng.randrange(1 << b, 1 << (b + 1)))
        a[0] += not r[0]; a[1] += not r[1]; a[2] += r[2]; a[3] += r[3]; tt += r[4]
    print(f"b={b} samples={s}: Pr[no same-site meeting above 2]={a[0]/s:.3f}  Pr[no synchronous equal-count meeting]={a[1]/s:.3f}"
          f"  Pr[f5 differs]={a[2]/s:.4f}  Pr[f13 differs]={a[3]/s:.4f}  mean steps={tt/s:.0f}")

if __name__ == "__main__":
    main()
