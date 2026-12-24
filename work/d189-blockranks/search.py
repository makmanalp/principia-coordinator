"""Offset search for the four-row block certificate: offsets (0,1,beta,gamma)
mod 3^7.  Stage 1: every beta<=gamma mod 243 on the 5-block.  Stage 2: all 81
lifts mod 2187 of the best stage-1 classes, both blocks.  Stage 3: random
pairs mod 2187 (seed 189), both blocks.  Prints alpha* (certificate, worst
case over word laws) and alpha_floor (four independent uniform rows).
usage: pypy3 -I search.py OUT.tsv [top=25] [rand=1200]
"""
from __future__ import annotations

import random
import sys
import time

sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
import fib4  # noqa: E402


def both(b: int, g: int) -> tuple[float, float, float]:
    r = fib4.report(b, g)
    hs, terms = r["hist"], r["terms"]
    return fib4.alpha_star(hs), fib4.floor_alpha(terms), fib4.coefficient(hs, 0.375)


def main() -> None:
    out = open(sys.argv[1], "w")
    top = int(sys.argv[2]) if len(sys.argv) > 2 else 25
    nrand = int(sys.argv[3]) if len(sys.argv) > 3 else 1200
    t0 = time.time()
    s1 = []
    for b in range(243):
        for g in range(b, 243):
            cnt, _, _ = fib4.fibers(5, b, g, want_mass=False)
            s1.append((0.4 * fib4.log3Z(fib4.hist(cnt), 0.4), b, g))
        if b % 27 == 0:
            print(f"stage1 beta={b} t={time.time() - t0:.0f}s", flush=True)
    s1.sort()
    for v, b, g in s1:
        out.write(f"S1\t{b}\t{g}\t{v:.6f}\n")
    out.flush()
    ref = [v for v, b, g in s1 if (b, g) == (3, 7)][0]
    print(f"stage1 done: {len(s1)} classes; best {s1[:5]}; (3,7) value {ref:.6f} rank {sum(v < ref for v, _, _ in s1)}; median {s1[len(s1) // 2][0]:.6f}", flush=True)
    best = (0.0, 0, 0)
    for v, b, g in s1[:top]:
        for i in range(9):
            for j in range(9):
                bb, gg = b + 243 * i, g + 243 * j
                a, fl, c = both(bb, gg)
                out.write(f"S2\t{bb}\t{gg}\t{a:.6f}\t{fl:.6f}\t{c:.6f}\n")
                best = max(best, (a, bb, gg))
        out.flush()
        print(f"stage2 class ({b},{g}) best so far {best} t={time.time() - t0:.0f}s", flush=True)
    rng = random.Random(189)
    rb = (0.0, 0, 0)
    vals = []
    for _ in range(nrand):
        bb, gg = rng.randrange(2187), rng.randrange(2187)
        a, fl, c = both(bb, gg)
        out.write(f"S3\t{bb}\t{gg}\t{a:.6f}\t{fl:.6f}\t{c:.6f}\n")
        rb = max(rb, (a, bb, gg))
        vals.append(a)
    vals.sort()
    print(f"stage3 random {nrand}: best {rb}; median alpha* {vals[len(vals) // 2]:.6f}; min {vals[0]:.6f}", flush=True)
    print(f"BEST stage2 {best}  t={time.time() - t0:.0f}s", flush=True)


if __name__ == "__main__":
    main()
