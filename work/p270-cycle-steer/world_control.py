"""World control (docs/CONTROLS.md rows 1-3): genuine positive cycles of 3x+c, c in a list.
For every reachable two-block coding (stuck ones counted separately) check the world form
D | c * Delta(A,B) * N~_A, and that the broken input (dropping the factor c) fails somewhere.
Usage: python3 -I world_control.py"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import gcd
from stuck_identity import blk, delta, codings


def cycles(c: int, xmax: int = 3000):
    out, seen = [], set()
    for x0 in range(1, xmax):
        x, path = x0, []
        for _ in range(2000):
            if x in seen or x > 10**12:
                break
            path.append(x)
            x = x // 2 if x % 2 == 0 else (3 * x + c) // 2
            if x in path:
                cyc = path[path.index(x):]
                m = min(cyc)
                if gcd(m, c) == 1:  # skip c-multiples (images of 3x+1/c' cycles)
                    w, y = "", m
                    while True:
                        w += "1" if y % 2 else "0"
                        y = y // 2 if y % 2 == 0 else (3 * y + c) // 2
                        if y == m:
                            break
                    out.append((m, w))
                break
        seen.update(path)
    return sorted(set(out))


tot = stuck = bad = broken_fail = ncyc = 0
for c in (5, 7, 11, 13, 37, 233):
    for m, w in cycles(c):
        s, k, r = blk(w)
        d = 2**s - 3**k
        if d <= 0:
            continue
        ncyc += 1
        for a, b, rot, lens in codings(w):
            blocks = [a + b * n for n in lens]
            ss = [blk(p)[0] for p in blocks]; ks = [blk(p)[1] for p in blocks]
            na = sum(2**sum(ss[1:j + 1]) * 3**sum(ks[j + 1:]) for j in range(len(blocks)))
            dl = delta(a, b)
            tot += 1
            stuck += len(set(lens)) >= 3
            if (c * dl * na) % d:
                bad += 1
            if (dl * na) % d:
                broken_fail += 1
print(f"worlds 3x+c, c in (5,7,11,13,37,233): {ncyc} positive cycles (min coprime to c), "
      f"{tot} codings ({stuck} stuck); world form D | c*Delta*N~A fails {bad}; "
      f"broken form D | Delta*N~A (factor c dropped) fails {broken_fail}")
