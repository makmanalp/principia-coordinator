"""Negative controls for check_prices.py (the checker must be able to fail), and the buyer-side arithmetic of the
Shield premise for the (2,23) class.  Own code.  usage: python3 -I controls.py USED_TSV OUTDIR"""
import os
import subprocess
import sys

used, out = sys.argv[1], sys.argv[2]
here = os.path.dirname(os.path.abspath(__file__))
A, S = 35829795024658, 2**29 * 3**11
rows = [l.rstrip("\n").split("\t") for l in open(used) if not l.startswith("#")][:200]


CY = {int(w[0]): int(w[3]) for w in rows}  # claimed class slope y of each helper


def mut(name, f):
    p = os.path.join(out, "ctl_%d.tsv" % abs(hash(name)))
    with open(p, "w") as fo:
        for w in rows:
            X, Y = f(int(w[0]), int(w[1]))
            fo.write("\t".join([str(X), str(Y)] + w[2:]) + "\n")
    r = subprocess.run([sys.executable, "-I", os.path.join(here, "check_prices.py"), os.path.join(here, "catalogue_rebuilt.tsv"),
                        os.path.join(here, "raised.tsv"), p, str(A), "2^29*3^11", os.devnull], capture_output=True, text=True)
    ok = [l for l in r.stdout.splitlines() if l.strip().startswith("ok ")]
    print("%-28s %s" % (name, " | ".join(l.strip() for l in r.stdout.splitlines()[1:])))
    os.remove(p)
    return not ok


res = [
    mut("X+2304", lambda X, Y: (X + 2304, Y)),
    mut("X + y/2 (half class step)", lambda X, Y: (X + CY[X] // 2, Y)),
    mut("Y = y/2 (coarser than class)", lambda X, Y: (X, CY[X] // 2)),
    mut("Y=2304 (slope too coarse)", lambda X, Y: (X, 2304)),
    mut("X into 6010930 mod 9437184", lambda X, Y: (X - X % 9437184 + 6010930, Y)),
    mut("Y = 2^30 S + 2304", lambda X, Y: (X, (S << 30) + 2304)),
    mut("X = 2^30 A + (X mod Y)", lambda X, Y: ((A << 30) + ((X - (A << 30)) % Y), Y)),
]
print("controls rejected (no row passes):", sum(res), "of", len(res))
# legitimately priced shifts (must still pass: a sanity check that the checker is not over-strict)
print("positive: X + Y/2 still in class:", mut("X+Y/2 (half slope step)", lambda X, Y: (X + Y // 2, Y)) is False)
# buyer side
B = lambda s: A + S * s
print("B(s) = 605694488338 + 2^29*3^8*(10+27 s):", A == 605694488338 + 2**29 * 3**8 * 10 and S == 2**29 * 3**8 * 27)
print("chart class: A % 18345885696 =", A % 18345885696, "(want 280260370); S % 18345885696 =", S % 18345885696)
print("B = 82 mod 576:", A % 576 == 82 and S % 576 == 0)
rho = 10224495779
u0, us = (A - 82) // 576, S // 576
print("on the (2,23) row (u = rho + 2^22 mod 2^23):", (u0 - rho - 2**22) % 2**23 == 0 and us % 2**23 == 0)
