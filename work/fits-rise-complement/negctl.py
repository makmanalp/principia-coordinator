"""Negative control: the (58,3) class has depth exactly b1-5 = 44.  Changing trit 43 must kill the
contact; changing trit 44 (inside the class) must keep it, with the same cut point -3."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from factor_check import buyer, contacts, factor
N = 47; r = 107632307067542027431
for label, rr, d in (("same class", r, 44), ("trit 44 changed (inside class)", r + 3 ** 44, 45),
                     ("trit 43 changed (outside class)", (r + 3 ** 43) % 3 ** 44, 44),
                     ("trit 43 changed twice", (r + 2 * 3 ** 43) % 3 ** 44, 44)):
    k = buyer(N, rr, d)
    P, out = contacts(N, k, "max")
    first = sorted(out)[:1]
    print(f"{label:34s} contacts={len(out)}", [(j, p, factor(N, k, j, wd, y)["y2"], factor(N, k, j, wd, y)["depth"]) for j, p, wd, y in first])
