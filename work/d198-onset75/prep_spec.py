"""Tables for spec.c (exploration, floats): the pair predictor's exact normaliser.

Reduced operator of the pair (A older, B newer) on functions xi of z in (Z/243)^2:
    (H_AB xi)(z) = L_A(z)^(-t) * sum_{B-fibers C} xi(z_B(C)) * h_C(z),
    h_C(z) = sum_{d in D_C} T_C(z + d)^t,   T_C(y) = sum_{d' in D_C} L_A(y - d'),
D_C the multiset of d_B(v) over the fiber (h_C depends only on its translation class), z_B(C) = 2^(-t_B) C mod 243.
The chain sum 1^T W ... W 1 of n-f892b33831 s.3 equals, up to bounded end factors, 1^T H ... H 1.
Writes classes<l>.bin: int32 nclass; per class: m, m offsets (d3*243+d7), nz, nz pairs (z', multiplicity);
sizes<l>.bin: for each z the number of fibers of each size s < 19 sitting at z.
usage: python3 -I prep_spec.py W5.bin W7.bin OUTDIR
"""
from __future__ import annotations

import os
import sys
from array import array
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "p402-overlap"))
import cert402 as c4  # noqa: E402

G = 243


def main() -> None:
    out = sys.argv[3]
    for l, path in ((5, sys.argv[1]), (7, sys.argv[2])):
        data = c4.load(path)
        inv = pow(2, -data["t"], G)
        cls: dict[tuple[int, ...], Counter[int]] = defaultdict(Counter)
        sizes = array("i", [0] * (G * G * 19))
        for c3, c7, ds in data["fibers"]:
            z = (inv * c3 % G) * G + inv * c7 % G
            cls[c4.canon(ds)][z] += 1
            sizes[z * 19 + len(ds)] += 1
        buf = array("i", [len(cls)])
        for ms, zs in cls.items():
            buf.append(len(ms))
            buf.extend(ms)
            buf.append(len(zs))
            for z, mult in zs.items():
                buf.extend((z, mult))
        with open(os.path.join(out, f"classes{l}.bin"), "wb") as fh:
            buf.tofile(fh)
        with open(os.path.join(out, f"sizes{l}.bin"), "wb") as fh:
            sizes.tofile(fh)
        print(l, "classes", len(cls), "ints", len(buf))


if __name__ == "__main__":
    main()
