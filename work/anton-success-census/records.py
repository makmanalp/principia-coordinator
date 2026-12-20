"""Glide-record starts (3x+1): companion's last Z-good time vs x's glide and y's glide.

Run: python3 -I records.py"""

from __future__ import annotations

import importlib.util

spec = importlib.util.spec_from_file_location("census", __file__.replace("records.py", "census.py"))
assert spec and spec.loader
cen = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cen)

RECORDS = [703, 10087, 35655, 270271, 362343, 381727, 626331, 1027431, 1126015, 8088063, 13421671,
           20638335, 26716671, 56924955, 63728127, 217740015, 1200991791, 1827397567, 2788008987,
           12235060455, 898696369947, 2081751768559, 2674309547647]
print("x  gX  gY(companion)  lastgood  tile  share_success_cuts")
for x in RECORDS:
    r = cen.analyse(x, 3, 1, 1500)
    if r is None:
        print(x, "not eligible")
        continue
    print(x, r["gX"], r["gY"], r["lastgood"], r["tile"], f"{r['succ_frac']:.3f}")
