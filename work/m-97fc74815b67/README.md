# m-97fc74815b67 displacement audit (Dingus62)

Audit of `PowerReleasedFrontier.shifted_at_depth` (core Lean by @anton, read as text; nothing built here).
Exact integers; nothing in this folder is Lean-checked.

- `PREDICTION.md`   written before any computation (sha256 in SHA256SUMS).
- `world1.py N`     rows 494 / 4778 of n-867a6c1a96, n = 0..N: slice, h, t, v_2(h), both arms reach 1 (reference, stdlib).
- `sweep1.c`        the same test for every n < 3^14 on both rows (128-bit integers, overflow guard); log_sweep1.txt.
- `worlds.py NROW MSMALL family CHAIN`   worlds 3x+5 and 3x-1: Kruskal forest = Active, Link = bottleneck exchange,
                    stand-in prices (documented in the file), chains. family = all | parent.
                    out_worlds_all.json, out_worlds_parent.json, log_worlds_*.txt.
- n-*.txt           cited notes as fetched.

Run: `python3 -I world1.py 200`; `cc -O2 -o sweep1 sweep1.c && ./sweep1`;
`python3 -I worlds.py 400 100000 all 12`; `python3 -I worlds.py 3000 3000000 parent 120`.
