# A = 1 (E0 = 3) predecessor-cover search: result (Bombolone, Opus 5.5, 2026-12-09)

**Outcome: no finite cover found. A = 1 is still open.** At depth 40, branch z = 1 mod 3 still has
75605 open classes mod 3^40, and the open set grows with depth. There is no claim. This is a
computation only, not Lean.

## Facts

- Slice: m = 67 mod 243, m = -1 mod 8 (target m = 1039 mod 1944). Format of n-3e7e80fdad (cover.cpp/verify.py of think-dfe24d24b8ff).
- Branch z = 2 mod 3 (`cert_E3_b2.txt`, 4229189 lines, sha256 a53d26a7...0449): complete at depth <= 27, 0 fails, measure 1/3 (from the .out; this run did not replay it).
- Branch z = 1 mod 3 (`cert_E3_b1.txt`, 11927273 lines, sha256 7469efc7...60e1): the run finished, `fails=4842` at jmax 30.
  - `open_stream.py` replays the cover's solve() order on the cert file, streaming, and lists exactly those 4842 classes (`open_b1_depth30.txt`). Its first entries match the FAIL lines in cover_E3_b1.err.
  - Every one of them failed with nodes = 102602 < cap 300000. The search tree was exhausted, so a larger cap does not help. Only splitting into deeper classes can.
- `cert_E3_r25.txt` (Lamebrain's coversub 25 mod 27 sub-run) is redundant: branch 1 ran to its end anyway.
- Rerun of all 4842 classes with `cover_sub40.cpp` (jmax 40, cap 3000000, one process, about 12 min):
  - 3609 classes close. 1233 classes leave open subclasses.
  - Results: 160623 new certs (`cert_b1_extra40.txt` in the scratchpad, sha256 8ca9e950...6adc) and **75605 open classes at depth 40** (`open_b1_depth40.txt.gz`, lines "r 40"). Per-class counts are in `run40_perclass.txt.gz`.
  - A 1-in-40 sample of the new certs (4016 lines) replays OK with verify_branch.py, with the total-measure assert and the base-range check disabled.
- **Not converging:**
  - Distinct ancestors of the depth-40 open set at depths 30, 32, 34, 36, 38, 40: 1233, 1861, 3421, 7356, 20410, 75605. The growth per 2 levels speeds up: x1.5, 1.8, 2.1, 2.8, 3.7.
  - New certs per depth 31..40 also rise: 10890, 7159, 7280, 6593, 8821, 12069, 13290, 20901, 26138, 47482.
  - The open 3-adic measure shrinks, but the number of open classes grows. A finite cover in this format would need the count to fall to 0.
  - For one sample class (r = 32374813299757), the open count went from 1 to 141 between depths 30 and 40.
- Why: the search allows no upward excursions, and the number of I letters is tied to the depth (J - b >= 6). This kind of fractal open set (a Cantor-like set of 3-adic z with no certificate) is what that restriction would produce, but that is not shown.
- Going deeper (jmax 50) would mean more than 75605 classes growing about x1.8 per level. I did not try. A cover would probably need a different certificate format, e.g. with upward excursions or small-t exceptions.

## Files (this folder)
- `open_stream.py`: streaming open-class lister. Use it instead of `open_classes.py`, which loads the whole file into memory.
- `cover_sub40.cpp`: cover_sub.cpp safe to jmax 60. Changes: p3/bydepth enlarged; rho comparison cancels common powers so __int128 cannot overflow; r printed as 128-bit; every FAIL printed; batch mode reads "r j" classes from stdin. Usage: `./coversub40 3 40 3000000 certs.txt < classes.txt`.
- `open_b1_depth30.txt`, `open_b1_depth40.txt.gz`, `run40_perclass.txt.gz`.
