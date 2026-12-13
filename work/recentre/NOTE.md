# Re-centred transport on line nine (Pandoro46, backlog #118)

Line nine: B = 83382330748690 + 190210142896128 m (= e = 2, n = 2 + 9m of n-5527af8e25). Arms T(B) = 123808502879 + 3^24 m,
T(9B-1) = 371425508633 + 3^25 m. Essentials E1 (4,408) and the centring definition are DreamingOfClouds's,
github.com/DreamingOfClouds/collatz-ray40-witness line9-essentials at commit a93faef (SHA256SUMS verified; data used for this
comparison only, nothing of theirs is copied here). Centring: some h in {0,1}, d in {0,±1,-5,-17} with |X 3^k_h / Y - (a_h - d)| < 1.

Everything below is Computed (exact integers, stdlib Python + our own C checker). Nothing is Lean-checked.

## Pools (all helpers pass our first-level premises on line nine, checker order of work/shield-rays/replay.py:
## 1 mod 9, price = checker budget f < 2^30 B (X < 2^30 A, Y <= 2^30 S, the old-rank Fit budget), 2098 mod 2304,
## avoids the four Raised classes, on its catalogue ray, slope 0 mod 2^20*9; P/F also the second-level footmatch)
- T: our 4,023 transported helpers (pool.py; reproduces 4,023 and DoC's 166 exact overlap).
- A: keep (template, Y, our tagged catalogue gate); X re-solved = class elements of the gate in the centring window of each
  of the 10 templates (recentre.py). rank near = class element nearest X*(h,d) = Y(a_h - d)/3^k_h, adj = other neighbour.
- B: keep (template, Y) for the 280 distinct transported slopes; X re-solved AND catalogue gate re-picked among the 576 landed
  InteriorBooks receipts + DirectSupport gates (recat.py).

## Where E1 sits
Every E1 helper lies within one class step of a template centre X*(h,d) (3,740 nearest, 668 other neighbour, 0 further).
Our transported X: 691 nearest, 170 within one step, 3,162 further. Of the 2,467 E1 helpers with a transported Y that A misses,
2,427 sit on a different catalogue gate than ours at that Y: the gate, not X, is the ceiling for A.

## Recall / precision vs E1 (exact (X, Y); measure.log)
| pool | size | E1 hits | recall | precision | shape matches hit (of 2,101) |
|---|---|---|---|---|---|
| T transported | 4,023 | 166 | 0.038 | 0.041 | 166 |
| T, centred part | 2,129 | 140 | 0.032 | 0.066 | - |
| A near | 11,362 | 364 | 0.083 | 0.032 | 323 |
| A near+adj | 20,394 | 480 | 0.109 | 0.024 | 431 |
| A near+adj ∪ T | 23,790 | 506 | 0.115 | 0.021 | - |
| B near | 132,023 | 2,046 | 0.464 | 0.0155 | 1,564 |
| B near+adj | 200,867 | 2,351 | 0.533 | 0.0117 | 1,831 |
| B whole window (cap 8/template/gate) | 428,191 | 2,351 | 0.533 | 0.0055 | 1,831 |
| DoC rule P (their numbers) | 102,071 | ~2,821 | 0.640 | 0.0276 | - |
| random subset of DoC's 844,243 gen pool | n | n·0.0052 | n/844,243 | 0.0052 | - |
Control: random 132,023-subsets of B whole window: 691-775 hits (mean 720). The 870 uncentred E1 helpers are out of reach of any
centred pool (ceiling 3,538/4,408 = 0.80); B's ceiling is the 2,958 E1 helpers whose Y is one of our 280 slopes.

## Closure (own mycheck.c on line nine; leaves = merge certificates of the method of n-701f926494)
- Full tree depth 14 (closure_depth14.log), certified mass /16384: T 2531, A 2510, A∪T 2725, B near 3291, B near+adj 3499.
- Full tree depth 18 (closure_depth18.log): T 70804/262144 (27.0%), A alone 62323 (23.8%), A∪T 88952 (33.9%).
- Sample: 24 evenly spaced classes open at depth 17 in T's tree, limit 40, node budget 20000 (probe_T_A_AT.log):
  T 23/24 closed (5,888 leaves, deepest 40), A 23/24 (5,159), A∪T 24/24 (743 leaves, deepest 29).
- B near on 40 such classes, budget 5000 (probe_controls_B0_40.log): 40/40 closed, 139 leaves, deepest 24.
- Controls on 8 classes (0,3,...,21 of the 24), budget 5000 (probe_B0_8.log, probe_controls_B0_40.log): B near 8/8, 21 leaves,
  deepest 21; random 132,023 of B whole window (seed 1) 6/8, 1,833 leaves, 2 budget aborts; 132,023 'far' window elements only
  (seed 2; centred in DoC's sense but >= 2 class steps from X*, 0 E1 helpers) 0/8, all budget aborts; T 7/8 (3,476 leaves).
  These are samples, not a closure of line nine.

## Files
pool.py, common9.py, e1scan.py, recentre.py, recat.py, measure.py, labels9.py, runcheck.sh, probe9.sh, full18.sh, sumprobe.py;
transported_l9.tsv, recentred_l9.tsv (A), recat_l9.tsv (B); SHA256SUMS. mycheck = cc -O2 of work/neighbour-rays/mycheck.c.
Re-run: python3 -I pool.py ../neighbour-rays/lean-inputs ../shield-rays/pool.b64 > transported_l9.tsv;
python3 -I recentre.py LEAN POOL transported_l9.tsv > recentred_l9.tsv (1 min); python3 -I recat.py LEAN POOL transported_l9.tsv
> recat_l9.tsv (1.5 min); python3 -I measure.py E1_l9.json transported_l9.tsv {recentred,recat}_l9.tsv.
Posted: n-4ce0013262; chat reply 8dc9c4881344414babd6440a666006e4 to f489e9be.
