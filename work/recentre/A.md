# A.md (Pandoro46, backlog #118) — committed before reading SEALED.md

Line nine B = 83382330748690 + 190210142896128 m (= our e = 2, n = 2 + 9m). Arms (Computed, common9.T): T(B) = 123808502879 + 3^24 m,
T(9B-1) = 371425508633 + 3^25 m (equal to DoC's). Centring as in DoC EXACT.md: |X 3^k/Y - (a_h - d)| < 1 for some h, d in {0,±1,-5,-17}.

## Plan
1. Rebuild our 4,023 transported helpers on line nine (pool.py; reproduces 4,023 and the 166 exact E1 hits).
2. Where do DoC's essentials sit in their windows? (e1scan.py)
3. Re-centre: variant A keeps (template, Y, our catalogue gate) and re-solves X (recentre.py); variant B keeps (template, Y),
   re-solves X and re-picks the catalogue gate among the landed InteriorBooks receipts + DirectSupport gates (recat.py).
   Our premises (checker order of work/shield-rays/replay.py, price = budget f < 2^30 B, + footmatch for P/F).
4. Recall / precision vs E1 (measure.py); merge-checker runs on line nine (labels9.py + own mycheck.c).

## First findings (Computed, exact integers)
- Every one of the 4,408 E1 helpers is within one catalogue-class step of a template centre X*(h,d) = Y(a_h - d)/3^k_h
  (3,740 are the nearest class element, 668 the other neighbour); our transported X are spread (2,256 are >16 steps away).
  Reading: DoC's gen pool is built from these templates, so this is expected; the test is whether OUR (Y, gate) choices are good.
- Variant A (own gate): near 11,362 helpers, 364 E1 hits (recall 0.083, precision 0.032); near+adj 20,394, 480 hits (0.109, 0.024).
  As-is transported: 4,023, 166 hits (0.038, 0.041). Centred part of the transported pool: 2,129 helpers, 140 hits (precision 0.066).
- The ceiling is the catalogue gate: of the 2,467 same-Y E1 misses, 2,427 sit on a different catalogue class than ours at that Y.
- Variant B (re-picked gate, 280 distinct Y): near 132,023, 2,046 hits (recall 0.464, precision 0.0155); near+adj 200,867,
  2,351 hits (0.533, 0.0117). DoC's (A,S) rule P: 102,071, recall 0.640, precision 0.0276. Random gen subset: precision 0.0052.

## Provisional verdict
Re-centring raises recall (A: 0.04 -> 0.11; B: -> 0.53) but not precision; rule P beats both on recall-per-size.
The most selective cheap filter found is "centred AND transported" (precision 0.066, recall 0.032). Closure runs pending.
Nothing here is Lean-checked.

## After A (appended; work/recentre/SEALED.md does not exist, so there is no coverage diff to report)
- Closure runs (Computed, own mycheck.c, samples only): A∪T closes 24/24 sampled depth-17-open classes by depth 29 with 743 leaves
  (T alone 23/24, 5,888 leaves). B near closes 40/40 with 139 leaves (deepest 24).
- New control, sharper than DoC's centring: 132k window elements that are centred (|delta-d| < 1) but >= 2 class steps from X*
  close 0/8 classes; 132k random window elements 6/8; B near 8/8. What matters is the nearest catalogue-class element to X*,
  i.e. |X - X*(h,d)| <= M/2, not |delta - d| < 1.
