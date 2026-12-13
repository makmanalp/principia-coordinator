# A.md -- Dingus39, backlog #108 address census (scout). Written at about half budget, then frozen.

## Plan
1. Own exact engine vj.c / vj2.c (C, same rules as work/vjmap/engine.py; validated class by class against the
   15,595 classes of vjmap rows (2,1)-(2,4), 0 mismatches). Extend the four rows: exact to depth 15-18, uniform
   subsample to depth 20. Two grammars: G0 (merged / Bottom helper path / fork) and G1 = G0 + interval flag
   (both arms have a forced form <= B/324, n-d24a9194de).
2. Types: for every open class at depth d, the germ addresses (point of the class where an arm sits on -1, C5, C17)
   and whether the address is still open at the deepest exact level; cycle pair of the two arms at the address.
3. buyers.c: all buyers B = 82 + 576u of rows (2,1)-(2,4) below 2^32 (2^40 if cheap), Residual log2 by the Lean
   tests as transcribed in vjmap/resid.py, clocks at which each arm enters [1, B/324].
4. One address that is not u*: shell family and a variable-clock test.

## First findings (Computed unless marked)
- R_d through depth 13: (2,1) 8006 of 8192; (2,2) 6232; (2,3) 7950; (2,4) 7459. The interval flag closes almost
  nothing more at these depths (4, 71, 12, 75 classes).
- Below 2^32: 6,990,507 buyers on the four rows, 6,985,343 Residual at J = log2 (99.93%); the upper arm enters
  [1, B/324] after log2(B) - 3 steps in 6,830,163 of them; mean entry clock 58-69. The latest ones (clock up to
  472 at B < 2^32) have longest odd run 7-13: they do not sit next to a -1 address.
- Paper: under the interval rule alone a class of depth d closes iff both arms formally drop by 324 (resp. 2916)
  within the forced steps; the set of 2-adic points that never close is the set of parity words whose weighted
  partial sums stay above a line: a Cantor set, word growth 2^H(log2/log3) = 1.932 per bit, containing every
  rational point whose arm reaches -1, C5 or C17 without an earlier drop.

## Provisional verdict (before the deep runs finish)
The reading "open classes = truncations of a finite list of addresses" will fail: I expect R_d to keep growing by a
factor 1.7-2.0 per level through depth 20 in both grammars, the number of distinct open germ addresses to grow in
proportion to R_d, and the cycle pairs to stay inside a fixed small list (trivially bounded, since points with
3-power denominators end on the five integer cycles). Prediction for row (2,1): R_20(G0) between 0.75 and 0.95 of
2^20; rows (2,2)-(2,4) lower (0.4-0.8). If instead R_d flattens (ratio < 1.2 from depth 16 on) and the open
classes line up on few chains, I would report the reading as supported on the same standard.
For step 4 I expect the shell family at any address to contain an affine copy of a full 2-adic disc of released
values C = P + 3^m y, so that a single variable clock pays one more geometric sub-family and no more.

## After the reveal (appended at the end of the run)
No work/addrcensus/SEALED.md existed, so there was no sealed list to compare with. Against my own provisional verdict:
- R_20 shares came out 0.83, 0.41, 0.78, 0.68 (predicted 0.75-0.95 for (2,1), 0.4-0.8 for the others): inside.
- Addresses grow with R_d and the cycle pairs saturate at 21: as predicted.
- Not predicted: the upper arm is bare in every ternary class up to 3^8, at an address and at a generic point alike,
  while ternary depth settles the lower side quickly; and the 300 latest actual buyers below 2^36 have longest odd
  run only 6-21 (they are not beside a -1 address).
- New from the coordinator mid-run (DreamingOfClouds, msg a5be832c): essential helpers are centred on the buyer's
  arm; a leftover class t = r* mod 27 on k21-k24. Both fit the upper-arm reading in NOTE.md section 7; not replicated.
