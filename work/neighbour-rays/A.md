# A.md (Dingus28, part think-72e71766ad0a) — commit before reading SEALED.md

Rank: old = Row314CrossedFloorBatchCriterion.weight. Buyers B'(n) = B0 + 2^30 3^8 e + 2^30 3^9 n, e = 1, 2, B0 = 27023769890578.

## Plan
1. Price first (it decides whether a certificate is needed at all): marked? Shield?
2. Footmatch replay for transported P/F helpers (own script, method of n-701f926494).
3. Own merge checker (stdlib reference, then own C if needed); compare with the published depth-18 masses; run on the
   classes of n that actually need a certificate.

## First findings
- (Read, landed Lean) RayFortyOneChart.terminals + safe: no marked number is 280260370 mod 18345885696 (= 2^23 3^7).
  B'(n) = B0 mod 2^30 3^8, so B'(n) is unmarked for every n, e. Same proof as Ray40HelperPrice.buyer_price.
- (Computed, price.py) Shield superset = 44 DirectImages rays + 11155 CarrySix gate rays + 44 Transition targets.
  The ray B'(n) meets exactly one of them: gate 16 of book b6561_3297 (ray 165393231634 + 2^24 3^8 t), for every n.
  So Shield B'(n) <=> CheapSix(caller(n)), caller(n) = 45426610 + 30233088 (t0 + 192 n), t0 = 308 (e=1), 372 (e=2).
  On ray 40 the caller is SixImages ray11 for every R. On the neighbours it leaves ray11 (3-adically) and is CheapSix
  only through SixDonor tickets: e = 1: 36 classes, 15199 of 2^21 residues of n (density 0.007247);
  e = 2: 37 classes, density 0.117553 (one class n = 2 mod 9, the rest 2-adic).
- (Read) Row314FloorSourceJointFrontier.Stalled = (not Mark and Shield) or (Mark and ...). Source h needs Stalled.
  So for n outside the Shield classes B'(n) is not a Source parent: RemainingOffRay does not quantify over it.
- Price on the Shield classes: unmarked + Shield gives old B' = K 2^30 B', the same as ray 40; Fit helpers are paid.

## Provisional verdict
The certificate is needed only on the Shield classes of n (0.72% of n for e = 1, 11.8% for e = 2).
Hoped: the transported helpers certify a useful part of those classes. Not yet computed.
Nothing here is Lean-checked.

## After A (appended; work/neighbour-rays/SEALED.md did not exist, so there is no coverage diff)
- (2) labels.py: of the 4041 transported helpers, all 1363 P pass the footmatch, 18 of the 81 F fail; 4023 fully replayed.
- (3) Own checker (check.py reference, mycheck.c) reproduces the published depth-18 numbers exactly.
  With the 4023 helpers the 36 Shield classes are fully certified (27629 leaves, depth <= 57, 0 open) for e = 1 and 2.
  Shifted control classes also close with depth, so the whole tree was then run to full depth (see the note).
