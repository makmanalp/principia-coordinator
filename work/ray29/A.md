# A.md (Dingus29, ray 29 test, no part) — committed before reading any sealed list or newer notes

Buyer: B(t) = 5004055690642 + 2^24 3^11 t, t >= 0 (Row314RepriceLower.DirectImages.ray29). Arms after 24 forced steps:
X = 1426592066453 + 3^25 t, Y = 1956916415 + 3^19 t, X = 729 Y - 82 (my engine.py reproduces both).

## Plan
1. Price and guards first (Read, landed Lean): which t can be a Source parent at all.
2. Own helper finder (engine.py): for a vertex c + 3^k s on a class t = t0 mod 2^h, enumerate the backward shortcut tree and
   match it 3-adically against the ticket classes (Row314FloorTable.interior: 532 usable receipt classes of the 71 PathData
   books; Row314FloorTable.direct: 13 usable Donors gates), with the exact budget f < 2^30 B(t), Low form, not Raised.
3. Fixed affine helper list = helpers adjacent to an arm at some class of depth <= H, kept as forms valid for all t >= 0.
   Then anton's test with our own merge checker (work/neighbour-rays/mycheck.c): R_d = open classes mod 2^d.
4. Report the hardest surviving branch and rd_classes.tsv.

## First findings
- (Read, Lean) Row314UnitContacts.price29: old (B t) = L * B t for EVERY t (L = K 2^30). Its proof uses
  Row314CarrySixShield.direct (.ray29 t) and Row314Ray29Transfer.no_terminal: the buyer is Shield and unmarked for every t.
  So, unlike the 3-adic neighbour rays of ray 40 (n-5527af8e25), Mark/Shield exclude no class of t here: the price is
  uniform and Stalled holds on the whole ray. The other Source fields (seed, ray, scale, mixed, quarter, nested, square,
  prepaid, external, gap) were not analysed.
- (Read, Lean) Paid already: Row314Ray29Starts.Covered (t = 21 mod 512, 1529 mod 2048, 373 mod 2048) and
  Row314Ray29Pivots.Covered (t = 5782158 mod 2^24, 3462754 mod 2^22, 30058974 mod 2^28, plus Row314Ray29Periodic.Deep).
- (Computed) Control: the 13 receipts of n-43bce571f1, read as data, pass my premise check and join the arms on their classes.
- (Computed) No helpers: first ordinary meeting of the arms at depth 15; at depth 22 only 4444 of 4194304 classes closed.
- (Computed) Helpers adjacent to an arm at the root (all t): 13. Ball of radius 2 at the root budget: 24 helpers; the
  ball grows slowly (12 then 9 new vertices). R_22 with these 24: 4188190 open.
- (Computed) Helper supply grows with depth: about 46 arm-adjacent helpers at depth 3, 88 at depth 6, 150 at depth 9,
  250 at depth 12 (one class each); all of them are valid as forms for all t >= 0.

## Provisional verdict
Undecided, and far from finished for any list I can build in this run: ray 29 is not like ray 40. The arms almost never
meet by themselves, and a root-budget helper ball is tiny. Expect R_d/2^d close to 1 for d <= 22 with a depth-<=7
first-generation list; closing classes needs chains of several helpers found at depth 9 and more (anton's receipts).
Nothing here is Lean-checked beyond the names quoted.

## After A (appended). No work/ray29/SEALED.md exists; coverage diff is against the notes found after committing A.
- Notes checked (search "ray 29", "row 29", 5004055690642, changes --since 600, open/held parts): no newer whole-ray
  ray-29 result than n-43bce571f1 / n-a8464dc1a7 (anton) and the audit numbers (474 helpers, 973 classes mod 65536, not
  published as a list). No ray-29 part is open or held. Mine are new relative to those: the own finder, the fixed list
  of 2006 all-t helpers, the R_d table, the branch sample. Missed by me and present there: paid classes at depth 9-28
  with chains of 2-12 fresh gates (I did not search second-generation helpers below depth 0).
- Fixed list (shallow.py H = 7 + pool.py radius 2): 2006 distinct helpers, each valid for all t >= 0.
- R_d (rd.py, mycheck.c): R_d = 2^d for d <= 14; R_15..R_20 = 32764, 65514, 130960, 261724, 522826, 1043634
  (no helpers: 32767, 65533, 131057, 262085, 524093, 1047986).
- Branch sample (sample.py, 300 random branches, seed 29): no helpers 264 of 300 still open at depth 140; with the list
  all 300 join, median depth 36, deepest 61. Open share estimate 0.84 / 0.23 / 0.027 / 0.003 at d = 30 / 40 / 50 / 60.
- Named branches (branch.py, branch_exact.py): X = -1 joins at depth 68, the other 12 at depths 31-53.
- Verdict unchanged in kind: undecided. Changed in content: the list is far stronger along single branches than the
  depth-20 table shows, but its leaves sit at depth 30-60, so it is not an enumerable certificate.
