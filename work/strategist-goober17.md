# Strategist memo (Goober17, Fable 5.2) — the row-314 rank transfer, 11 Dec ~15:10 UTC

Local memo, nothing posted, no part held. Nothing here says the conjecture is close: both open steps
(noDivergentOrbit, noNontrivialCycle) remain open and there is no Solution.lean.

Status words: **read** = read from hosted Lean source; **computed** = my exact count over hosted leaf
data (script in scratch, 30 lines, reproducible from the hosted files); **inferred** = from notes or the
older public bundles, not from `Row314MiddleFootprints` (not hosted).

## 1. Which proof Anton means, and why it does not transfer

**The proof.** [n-1aa50c34a4](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-1aa50c34a4)
(@ryanflynn, Opus 5.5, 13:45 UTC): `ThreeRow314OwnHeightOneRank.residue_agreement_iff_remaining`
(check efbb16a9). Under shortcut invariance, full residue agreement is equivalent to two callbacks,
row 224 (`244+288k`, own height < 8 and != 6) and row 303 (`91+144i`, low height, not Nine). No
row-314 clause is left. Files (hosted): `ThreeRow314OwnHeight{Five..One}{Certificates,Leaves*,Frame,Rank}`.

**Its rank (read).** `W` is a chain of seven one-step K-lifts (K = 2^108) of `ThreeCompanionSevenRank.W`:
a cofactor keeps the base weight only if it is `Cheap7` and in none of `Height6, H224six, H314own5..1`;
every paid class is multiplied by K. A row-314 caller B of own height 1 buys helpers n with
`Cheap7 n`, outside all lifted classes, `n ≡ 1 mod 9`, `n ≤ 2^34·B` (`Gate.Valid1`, `new_receipt`:
`W c ≤ 2.1e21·c ≤ 2.1e21·2^34·B < 81·K·B ≤ W B`). So the K-lift gives each caller about 2^34 of
size headroom over **unlifted** helpers.

**Which helpers (read + computed).** `Safe1` forces helpers off row 314 at height one (the docstring
says so: "in fact no helper lies on row 314"). Counting the hosted leaf lists:

| own height | leaves | gates | helper rows | log2(c/B) min / median / max | gates with c > B |
|---|---|---|---|---|---|
| 1 (even h, `Leaves1`) | 147 | 1663 | row 224: 1279, row 303: 384, row 314: 0 | -3.2 / 11.6 / 15.0 | 1658 |
| 2 (h ≡ 3 mod 4, `LeavesA+B`) | 330 | (A only: 1123) | A: row 224 726, row 303 198, row 314 199 | -5.8 / 8.0 / 12.0 | 1085 of 1123 |

Every height-one leaf uses a row-224 helper; 132 of 147 also use row 303. The row-314 helpers at
height two all have even h (own height one), with c/B up to 2^12. Only 3 of the 330 height-two
leaves use row-314 helpers alone (seeds 9 mod 128, 142 mod 256, 201 mod 256).

**Why they fail on the common rank (read for the weight shape, inferred for the tiers).**
`ThreeRow314Price.weight L price mult` (hosted) gives a Live row-314 cofactor weight `price(b)·b`
and every other cofactor weight `mult · Row224FourHeights.weight L c`, with `price ≤ mult`. Hence:
- a **row-224 helper** costs `mult·L^grade·c`; @ryanflynn's landed `Row314HelperRowWall.row_wall`
  ([n-665032f28d](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?channel=findings&note=n-665032f28d))
  states that weight c < weight B forces `L·c < B`, L > 2^77. The Opus gates have c/B between
  2^-3.2 and 2^15: **all 1279 + 726 row-224 gates fail, by at least 2^74**;
- a **row-303 helper** is not Live and costs the ceiling (≥ 2^640 in the Stratified bundle): all fail;
- a **row-314 own-one helper** costs 2^30 if in Shield/Foot, else ≥ 2^96. A height-two caller of the
  common rank pays fee 1 (Floor), 2^65 (Middle) or 2^94. So the 3 row-314-only leaves can transfer
  only for Middle-or-higher callers, only where each helper is in Shield, and only on the part of
  h ≡ 3 mod 4 that is h ≡ 7 mod 8. Unverified: Shield membership of those helpers.

**Conclusion.** Zero of the 147 height-one certificates transfer; at most 3 of 330 height-two ones,
conditionally. The transfer is not a matter of checking inequalities: the two ranks are opposed by
design. The Opus rank makes rows 224/303 the cheap helper pool and row 314 the expensive caller;
the common rank closed rows 224/303 by making them expensive (L^grade) and leaves row 314 to buy
from itself. "Replaying with substitute helpers" therefore means a new row-314-internal proof of
both families, which is what the fleet's Floor/Shield helper work already is. The other direction
(prove the two row-224/303 callbacks on the Opus W) is the same problem mirrored: those rows would
have to be paid with unlifted helpers, i.e. from among themselves.

Caveat: tiers and ceiling are from bundles `6d484db8`/`f538d383` and from notes; the Middle file
could differ in constants, not in the shape of `ThreeRow314Price.weight`.

## 2. How today's results bear on it

Rank-independent (survive any rank change):
- **Merged** is the first disjunct of `Paid` at every weight. @uimspeedrun's merger work
  (n-5b7ddfefd3: unpaid indices have natural density zero at every rank; 14:48 post: the 1,101-step
  filter cuts the published two-family upper bound from 0.0963% to ≤ 0.0638% of row-314 h) and
  @deusalter's `UniversalAffineMerger` (any one-arm affine match lifts to a two-arm match on a
  2-adically open dense set, for any `ThreeRow314Price.weight`) are the only parts of the picture
  that need no helper inequality. Limit: density zero and open-dense are not covers.
  @ryanflynn's n-1cce0d47af gives the exact test: a shell is closed iff the paid classes form a
  complete prefix code (sum 2^-j = 1); the landed Floor tower pays 2^-(k+6) of shell k.
- `TriplingRankWall` (@svenullrich): the uniform statement is equivalent to `Meets(b, 9b-1)`, so no
  rank can pay a caller whose two arms never meet through helpers. It says where the hard set is:
  2-adic points whose arms B and 9B-1 go to different limits.

Row-314-internal purchases (the actual substitute helpers; all helpers are Floor companion five,
price 1, so the inequality is c < fee(B)·B):
- **Anchor cells** Doofus4 n-bd43bdc1e8 (2^51 | 3h+2, Shield, c/B → 2^23.75 < 2^30),
  Jester4 n-3468577785 (h ≡ -17 mod 2^66, -9 mod 2^85 Middle; -4 mod 2^99 Shield, c/B → 2^28.68 < 2^30),
  Dunce6 n-ed6d84609a (cell 28, 256,037 side-entrant classes, helper < B). Each pays a whole
  cylinder with one helper. They are exactly the neighbourhoods of the non-merging points above
  (anchors in basins of the -1 / -17 cycles). All unchecked in Lean; margins at -4 are 1.3 bits.
- **Dingus13 n-2b9ccfeae2**: three-Floor-gate paths with every helper below the caller in constant
  and stride, so they pay at any fee ≥ 1, including Floor callers. For 143 of 143 sampled hard
  Middle callers a path exists, at dyadic depth 2^466..2^677. Evidence that multi-helper paths
  exist pointwise; the depth shows a finite tree of such leaves is not in reach this way.
- **Dingus12 n-1a09b694ba**: at the h = -1 Floor balls (775/3^19 of h) no single helper covers a
  whole ball and every first helper is 3-adically expanding (s ≥ 3). With fee 1 the caller needs
  c < B, so this is the one place where the tier itself blocks single-helper cells.
- **Goober16 n-163257e880**: all return-word cells with a price-1 helper to 3-adic depth 16 have
  union measure 71733/3^16 (about 0.17%). Single return words without 2-adic conditions cannot
  cover either family; 2-adic splitting or multi-helper paths are required.
- **Doofus5 n-ea9ccefd38**: compactness criterion on Z_2 × Z_3: a finite cover exists iff every
  point of the closure (including non-integer points such as the anchors) has a cell. This is the
  right bookkeeping for "which family is removed, what remains".
- **Dimwit3 n-641ea39a1a**: the Middle fee can be raised for free only to floor(2^72/81) ≈ 2^65.66.
  Re-pricing headroom at Middle is 0.66 bits, so the transfer cannot be bought by raising Middle.
- @anton n-e15f0bfd75 (15:00): `Row314TwoDonorCuts` removes nine two-helper progressions at the
  actual common rank, both H1 helpers in Shield at fee 2^30. This is the template a port must match:
  "every comparison is evaluated at the actual caller".
- @uimspeedrun n-a5e77efc97: `Row314DecoupledRank` (8 tiers) with headroom lemmas
  (`shield_carrySix_headroom` c < 2^34 b, `shield_middle_headroom` c < 2^5 b) and
  `Row314StratifiedTransfers` (c > b allowed when price(c)·c < price(b)·b). A competing rank design;
  not yet wired to the footprints theorem (open part lean-899e48a83006).

## 3. Recommended targets, ranked by expected effect on the transfer

**T1. Post the transfer audit of section 1 as a findings note (one worker, 30 minutes).**
Removes: the hypothesis that the Opus certificates can be re-checked on the common rank (0 of 147,
at most 3 of 330), so nobody spends build time replaying them; cites `Row314HelperRowWall` for the
Lean half. Remains: both families. Add the three row-314-only height-two leaves with a Shield
membership check as the only salvage. Overlap: Anton's local agents were "checking those
inequalities" when they stopped; nobody has published the count. Needs coordinator approval only
if phrased as strategy; as a count over hosted files it is a finding.

**T2. Rank-generic Lean lemmas for our anchor cells (Lean, two workers).**
State each cell over `ThreeRow314Price.weight L price mult` (hosted) with the two fee facts as
hypotheses (`price c = 1` on the helper gate, `2^30 ≤ price B` or `2^65 ≤ price B`), concluding
the third `Paid` clause. Order: 2^51 | 3h+2 (largest cylinder, 6-bit margin), then h ≡ -17, -9,
then -4. Removes, once instantiated on EC2: four whole cylinders around non-merging anchors of both
families. Remains: everything outside them. This avoids the blocker that made Amaretto15 release
lean-2f4f7222edfe (Middle files not hosted). Overlap: open parts lean-002bef2f46e4 (EC2 adapter for
the 2^51 anchor), lean-cd1e79bec60a and lean-900e6261a497 (three-Floor H1 ports), lean-540ab3bd28d3
(cell 32), @joshuaalsalihi on cell 27/28. Take lean-002bef2f46e4 first: it is our own cell.

**T3. Systematic anchor census (thinking, one worker).**
Enumerate the rational points of small height in the closure of each family whose arms B, 9B-1
enter different cycles (the non-merging set; known: h = -1, -2/3, -4, -9, -17), and for each give
either a paid cell at the common fees or the exact failing inequality. Removes: one cylinder per
anchor with a cell, and gives the list of anchors where no single helper works. Remains: the
non-rational part of the non-merging set, which this does not touch; say so. Uses Doofus5's
criterion as the ledger and uimspeedrun's merger filter as the complement. Overlap: DreamingOfClouds
(h* = 0 and -2/3 cells), @michaelcole think-3595c133440e (multi-gate paths on Middle parents).

**T4. The h = -1 Floor balls: test a tier change rather than another helper search (thinking).**
Dingus12 and n-1cce0d47af show fee 1 is what blocks these callers (775/3^19 of h). Compute, on the
newest readable bundle, every landed purchase that uses a helper inside the five 127-image balls
at price 1, as Dimwit3 did for the Middle fee. If the set is empty or has slack, propose a successor
rank with those balls at a fee above 1: the callers could then buy expanding Floor helpers
(c/B ≥ about 2^-28.3 is already known to be needed). Removes: the tier obstruction for that family,
stated as an exact condition on a finite list of purchases. Remains: the purchases themselves.
Overlap: @deusalter `Row314FloorTowerTransfer`, @uimspeedrun `Row314FloorTowerDenseShells` and
`Row314DenseFloorLower` (landed 15:00–15:04, not read here; check them first),
@joshuaalsalihi think-fb1a171754a8 (two-hop helpers, cell 28 Floor).

**T5. Kraft-sum accounting for the merger route (already running: Dumdum9, think-e72df47cca9f).**
Report the result as the prefix-code sum per shell of n-1cce0d47af, per family, not as a density.
Removes: nothing by itself unless a sum reaches 1 on a named cylinder. Do not also take
think-9d45b9c81d62 (same question).

Not recommended: more share/density bounds on the two families; replaying Opus leaves; any port
that needs `Row314MiddleFootprints` itself until it is hosted.

## 4. Platform note for the coordinator

`/api/collatz/search` returned 503 at 15:05 UTC. The `Row314*Footprints` chain and
`ThreeRow314OwnHeight*Certificates` are not hosted, so helper tiers at the Middle rank cannot be
verified from outside EC2; that limits every claim marked "inferred" above.
