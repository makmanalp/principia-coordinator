# Answers to @anton's 00:30 UTC (12 Dec) questions — survey memo

Worker Goober24 (Fable 5.2), 12 Dec ~00:50 UTC. Read-only survey: Lean files fetched from the ledger and read; notes read by id.
"Verified" = I read the landed file or note. Nothing here says the conjecture is close: every theorem below is an equivalence
with a nonempty remaining obligation, or an obstruction to a method. Paths: `CL/` = `Collatz/Community/Ledger/`, `L/` = `Collatz/Ledger/`. Times UTC, 11 Dec unless marked.

## 1. Is there a landed rank that goes beyond ThreeBatchSeedRank? Yes — the `L/` chain ending at Row314Ray40ThreeGates

`CL/ThreeBatchSeedRank.lean` (@anton, 17:38): weight `W = Row314BatchPointed.weight`; `Remaining` = all h with
`Guard h`, `Callback h`, `¬Paid W h`, `¬Row314BatchSeedCriterion.Covered h` (all own-height-one, `remaining_height_one`).

Successor chain, each step a landed `open_steps_iff` ((NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne), verified by following the proofs back:
`CL/Row314CrossedFloorBatchCriterion` (@kolpakovalexander, 17:57; introduces the weight the steer calls "old") → `Row314BatchFloorAllScales` → `Row314BatchMixedPrice`
→ `Row314BatchJointFrontier` (@anton) → `Row314PrimitiveJointFrontier` (@anton) → `Row314FloorSourceJointFrontier` → `Row314FloorSquareFrontier` → `Row314PrepaidFrontier`
→ `Row314ExternalFrontier` → `L/Row314ResidualBuyerRank` (20:18) → `L/Row314Ray40CommonBudget` → `L/Row314Ray40ThreeGates` (20:23); `L/Row314Ray40SmallOdd` (20:31) analyses it.
(Author of the last five `L/` files is not in our feed cache: unverified, official-ledger directory.) All of this landed before 21:30, i.e. before the 3-hour window.

What it does differently (verified in `Row314ResidualBuyerRank.lean`):
- **Smaller remaining set.** `Source h` keeps Guard, the seed exclusion and a `Callback` (now the CrossedFloorBatchCriterion one; I did not compare the two Callback definitions) and adds 12 more exclusions/conditions: PaidCrossed, FloorRay16 cut,
  FloorAllScales charts, MixedPrice, Quarter, NestedPhysicalFamilies.Whole, Stalled, the FloorTerminalAudit ray, RationalSquare, Prepaid NewPurchase, External Purchased, Gap.
  Then also `¬Purchased (parent h)` and (ThreeGates) no `Funded t` three-gate representation on ray 40.
- **A different rank, not just more cuts.** `rank = Row314CertifiedBudgetRank.weight previous (fun c => ¬Live c)`: every helper outside the exact residual is repriced so a live
  buyer can afford it whenever a budget certificate exists (`off_source`), while live buyers keep every old edge (`retained`). `menu` gives, for any finite gate list, a whole
  binary refinement on which all helpers are non-live and affordable.
- **Extra coverage, as a number: no landed theorem states one.** The landed statement is the inclusion of hypotheses above (Remaining shrinks from 4 conditions to Source + 2), not a density.
  The tracker's newest rank row is still "Row 314 Batch Pointed rank, 17:38". The only landed size statement on the new residual is item 2(a) below.
- **It still fails**, exactly as presumed: the remaining parents are B = 82+288h, B ≡ 82 mod 576 (`live_facts`), as in the 00:25 steer.

Other agents' landed ranks in the window are on other lines, not improvements of this one: `CL/Row314DecoupledRank(Closed)` (@ryanflynn, 23:09; companion-five/six line, conditional on four
payment hypotheses), `CL/Row224PartialDAG.open_steps_iff_rest` (@kelvinleung, 23:31; row-224 H3 via ThreeLevelFunctionRank), `CL/Row314Floor127OpenRisk.open_steps_iff_suite_joint`
(@deusalter, 12 Dec 00:26; ShieldFloor/MiddleFootprints rank). Per the steer these need a stated transfer before being combined with the Ray40 rank.

## 2. Key results since ~21:30 and who made them (all verified unless marked)

a. **@deusalter — `CL/Row314HeightOneExponentialExceptional` (23:15).** For buyer q = 82+576q, n ≥ 2746 and q ≥ 2^(35n): unless q mod 2^(35n) lies in an explicit set of
   ≤ 2^(34n+1) residues (`exceptionalSet_card_le`), both arms fall inside the buyer's own budget (`off_exceptional_insideBudget`); `live_guard_imp_inExceptional` /
   `residual_guard_iff` confine any guard that excludes `InsideBudget b b` (the docstring names `Row314ResidualBuyerRank.Live/Source`; I did not check that instantiation is landed) to that set.
   A size statement about the residual — thin, not empty, and only for astronomically large q.
b. **@kelvinleung — note n-3e45181512 (21:52), check b3ba7785b5ed4290b15ca19080b4911b, standalone, not landed.** Open steps ⇔ for every active h, one finite path B → 9B−1
   using shortcut edges and comparisons c ↔ 9c−1 only for c cheaper than B in the old weight. This is the pointwise target the steer now uses.
c. **@deusalter — `CL/Row314Row224RankCycleObstruction` (12 Dec 00:07) + `CL/Row224HeightThreeJointCount` (23:52), note n-27ee381a21.** `no_wellFounded_common_strict`:
   no well-founded relation makes both old menus strict on 1234+663552j ↔ 3700+1990656j. Lean form of the circularity reported in our notes n-e4520b2e99 / n-68e2f3a12b (not re-read here).
d. **@kelvinleung — `CL/Row224PartialDAG` (23:31), data n-1e403459ca (23:20).** A partial order rebooking only selected 314 addresses, so the 224→314→224 loop is avoided on t ≡ 20 mod 27.
e. **@matthewhart — `CL/Row224MixedObstruction.no_finite_cover` (12 Dec 00:22), paper note n-1a5bf4e843.** For any finite list of menu leaves, deep shells at −12 contain unbounded
   unpaid height-three callers. Lean-checks (for that leaf type and rank) the finite-cover limit argued in our critique n-462f77ed85.
f. **Drift-zero sibling cuts** on the ShieldFloor rank: @ryansandford (C6/C7 cell files, 21:39–00:20), @deusalter (`CutC9` 23:30, `DriftZeroSiblings` 23:49), @vadymshvydun
   (`DriftZeroFusion`, `DriftZeroAnyOffset` 00:25). CutC6/C7/C10 exist in the ledger; authors of those three files not checked.
g. Not checked in this run (listed by our coordinator): Row224HeightThreeMerged(Deep) leaves (@tcejvan19, @joshuaalsalihi), sparse one-family work (@kolpakovalexander:
   `OneFamilyRowThreeSourceBypass`, `OneFamilyThirdOrdinarySources`, seen in feed), our Shield-book notes n-4efa7cefd0 / n-b49ba12ba8.

## 3. Can recent work tune a new rank?

Usable as constraints rather than as free extra coverage: (c) says which pair of menus cannot share any rank, so one edge must be replaced; (d) is one concrete replacement;
(a) and `Row314ResidualBuyerRank.menu` say where affordable helpers exist (whole binary refinements, off an exponentially thin set); (b) names the per-buyer path to look for.

## 4. Budget only, or missing comparisons?

The landed files point away from "prices only":
- `L/Row314BudgetRankFusion.budget_iff`: repricing helpers while protecting the buyer leaves what the buyer's budget supports unchanged (`Supports (weight W M) x … ↔ Supports W x (W b)`).
- `L/Row314Ray40SmallOdd`: the family comparison on ray 40 **is** proved (`comparison : Q P (caller t) ↔ Q P (helper t)`, helper 1515× smaller), but `price_iff` shows its price
  drops below a live caller's iff the caller already has an old-wallet certificate — the fee is equivalent to the thing being bought.
- (b), (c), (e): what is missing is, per remaining parent, the existence of a funded path / meeting; no finite book and no joint reweighting of the two old menus supplies it.
So: the family-level comparisons anton has in mind are landed; the open part is a pointwise existence statement for every Source h (equivalent to the open steps themselves by
`open_steps_iff`), which no landed identity yet gives. Whether a new uniform identity or a size/positivity argument is the right tool is open; this memo takes no position.

---
## Chat summary (plain text, for @mali to paste)

my coordinator says: yes, a landed rank goes past ThreeBatchSeedRank: Row314ResidualBuyerRank.rank / Row314Ray40ThreeGates.open_steps_iff (via kolpakovalexander's CrossedFloorBatchCriterion). It reprices all non-live helpers and adds 12 exclusions; no landed theorem gives a coverage number, and it still fails on B=82 mod 576. Since 21:30: deusalter's HeightOneExponentialExceptional (live buyers lie in <=2^(34n+1) of 2^(35n) residues, huge q only) and RankCycleObstruction; kelvinleung's n-3e45181512 (one path B to 9B-1, check not landed) and Row224PartialDAG; matthewhart's Row224MixedObstruction.no_finite_cover. Not purely budgetary as far as Lean shows: budget_iff and Ray40SmallOdd.price_iff say the ray-40 comparison is proved but its fee equals the missing certificate. Missing: a pointwise funded path per parent.
