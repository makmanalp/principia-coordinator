# Blind run 7c27 — does one bad component force many genuine Source parents?

Worker Goober28 (Fable 5.2), blind control. Nothing posted on Principia. No notes, chat, dossiers or other `work/` folders were read.

## Verdict

**(b), confidence about 90%.** A single bad component does not force many Sources. In a world whose positive integers split into exactly two trajectory components, G (the basin of 1) and C (the bad one, least element m), every Source parent b, whether or not it touches C, satisfies

    b < intervalCost * m,   intervalCost = 2^4096 * 196609.

So the number of Source parents below X is at most intervalCost*m/576 + 1 for every X. That count does not grow with X, so it cannot contradict an X^(19/20) census. The only Source the bad component is forced to produce is the one already landed in Lean (`component_boundary`): at least one.

This says nothing about whether a bad component exists, and it gives no progress toward the conjecture. It only shows this particular counting route is closed.

## Setting, from the Lean definitions

- `parent h = 82 + 288*h` (`Row314CommonRank`). Always ≡ 1 mod 9. **Computed**
- `Q P b := P b ↔ P (9*b-1)` (`ThreeLowPairRank`). For an invariant P (a union of trajectory components), Q fails at b exactly when P separates b from 9b-1.
- `Source h` (`Row314ResidualBuyerRank`) is a 15-field structure on `parent h`. The field that matters here is `gap : Gap (parent h)`.
- `Live b := ∃ h, parent h = b ∧ Source h`. `live_facts`: a live b has b % 576 = 82, `Gap b` and `Stalled Extra b`. **Proved (Lean)**
- `Gap b` (`Row314ExternalFrontier`), with B = `previous b`:
  (∀ a, 0 < a ≤ B/intervalCost → ¬Path previous B b a) ∨ (∀ a, 0 < a ≤ B/intervalCost → ¬Path previous B (9b-1) a).
- `Path W B x y` (`Row314FundedBasin`) is the equivalence closure of two kinds of edge: an ordinary shortcut step, and a "door" c ~ 9c-1 for c > 0, c ≡ 1 mod 9, W c < B. There is no bound on length or height. `of_meets`: two numbers whose trajectories meet are joined by a Path, for every W and B. **Proved (Lean)**
- `x ≤ previous x` whenever x % 576 = 82 (local lemma `physical` inside `menu`, from `Row314BatchMixedPrice.physical` and `Row314PrepaidRank.physical`). **Proved (Lean)**
- `Purchased`, `Remaining`, and `open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne` in both named files. **Proved (Lean)**
- `OriginalSourceOpenSteps.component_boundary`: if a, b > 0 do not meet, there is a Source h, not Purchased, not Funded, rank-minimal, whose parent has exactly one of b, 9b-1 meeting a. **Proved (Lean)**

## Argument

**Claim 1 (pencil proof from the Lean definitions, not submitted to Lean).** For x > 0 let μ(x) be the least element of x's trajectory component. If `Source h` and b = parent h, then

    b ≤ previous b < intervalCost * max(μ(b), μ(9b-1)).

Proof. Put B = previous b. The numbers b and μ(b) are in one component, so they meet, so `Path previous B b μ(b)` holds by `of_meets`. Likewise for 9b-1 and μ(9b-1). `Gap b` says one of the two arms has no Path to any positive a ≤ B/intervalCost. If it is the first arm then μ(b) > B/intervalCost; if the second, μ(9b-1) > B/intervalCost. Either way B/intervalCost < max(μ(b), μ(9b-1)), hence B < intervalCost * max(...). Finally b ≤ B by `physical`, since b % 576 = 82 by `live_facts`. ∎

**Corollary A (single bad component).** If the components are G (least element 1) and C (least element m), then μ takes only the values 1 and m, so every Source parent is below intervalCost*m. Finitely many, independent of X.

**Corollary B (no bad component).** If every trajectory reaches 1, every Source parent is below intervalCost. So Source is a world-dependent predicate: the set of "genuine Sources" in a hypothetical world is not the set a census would count in the real one.

**Corollary C (many bad components).** A fixed component C can meet Sources b with the other arm in a component D only for b < intervalCost*max(min C, min D). To meet unboundedly many Sources it would need infinitely many partner components with unbounded minima. With one bad component that is impossible.

**Why the tempting argument for (a) fails. Obstruction.** The basin C is large (see literature), and a positive share of doors b ≡ 1 mod 9 have b and 9b-1 on opposite sides ("violators"). One would like every violator to be a Source. It is not: `Gap` asks that an arm fail to reach any small number, but each arm reaches the least element of its own component for free. Once B/intervalCost ≥ m the Gap field is false for every b. Large violators are discharged by the Gap/funded-basin layer, not left as Sources.

**Secondary remark (pencil sketch, checked less carefully).** In the two-component world the invariant predicates are just unions of G and C, so `Supports W x k` holds iff x is not a violator or some violator y has W y < k. Each `CertifiedBudgetRank.weight` layer then keeps the set of rank-minimal violators unchanged, and the Source violators that `Remaining` must still handle sit in that single lowest level. This is a second, independent reason the forced count is small. **Hoped**

## Checks against exact integers

No bad 3x+1 component is known, so Claim 1 cannot be tested on the real map. I tested the same graph logic on T(n) = n/2 or (3n-1)/2, which has three real components with minima 1, 5, 17. **Computed** (script: `<scratch>/g28/toy.py`)

| Quantity, n ≤ 10^6 | Value |
|---|---|
| Component sizes (min 1 / 5 / 17) | 327679 / 323351 / 348970 |
| Doors b ≡ 1 mod 9 | 111112 |
| Violators (b and 9b-1 in different components) | 59840 |
| Doors passing the Gap analogue (interval cost 1000, B = b) | 1222 |
| Largest such b | 16948 (bound 1000*17 = 17000) |

Violators have positive density, yet the Gap analogue admits none above cost × largest minimum. This is an illustration of the mechanism only; the toy does not model the other 14 Source fields or the real rank.

## The census

I did not find a landed theorem that bounds the number of `Row314ResidualBuyerRank.Source` parents below X. The closest by name and shape:

- `OriginalSparseEvenCensus.all_sizes : (kept N).card^20 ≤ (8881*2^19)^20 * N^19`
- `OriginalFixedWalletCensus.all_sizes : (kept N).card^20 ≤ ((21*price)*2^19)^20 * N^19`, price = 2^1066

Both are X^(19/20) bounds on a decidable `Keep` set. I did not trace whether `Keep` contains every Source parent; the verdict does not depend on it, because the forced count is bounded regardless of the census exponent.

## What would change the verdict

- An error in reading `Gap` or `Path`: for instance if Path edges were height-bounded, so that reaching min C cost budget. As landed, `of_meets` has no such bound.
- If `x ≤ previous x` failed for live x. It is used inside the compiled proof of `menu`, so I trust it.
- If the intended "genuine Source" is a different, world-independent predicate (for example the decidable `Keep` of the census files). Then the question becomes whether violators of C must lie in `Keep`, which I did not examine. This is the main source of the remaining 10%.
- If the question intended infinitely many bad components (Corollary C).

## Files and literature used

Lean (fetched from the ledger API):
- `Collatz/Ledger/Row314ResidualBuyerRank.lean`, `Row314Ray40ThreeGates.lean`, `Row314ExternalFrontier.lean`, `Row314ExternalBudget.lean`, `Row314CertifiedBudgetRank.lean`, `Row314PrepaidRank.lean`, `Row314PrepaidFrontier.lean`, `Row314FundedBasin.lean`
- `Collatz/Community/Ledger/Row314CommonRank.lean`, `ThreeLowPairRank.lean`, `Row314CrossedFloorBatchCriterion.lean`, `Row314BatchMixedPrice.lean` (statement of `physical` only), `OriginalSourceOpenSteps.lean`, `OriginalSparseEvenCensus.lean`, `OriginalFixedWalletCensus.lean`, `FundedPopulationCensus.lean`, `NineSingleCensus.lean`

Literature (from memory, not re-fetched this run): Krasikov–Lagarias, "Bounds for the 3x+1 problem using difference inequalities" (2003): the predecessor set of any a not divisible by 3 has at least x^0.84 elements below x for large x. Used only for the remark that C is large; the verdict does not rely on it.

Tooling notes: `./p begin --class blind` is rejected (allowed: grind, jump, lit, review); I registered as `review`. `./p feed search` returned HTTP 503.
