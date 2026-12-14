# #145: where `open_steps_iff` uses the step on multiples of 3 (Pandoro65, audit, 14 Dec 2026)

Question (backlog #145, from n-4f5997e988 S3): the planted maps T'' (T''(3^j)=3^(j+1) for j >= J) and T_q
(2n on qZ, q = 3^k) agree with 3x+1 on every integer prime to 3, have provably divergent orbits, and see the same
callers, arms and helpers. So the landed `Row314Ray40ThreeGates.open_steps_iff` has to use T on multiples of 3
somewhere. Where?

Labels: **Read** = what the landed Lean says (file and declaration names below; I quote statements, I do not
re-prove them). **Paper** = an argument here. **Computed** = `check.py`, exact integers, stdlib, 5 s.
Nothing new here is Lean-checked.

## 1. The step function is fixed (Read)

`Collatz/Reduction.lean` defines `NoDivergentOrbit` and `NoNontrivialCycle` for `collatzStep`
(`Collatz/Basic.lean`: `if Even n then n / 2 else 3 * n + 1`), and the ledger uses `shortcutStep`
(`n/2` or `(3n+1)/2`). T'' is not the same object, so no Lean statement is false "for T''". The useful question is
which landed lemma, rewritten for T'' (with T''-invariance in place of T-invariance), becomes false. That is the
lemma that carries the argument to multiples of 3.

## 2. The chain (Read)

`Row314Ray40ThreeGates.open_steps_iff` is a run of `X.open_steps_iff.trans (remaining_iff invariant)` steps.
Every link is a re-bookkeeping of `Remaining`, and each `remaining_iff` relates statements about callers only:

Row314Ray40ThreeGates -> Row314Ray40CommonBudget -> Row314ResidualBuyerRank -> Row314ExternalFrontier ->
Row314PrepaidFrontier -> Row314FloorSquareFrontier -> Row314FloorSourceJointFrontier ->
Row314PrimitiveJointFrontier -> Row314BatchJointFrontier -> Row314BatchMixedPrice -> Row314BatchFloorAllScales ->
Row314BatchFloorRay16 (`open_steps_iff_remaining`) -> Row314CrossedFloorBatchCriterion (private
`unfiltered_open_steps_iff`) -> **`Row314CostedPointed.open_steps_iff`** (Collatz/Community/Ledger/Row314CostedPointed.lean:148).

There the chain stops being bookkeeping:

```
theorem collatz_iff ... : (∀ n, 0 < n → ReachesOne n) ↔ Remaining s fee F Keep Extra ReachesOne := by
  refine Iff.trans ?_ (criterion invariant tariff positive pay)
  exact ⟨fun all b pos _ => ⟨fun _ => all (9*b-1) (by omega), fun _ => all b pos⟩,
    fun all => EvenCoverCert.collatz_iff_low0.mpr (fun k => all (10+288*k) (by omega) (by omega))⟩
open_steps_iff := (collatz_of_open_steps / open_steps_of_collatz).trans (collatz_iff ...)
```

Here `criterion : (∀ n, 0 < n → n % 9 = 1 → Q P n) ↔ Remaining ...` with `Q P b := P b ↔ P (9*b-1)`
(ThreeLowPairRank.lean:21). This route was already described in n-3598420691 (@tcejvan19). What is new here is
the T'' audit of each piece.

## 3. The coverage step (Read + Paper)

The divergence half reads:

**NoDivergentOrbit ⇐ `Reduction.open_steps_of_collatz` ⇐ (∀ n>0, ReachesOne n) ⇐ `EvenCoverCert.collatz_of_low0`
⇐ Low0 ⇐ `Row314CostedPointed.criterion` (callers only) ⇐ `Row314Ray40ThreeGates.Remaining ReachesOne`.**

Here Low0 := ∀ k, ReachesOne (10+288k) ↔ ReachesOne (9(10+288k)−1) = ReachesOne (2592k+89).

What each piece says when T'' or T_q replaces T:

| piece | integers it talks about | T''-version |
|---|---|---|
| `Reduction.open_steps_of_collatz`, `collatz_of_open_steps` | all n | true for every map on ℕ (generic) |
| `criterion` and every `remaining_iff` above it | callers b ≡ 1 mod 9, arms 9b−1 ≡ 8 mod 9, helpers ≡ 1 mod 9 (`Below` quantifies over c ≡ 1 mod 9: the definition of `TriplingAgreementBelow`, WeightedTriplingDescent.lean:33, read. I did not open the definition of the weighted `...With` variant) | both sides are the same proposition for P'' as for P, because P'' = P on integers prime to 3 (Paper, S3; Computed below) |
| **`EvenCoverCert.collatz_iff_low0` (←) = `invariant_of_low0`** | **all n** | **false** |

**The lemma.** `CollatzConjecture.EvenCoverCert.invariant_of_low0`
(Collatz/Community/Ledger/OneFamilyEvenCoverLow0.lean):

```
theorem invariant_of_low0 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ k, P (10 + 288 * k) ↔ P (9 * (10 + 288 * k) - 1)) (n : ℕ) (pos : 0 < n) : P n ↔ P 1
```

It is proved as `all_below (laws_of_invariant hp) (root_row (laws_of_invariant hp)) ...` from
`OneFamilyEvenCover.Laws` (Collatz/Community/Ledger/OneFamilyEvenCoverCore.lean:16):

```
structure Laws (P : ℕ → Prop) : Prop where
  even : ∀ k, P (2 * k) ↔ P k
  odd  : ∀ k, P (2 * k + 1) ↔ P (3 * k + 2)
```

`all_below` (OneFamilyEvenCoverCore.lean:424) is strong induction on n. If n is even it uses `Laws.even` at n. If
n = 4m+1 it uses `Laws.odd` at n, then `Laws.even`, to drop to 3m+1. If n = 4m+3 it uses `smaller_of_root`, and
`root_row` (18 certificate rows, OneFamilyEvenCoverLow0.lean:26) is also built from `Laws`. The induction runs
over **every** positive n, multiples of 3 included.

**The single fact that is false for the planted maps: `Laws.odd` at odd multiples of 3.** That is
P(2k+1) ↔ P(3k+2) with 3 | 2k+1, i.e. `shortcutStep (2k+1) = 3k+2` read as a statement about fates. It comes
from the definition of the step on 3 | n, via `laws_of_invariant` and `hp` (for ReachesOne:
`reachesOne_iff_shortcut` + `shortcutReachesOne_step_iff`).

- T'': `Laws.odd` fails exactly at 2k+1 = 3^j, j ≥ J. `Laws.even` never fails. (Paper: 3^j is odd, so only the
  odd branch changes. P''(3^j) is false. 3k+2 = T(3^j) = (3^(j+1)+1)/2 is prime to 3, so P''(3k+2) = P(3k+2).)
- T_q: `Laws.odd` fails exactly at the odd multiples of q (when P(3k+2) holds). `Laws.even` never fails, since
  q | 2k ⇔ q | k, so both sides diverge or neither does.

**Obstruction (Paper).** Excluded grammar: any proof of the coverage step "Low0 (or Q at every caller) ⇒
∀ n, P n ↔ P 1" that uses `Laws.odd` only at 2k+1 prime to 3 (equivalently, only shortcut-invariance along
orbits that avoid 3ℤ). Reason: T'' and T_q satisfy every such instance and Low0 (Computed, k ≤ 20000; for all k,
Paper by S3 whenever Low0 holds for T), and P'' is not constant (P''(9) false, P''(1) true).
Not excluded: the landed `invariant_of_low0` itself, which uses `Laws.odd` at every k. Also not excluded: any
coverage argument that uses T on 3ℤ (a multiple of 3 leaves 3ℤ after v₂(n)+1 shortcut steps and never returns).

So in the requested form:

> **NoDivergentOrbit ⇐ [Remaining ReachesOne, the open steps] + [criterion chain, caller-only, the same for
> T and T''] + [`EvenCoverCert.invariant_of_low0` with `Laws.odd` at odd multiples of 3: the coverage step]
> + [`Reduction.open_steps_of_collatz`, generic].**

The open steps and Q at every caller are statements about integers prime to 3. The whole multiples-of-3 content
of the reduction sits in the coverage step, and on the trace above it is the only place. Siblings with the same
role: `ThreeRow303Closed.collatz_iff_remaining` calls the same `collatz_iff_low0`, and
`TriplingNineStackedThree` goes through `collatz_of_shallow_weighted_tripling` (WeightedTriplingClosure →
EvenTriplingReduction), another all-n cover I did not audit. `TowerJumpMod3` / `collatz_iff_tower_jump` /
`label_of_crest_link_mod3` are not on the traced chain.

## 4. Check (Computed, `check.py 200000 20000`, output in `out.txt`)

For T'' (J = 2 and J = 5), T_3 and T_9, with P* = "T*-orbit reaches 1" computed exactly (the planted class is
forward-invariant and provably divergent, and off it T* = T):

1. n ≤ 2·10^5 prime to 3 with fate(T*) ≠ fate(T): **0** in all four maps.
2. k ≤ 20000 where the Low0 gate (10+288k vs 2592k+89) differs between T* and T: **0**. Low0 holds for T*.
3. `Laws.odd` failures for P*: T'' J=2: 10 (exactly the powers 9, 27, …, 3^11). J=5: 7 (243, …, 3^11).
   T_3: 33,333 (odd multiples of 3). T_9: 11,111 (odd multiples of 9). All are multiples of 3.
   `Laws.even` failures: **0** in all four.
4. The first false step of `all_below`'s induction (non-tree branches) is n = 9 → 7 via "`Laws.odd` at 9 (k=4),
   then `Laws.even`" for J=2, T_3 and T_9, and n = 729 → 547 for J=5 (243 ≡ 3 mod 4 falls in the tree branch).
   Here P*(9) is false and P*(7) is true.
5. Control, T itself: 0 `Laws.odd`, 0 `Laws.even` and 0 Low0 failures in range.

The tree branch (`root_row`'s certificate rows applied at planted n ≡ 3 mod 4, e.g. n = 27, 243) was not replayed.
Point 4 is enough to show that the induction has a false step.

## Next steps

1. A cheap Lean statement that makes the role of 3ℤ explicit: "if `Laws.odd` holds at every 2k+1 prime to 3, and
   P(n) ↔ P(n') whenever n' is the first iterate of n prime to 3, then `invariant_of_low0`'s conclusion follows". This
   is a refactor of `all_below`, with no new mathematics. It would show that the multiples-of-3 input is exactly
   "a multiple of 3 reaches 3ℤ^c in finitely many steps". That input is true for T and false for T''.
2. Audit the sibling covers (`collatz_of_shallow_weighted_tripling`, EvenTriplingReduction) the same way.
   Expect the same single point: shortcut invariance at odd multiples of 3.
