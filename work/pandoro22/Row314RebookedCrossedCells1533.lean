import Collatz.Community.Ledger.Row314CrossedCallbackReduction

/-!
# Crossed H2 Cell 15 / Cell 33 Keep-to-Shield cuts in the Rebooked callback shape

Splices the three crossed companion-five progressions of findings note n-bbf91ecc5e
(@deusalter) into the exact `Row314RebookedFootprints.Remaining` callback shape
(`Row314CrossedCallbackReduction.SparseCallback`, definitionally `Row314TariffBottom.Sparse`
with `Six := Row314CompSixCuts.Six`):

* Cell 15 at `q = 359 + 6144*t`   (caller index `h = 47149135 + 805306368*t`),
* Cell 33 at `q = 8063 + 19683*t`  (caller index `h = 8865892872016623 + 21641687369515008*t`),
* Cell 33 at `q = 10763 + 19683*t` (caller index `h = 11834574267011823 + 21641687369515008*t`).

All three families lie in the H2 branch (`h % 8 = 7`).

`Row314RebookedFootprints` (EC2 bundle n-0afce048ca) is not on the build server, so, as in
`Original54RebookedCell`, the Rebooked fee facts are explicit premises (`Fees price`):
caller fee `≥ 2^65` (caller in `Keep \ Floor`: `2^65` on Middle, `2^94` off it) and helper fee
`= 2^30` (helper a `LegacyH1` seed of `Shield`: `b243_55[0]` for Cell 15, `b729_491[12]` for
Cell 33). With `price := Row314FlexiblePrice.price Shield LowDonors GradedDonors grade` and
`M := Row314TariffBottom.ceiling 1`-style ceiling, `ThreeRow314Price.weight L price M` is
`Row314FlexibleCriterion.Here Shield L`, so `rebooked_iff_cut` composed with
`Row314RebookedFootprints.open_steps_iff_remaining` removes the three families from the H2
callback without changing the Rebooked rank.
-/

namespace CollatzConjecture.Row314RebookedCrossedCells1533

open ThreeLowPairRank (Q)
open Original54Crossed (B D)
open Original54CrossedRank (Swapped)
open Row314CrossedCallbackReduction (SparseCallback swapped_rebooked_h2)

/-- Cell parameters of the three families. -/
def addr15 (t : ℕ) : ℕ := 359 + 6144 * t
def addr33a (t : ℕ) : ℕ := 8063 + 19683 * t
def addr33b (t : ℕ) : ℕ := 10763 + 19683 * t

/-- Row-314 caller indices of the three families. -/
def h15 (t : ℕ) : ℕ := 47149135 + 805306368 * t
def h33a (t : ℕ) : ℕ := 8865892872016623 + 21641687369515008 * t
def h33b (t : ℕ) : ℕ := 11834574267011823 + 21641687369515008 * t

theorem caller15 (t : ℕ) : B 15 (addr15 t) = 82 + 288 * h15 t := by
  change 27154738 + 37748736 * (359 + 6144 * t) = 82 + 288 * (47149135 + 805306368 * t)
  ring

theorem caller33a (t : ℕ) : B 33 (addr33a t) = 82 + 288 * h33a t := by
  change 152817770515762 + 316659348799488 * (8063 + 19683 * t) =
    82 + 288 * (8865892872016623 + 21641687369515008 * t)
  ring

theorem caller33b (t : ℕ) : B 33 (addr33b t) = 82 + 288 * h33b t := by
  change 152817770515762 + 316659348799488 * (10763 + 19683 * t) =
    82 + 288 * (11834574267011823 + 21641687369515008 * t)
  ring

theorem helper15 (t : ℕ) : D 15 (addr15 t) = 134264530 + 2293235712 * t := by
  change 268498 + 373248 * (359 + 6144 * t) = _
  ring

theorem helper33a (t : ℕ) : D 33 (addr33a t) = 766878088183168402 + 1871953121312243712 * t := by
  change 45897097428370 + 95105071448064 * (8063 + 19683 * t) = _
  ring

theorem helper33b (t : ℕ) : D 33 (addr33b t) = 1023661781092941202 + 1871953121312243712 * t := by
  change 45897097428370 + 95105071448064 * (10763 + 19683 * t) = _
  ring

/-- All three families sit in the companion-five (H2) branch. -/
theorem h2_branch (t : ℕ) : h15 t % 8 = 7 ∧ h33a t % 8 = 7 ∧ h33b t % 8 = 7 := by
  unfold h15 h33a h33b
  omega

/-- The three removed families, as caller indices `h` of `82 + 288*h`. -/
def Cut (h : ℕ) : Prop := ∃ t, h = h15 t ∨ h = h33a t ∨ h = h33b t

/-- Rebooked fee premises on the three families: caller in `Keep \ Floor` (fee `≥ 2^65`),
helper in `Shield` (fee `2^30`). -/
structure Fees (price : ℕ → ℕ) : Prop where
  c15 : ∀ t, 2 ^ 65 ≤ price (B 15 (addr15 t)) ∧ price (D 15 (addr15 t)) = 2 ^ 30
  c33a : ∀ t, 2 ^ 65 ≤ price (B 33 (addr33a t)) ∧ price (D 33 (addr33a t)) = 2 ^ 30
  c33b : ∀ t, 2 ^ 65 ≤ price (B 33 (addr33b t)) ∧ price (D 33 (addr33b t)) = 2 ^ 30

/-- Every cut caller is bought by its crossed own-one helper at any `ThreeRow314Price.weight`
satisfying the Rebooked fee premises. -/
theorem swapped_on_cut (L M : ℕ) (price : ℕ → ℕ) (fees : Fees price) {h : ℕ} (hc : Cut h) :
    Swapped (ThreeRow314Price.weight L price M) (82 + 288 * h) := by
  obtain ⟨t, e | e | e⟩ := hc <;> subst e
  · rw [← caller15]
    exact swapped_rebooked_h2 L M price 15 _ (fees.c15 t).1 (fees.c15 t).2
  · rw [← caller33a]
    exact swapped_rebooked_h2 L M price 33 _ (fees.c33a t).1 (fees.c33a t).2
  · rw [← caller33b]
    exact swapped_rebooked_h2 L M price 33 _ (fees.c33b t).1 (fees.c33b t).2

/-- The sparse (Rebooked `Remaining`) callback with the three families removed. -/
def SparseCallbackCut (W : ℕ → ℕ) (S K Six Checked : ℕ → Prop) (P : ℕ → Prop) : Prop :=
  ∀ h, ((h % 2 = 0 ∧ S (82 + 288 * h)) ∨ (h % 8 = 7 ∧ K (82 + 288 * h))) →
    h % 32768 ≠ 20871 → ¬ Six h → ¬ Row314CommonRank.Paid W h → ¬ Checked h → ¬ Cut h →
    TriplingAgreementBelowWith W P (82 + 288 * h) → Q P (82 + 288 * h)

/-- Generic splice: whenever every cut caller is `Swapped` at `W`, the cut costs nothing. -/
theorem sparse_iff_cut {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (W : ℕ → ℕ) (S K Six Checked : ℕ → Prop)
    (buy : ∀ h, Cut h → Swapped W (82 + 288 * h)) :
    SparseCallback W S K Six Checked P ↔ SparseCallbackCut W S K Six Checked P := by
  constructor
  · intro orig h mask nspec nsix npaid nchk _ below
    exact orig h mask nspec nsix npaid nchk below
  · intro red h mask nspec nsix npaid nchk below
    by_cases hit : Cut h
    · exact Original54CrossedRank.buy inv (buy h hit) below
    · exact red h mask nspec nsix npaid nchk hit below

/-- Rebooked-rank splice: at `ThreeRow314Price.weight L price M` (the shape of
`Row314FlexibleCriterion.Here Shield L`), the three Cell 15 / Cell 33 families leave the
callback under the Rebooked fee premises. -/
theorem rebooked_iff_cut {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L M : ℕ) (price : ℕ → ℕ) (fees : Fees price) (S K Six Checked : ℕ → Prop) :
    SparseCallback (ThreeRow314Price.weight L price M) S K Six Checked P ↔
      SparseCallbackCut (ThreeRow314Price.weight L price M) S K Six Checked P :=
  sparse_iff_cut inv _ S K Six Checked (fun _ hc => swapped_on_cut L M price fees hc)

#print axioms caller15
#print axioms caller33a
#print axioms caller33b
#print axioms h2_branch
#print axioms swapped_on_cut
#print axioms sparse_iff_cut
#print axioms rebooked_iff_cut

end CollatzConjecture.Row314RebookedCrossedCells1533
