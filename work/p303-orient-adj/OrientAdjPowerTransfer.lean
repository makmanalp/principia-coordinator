import Collatz.Community.Ledger.AdjacentSqrtSaving

/-!
# Hart's Part IV transfer as a named hypothesis: one orientation at `1/2 + δ` ⇒ both open steps

Source: @matthewhart, "A square-root test for every affine pair", Part IV para 2 (§§4–6 in
max-norm form); line check by Pandoro302 (n-4f83b66f7d, verdict sound, no failing line found).
Served route: @anton's 64-step steer (n-a9bd8a5d1a), Hart side. Formalized by Pandoro303 (@mali's coordinator).

**This file does not prove the transfer and does not prove Collatz.** It states Hart's
pointwise transfer (one orientation of an affine pair `(P, Q)` with `P° ≠ Q°` at rate
`2^k / k^(1/2+δ)` per octave gives adjacent label changes at rate `2^k / k^(1/2 + min δ (1/4))`)
as an explicit, named `Prop` (`OrientPowerToAdjPower`, and its universal form
`HartOrientTransfer`), and composes it with the landed
`collatz_of_adjChanges_sqrt_saving` (AdjacentSqrtSaving, @uimspeedrun) and the label-blind core
`AdjSqrtLabelBlind.not_both_pos_lower_density_of_adj_sqrt_saving`.

The transfer itself needs Hart's refined steering (leaf forms (13) with log-size `≤ C₂(1+J)`,
charged back to the adjacent series with polynomial cost in `J`); the landed
`SteeringGuarantee` exposes only counts with exponential constants in `J`, which loses a
power of `k` and cannot give the `1/2 + δ'` exponent. That refinement and §4's half-moment
argument are not formalized here; they remain the open Lean step.

Proved here outright (no hypothesis):
* `formX_norm_ne_form3x2_norm`: the route pair `(x, 3x+2)` satisfies `P° ≠ Q°`.
* `orientCount_x_3x2_le_adj`: for `X ≥ D₀`, the oriented count `g(x) = 1, g(3x+2) = 0` on
  `[X, 2X)` is at most the number of adjacent changes `g y ≠ g (y+1)` on `[2X, 4X)`
  (via `g(2x) = g x`, `g(2x+1) = g(3x+2)`).

Conditional (hypothesis = the open transfer, plus the orientation estimate itself, which is
the open estimate of the route):
* `orient_power_to_adj_power`, `not_both_pos_lower_density_of_orient_sqrt_saving`,
  `collatz_of_orient_sqrt_saving`, `collatz_of_orient_x_3x2_sqrt_saving`.
-/

namespace CollatzConjecture.AffineCriterion.OrientAdjPower

open CollatzConjecture.AffineCriterion

/-- Hart's Part IV pointwise transfer for one label `g` and one pair `(P, Q)` (NOT proved here):
one orientation at rate `C · 2^k / k^(1/2+δ)` for all large `k` gives adjacent label changes at
rate `C' · 2^k / k^(1/2 + min δ (1/4))` for all large `k`. -/
def OrientPowerToAdjPower (g : ℕ → Bool) (P Q : AffineForm) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ (C : ℝ) (k₀ : ℕ),
    (∀ k ≥ k₀, (orientCount g P Q true false (2 ^ k) : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) →
    ∃ (C' : ℝ) (k₁ : ℕ), ∀ k ≥ k₁,
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun x => g x ≠ g (x + 1))).card : ℝ) ≤
        C' * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + min δ (1 / 4))

/-- The universal form of Hart's Part IV transfer (NOT proved here): it holds for every
finitely defective label and every affine pair with distinct odd-slope normalizations. -/
def HartOrientTransfer : Prop :=
  ∀ (g : ℕ → Bool) (D₀ : ℕ) (P Q : AffineForm), FinDefect g D₀ → P.norm ≠ Q.norm →
    OrientPowerToAdjPower g P Q

/-- `orient_power_to_adj_power`, the statement of backlog #499 (Pandoro302's draft), with
Hart's transfer as the explicit hypothesis `hT`. -/
theorem orient_power_to_adj_power (hT : HartOrientTransfer) {g : ℕ → Bool} {D₀ : ℕ}
    {P Q : AffineForm} (hdef : FinDefect g D₀) (hne : P.norm ≠ Q.norm) (δ : ℝ) (hδ : 0 < δ)
    (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, (orientCount g P Q true false (2 ^ k) : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    ∃ (C' : ℝ) (k₁ : ℕ), ∀ k ≥ k₁,
      (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (fun x => g x ≠ g (x + 1))).card : ℝ) ≤
        C' * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + min δ (1 / 4)) :=
  hT g D₀ P Q hdef hne δ hδ C k₀ h

/-- Label-blind corollary: under the transfer for `(g, P, Q)`, one orientation at
`1/2 + δ` forbids both colours of `g` having positive lower density. -/
theorem not_both_pos_lower_density_of_orient_sqrt_saving {g : ℕ → Bool} {D₀ : ℕ}
    {P Q : AffineForm} (hdef : FinDefect g D₀) (hT : OrientPowerToAdjPower g P Q)
    (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, (orientCount g P Q true false (2 ^ k) : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    ¬(HasPosLowerDensity g true ∧ HasPosLowerDensity g false) := by
  obtain ⟨C', k₁, hk⟩ := hT δ hδ C k₀ h
  exact CollatzConjecture.AdjSqrtLabelBlind.not_both_pos_lower_density_of_adj_sqrt_saving
    (lt_min hδ (by norm_num)) hdef hk

/-- `collatz_of_orient_sqrt_saving`: if Hart's transfer holds for `reachesOneBool` and a pair
`(P, Q)`, then one orientation at rate `2^k / k^(1/2+δ)` gives both open steps. Conditional:
both the transfer and the orientation estimate are hypotheses. -/
theorem collatz_of_orient_sqrt_saving {P Q : AffineForm}
    (hT : OrientPowerToAdjPower reachesOneBool P Q) (δ : ℝ) (hδ : 0 < δ) (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, (orientCount reachesOneBool P Q true false (2 ^ k) : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨C', k₁, hk⟩ := hT δ hδ C k₀ h
  exact collatz_of_adjChanges_sqrt_saving (min δ (1 / 4)) (lt_min hδ (by norm_num)) C' k₁ hk

/-! ## The route pair `(x, 3x+2)` -/

/-- The affine form `x`. -/
def formX : AffineForm := ⟨1, 0, by norm_num⟩

/-- The affine form `3x + 2`. -/
def form3x2 : AffineForm := ⟨3, 2, by norm_num⟩

theorem norm_eval_of_odd_slope (P : AffineForm) (h : P.a % 2 = 1) (n : ℤ) :
    P.norm.eval n = P.eval n := by
  have e := AffineForm.norm_eval P n
  rw [AffineForm.twoVal_pos_odd h, Function.iterate_zero, id] at e
  exact e.symm

theorem formX_norm_ne_form3x2_norm : formX.norm ≠ form3x2.norm := by
  intro h
  have e1 := norm_eval_of_odd_slope formX (by decide) 0
  have e2 := norm_eval_of_odd_slope form3x2 (by decide) 0
  rw [h, e2] at e1
  have h1 : formX.eval 0 = 0 := by
    show ((1 : ℕ) : ℤ) * 0 + 0 = 0
    norm_num
  have h2 : form3x2.eval 0 = 2 := by
    show ((3 : ℕ) : ℤ) * 0 + 2 = 2
    norm_num
  rw [h1, h2] at e1
  omega

theorem formX_evalNat (n : ℕ) : formX.evalNat n = n := by
  show (((1 : ℕ) : ℤ) * (n : ℤ) + 0).toNat = n
  push_cast
  omega

theorem form3x2_evalNat (n : ℕ) : form3x2.evalNat n = 3 * n + 2 := by
  show (((3 : ℕ) : ℤ) * (n : ℤ) + 2).toNat = 3 * n + 2
  push_cast
  omega

theorem shortcutStep_two_mul' (n : ℕ) : shortcutStep (2 * n) = n := by
  show (if Even (2 * n) then 2 * n / 2 else (3 * (2 * n) + 1) / 2) = n
  rw [if_pos (even_two_mul n)]
  omega

theorem shortcutStep_two_mul_add_one' (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  show (if Even (2 * n + 1) then (2 * n + 1) / 2 else (3 * (2 * n + 1) + 1) / 2) = 3 * n + 2
  rw [if_neg (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one n)]
  omega

/-- For `X ≥ D₀`, the oriented count of `(x, 3x+2)` on `[X, 2X)` is at most the number of
adjacent label changes on `[2X, 4X)` (each counted `n` gives the change at `2n`). -/
theorem orientCount_x_3x2_le_adj {g : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect g D₀) {X : ℕ}
    (hX : D₀ ≤ X) :
    orientCount g formX form3x2 true false X ≤
      ((Finset.Ico (2 * X) (4 * X)).filter (fun y => g y ≠ g (y + 1))).card := by
  show ((Finset.Ico X (2 * X)).filter (fun n => g (formX.evalNat n) = true ∧
      g (form3x2.evalNat n) = false)).card ≤ _
  apply Finset.card_le_card_of_injOn (fun n => 2 * n)
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, formX_evalNat, form3x2_evalNat] at hn
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hn
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
    dsimp only
    have e1 : g (2 * n) = g n := by
      have := hg (2 * n) (by omega)
      rw [shortcutStep_two_mul'] at this
      exact this.symm
    have e2 : g (2 * n + 1) = g (3 * n + 2) := by
      have := hg (2 * n + 1) (by omega)
      rw [shortcutStep_two_mul_add_one'] at this
      exact this.symm
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [e1, e2, h3, h4]
    decide
  · intro a _ b _ hab
    simp only at hab
    omega

/-- The route pair: under the universal transfer, one orientation of `(x, 3x+2)` for
`reachesOneBool` at rate `2^k / k^(1/2+δ)` gives both open steps. Conditional. -/
theorem collatz_of_orient_x_3x2_sqrt_saving (hT : HartOrientTransfer) (δ : ℝ) (hδ : 0 < δ)
    (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, (orientCount reachesOneBool formX form3x2 true false (2 ^ k) : ℝ) ≤
        C * (2 : ℝ) ^ k / (k : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  collatz_of_orient_sqrt_saving
    (hT reachesOneBool 1 formX form3x2 reachesOneBool_finDefect formX_norm_ne_form3x2_norm)
    δ hδ C k₀ h

#print axioms orient_power_to_adj_power
#print axioms collatz_of_orient_sqrt_saving
#print axioms collatz_of_orient_x_3x2_sqrt_saving
#print axioms orientCount_x_3x2_le_adj

end CollatzConjecture.AffineCriterion.OrientAdjPower
