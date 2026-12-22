import Collatz.Community.Ledger.ReturnIncidenceEightReducible

/-!
# Reducible cycles: a length cutoff from line (8) and Matveev's bound

`ReturnIncidenceEightReducible.eight_of_reducible` proves line (8) of @anton's note
n-2c042a003c for every primitive shortcut cycle, started at its minimum `x ≥ 7`, whose parity word
admits a reducing `RChain` (paper: n-57dcb1f1eb). Line (8) reads
`S/10 < 3 log₂ S + 2 log₂ (1/δ)`, `δ = 1 - 3^K/2^S`, `K` the number of odd steps.

This file adds one outside input, stated as the explicit hypothesis `hLF : MatveevTwoThree`
(a hypothesis of each theorem, not proved here): the real case of Matveev's lower bound for linear forms in
logarithms, as stated in Bugeaud–Mignotte–Siksek, Ann. of Math. 163 (2006), Theorem 9.4
(arXiv:math/0403046v1, Theorem 9.4), with `n = 2`, `D = 1`, bases `2, 3`, exponents `-S, K`,
`B = S`, `A₁ = log 2`, `A₂ = log 3`:
`log |3^K/2^S - 1| > -1.4 · 30^5 · 2^4.5 · (1 + log S) · log 2 · log 3`.

* `length_lt_of_eight`: Matveev + `K ≤ S` + line (8) ⇒ `S < 10^12`.
* `reducible_cycle_length_lt`: for every cycle satisfying the hypotheses of `eight_of_reducible`,
  `S < 10^12` (under `hLF`).
* `no_reducible_cycle_of_finite`: with the finite statement `ShortCycleCheck` as a second
  explicit hypothesis, no such cycle exists.

**The missing finite statement** (`ShortCycleCheck`, not landed): no shortcut cycle
`shortcutStep^[S] x = x` with `0 < S < 10^12`, started at its minimum `x ≥ 7`. No landed ledger
theorem gives it. For comparison, the strongest published bound we know is period
`≥ 217976794617 ≈ 2.18 · 10^11` (Eliahou 1993 at Bařina's `2^71` verification bound; stated in
DeepMind formal-conjectures as `le_period_collatzShortcut`, not proved there), which is below
`10^12`, so even that citation would not close the gap. Paper route to it in n-2c042a003c §5:
continued fractions of `log₂ 3` give `S < 3740` for `S < 2^50`, then a table over `K ≤ 4096` and
13,578 odd starts `≤ 27155`. Matveev alone cannot push `10^12` below about `5 · 10^11`; a sharper
two-logarithm bound (Laurent 2008, or Rhin's `|S log 2 - K log 3|` bound used by Simons and
de Weger 2005) would.

Scope: this closes nothing for irreducible parity words (density 1, n-01a5160236). The trivial
cycle `1 → 2 → 1` is outside (`x ≥ 7`); the `3x+5` cycles `187`, `347` are irreducible and belong
to a different map, so they are outside the family too.
-/

namespace CollatzConjecture
namespace ReturnIncidenceReducibleCutoff

open ReturnIncidence ReturnIncidenceSize ReturnIncidenceHeights ReturnIncidenceEightRChain
  ReturnIncidenceEightReducible

/-- Matveev's constant for `n = 2` logarithms over a field of degree `D = 1` (real case of
[BMS, Theorem 9.4]): `1.4 · 30^(n+3) · n^4.5 · D^2 · (1 + log D)`. -/
noncomputable def matveevConst : ℝ :=
  1.4 * 30 ^ (2 + 3) * (2 : ℝ) ^ (4.5 : ℝ) * 1 ^ 2 * (1 + Real.log 1)

/-- **Explicit hypothesis (not proved here): Matveev's lower bound for `3^K / 2^S - 1`.**
The real case of Theorem 9.4 of Bugeaud, Mignotte and Siksek, *Classical and modular approaches
to exponential Diophantine equations I*, Ann. of Math. 163 (2006); arXiv:math/0403046v1,
Theorem 9.4 (from Matveev 2000, Corollary 2.3): for a real number field `𝕃` of degree `D`,
`Λ = α₁^b₁ ⋯ αₙ^bₙ - 1 ≠ 0`, `B ≥ max |bⱼ|`, `Aⱼ ≥ max {D h(αⱼ), |log αⱼ|, 0.16}`,
`log |Λ| > -1.4 · 30^(n+3) · n^4.5 · D^2 (1 + log D)(1 + log B) A₁ ⋯ Aₙ`.
Instance used: `𝕃 = ℚ` (`D = 1`), `n = 2`, `α₁ = 2`, `α₂ = 3`, `b₁ = -S`, `b₂ = K`, `B = S`
(needs `K ≤ S`), `A₁ = log 2`, `A₂ = log 3` (`h(2) = log 2`, `h(3) = log 3`, both `≥ 0.16`).
This is the input of @anton's n-2c042a003c §5. -/
def MatveevTwoThree : Prop :=
  ∀ S K : ℕ, 0 < S → K ≤ S → (3 : ℝ) ^ K / 2 ^ S - 1 ≠ 0 →
    -(matveevConst * (1 + Real.log S) * Real.log 2 * Real.log 3)
      < Real.log |(3 : ℝ) ^ K / 2 ^ S - 1|

theorem rpow_four_point_five : (2 : ℝ) ^ (4.5 : ℝ) = 16 * Real.sqrt 2 := by
  rw [show (4.5 : ℝ) = (4 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
    Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  norm_num

theorem matveevConst_lt : matveevConst < 770227200 := by
  have hs : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold matveevConst
  rw [rpow_four_point_five]
  simp only [Real.log_one, one_pow, add_zero, mul_one]
  nlinarith

theorem matveevConst_pos : 0 < matveevConst := by
  unfold matveevConst
  rw [rpow_four_point_five]
  simp only [Real.log_one, one_pow, add_zero, mul_one]
  positivity

theorem log_three_lt : Real.log 3 < 1.2 := by
  have h1 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 : Real.log (3 / 2) ≤ 3 / 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h3 := Real.log_two_lt_d9
  linarith

theorem three_pow_div_sub_ne {S K : ℕ} (hS : 0 < S) : (3 : ℝ) ^ K / 2 ^ S - 1 ≠ 0 := by
  intro h
  have h2 : (3 : ℝ) ^ K = 2 ^ S := by
    have : (2 : ℝ) ^ S ≠ 0 := by positivity
    field_simp at h; linarith
  have h3 : (3 ^ K : ℕ) = 2 ^ S := by exact_mod_cast h2
  have h4 : (3 ^ K) % 2 = 1 := Nat.pow_mod 3 K 2 ▸ by simp
  have h5 : (2 ^ S) % 2 = 0 := by
    obtain ⟨T, rfl⟩ : ∃ T, S = T + 1 := ⟨S - 1, by omega⟩
    simp [pow_succ]
  omega

/-- **The cutoff from line (8).** Under Matveev's bound, `K ≤ S` and line (8) of n-2c042a003c in
the form landed by `eight_of_reducible`, `S < 10^12`. Paper: `S/10 < 3 log₂ S + 2 · 1.4 · 30^5 ·
2^4.5 · ln 3 · (1 + ln S)`, then `ln S ≤ 37 ln 2 + S/2^37 - 1`, giving `S < 5.6 · 10^11`. -/
theorem length_lt_of_eight (hLF : MatveevTwoThree) {S K : ℕ} (hS : 0 < S) (hK : K ≤ S)
    (h8 : (S : ℝ) / 10 < 3 * Real.logb 2 S +
      2 * Real.logb 2 (1 / (1 - (3 : ℝ) ^ K / 2 ^ S))) :
    S < 10 ^ 12 := by
  by_contra hge
  rw [not_lt] at hge
  have hsR : (10 : ℝ) ^ 12 ≤ (S : ℝ) := by exact_mod_cast hge
  have hL := hLF S K hS hK (three_pow_div_sub_ne hS)
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl3 := log_three_lt
  have hl3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hC := matveevConst_lt
  have hCp := matveevConst_pos
  set s : ℝ := (S : ℝ) with hs_def
  have hs1 : 1 ≤ s := by rw [hs_def]; exact_mod_cast hS
  set l : ℝ := Real.log s with hl_def
  have hl0 : 0 ≤ l := Real.log_nonneg hs1
  -- the Matveev term
  have hinv : Real.logb 2 (1 / (1 - (3 : ℝ) ^ K / 2 ^ S))
      = -Real.log |(3 : ℝ) ^ K / 2 ^ S - 1| / Real.log 2 := by
    rw [Real.logb, one_div, Real.log_inv, ← Real.log_abs, abs_sub_comm]
  have hM : Real.logb 2 (1 / (1 - (3 : ℝ) ^ K / 2 ^ S))
      < matveevConst * (1 + l) * Real.log 3 := by
    rw [hinv, div_lt_iff₀ (by linarith)]
    linarith
  have hM' : matveevConst * (1 + l) * Real.log 3 ≤ 770227200 * (1 + l) * 1.2 := by
    have h1 : matveevConst * (1 + l) ≤ 770227200 * (1 + l) :=
      mul_le_mul_of_nonneg_right hC.le (by linarith)
    exact mul_le_mul h1 hl3.le hl3p.le (by positivity)
  have hS3 : Real.logb 2 s ≤ l / 0.6931471803 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_left hl0 (by norm_num) hl2.le
  -- log s ≤ 37 log 2 + s / 2^37 - 1
  have hA : l ≤ 37 * Real.log 2 + s / 2 ^ 37 - 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 2 ^ 37 by positivity)
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith
  have hl37 : l / 0.6931471803 ≤ l * 1.45 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  nlinarith

/-- The number of odd steps is at most the length: `(word x S).count true ≤ S`. -/
theorem count_word_le (x S : ℕ) : (word x S).count true ≤ S := by
  have h := List.count_le_length (a := true) (l := word x S)
  simpa [word] using h

/-- **Reducible cycles are shorter than `10^12`, under Matveev's bound.** Every primitive shortcut
cycle of length `S`, started at its minimum `x ≥ 7`, whose parity word admits a reducing chain
(the hypotheses of `eight_of_reducible`) has `S < 10^12`. The only input that is not landed is
`hLF` (Bugeaud–Mignotte–Siksek 2006, Theorem 9.4, real case). -/
theorem reducible_cycle_length_lt (hLF : MatveevTwoThree) {x S : ℕ} (hS : 0 < S)
    (hcyc : shortcutStep^[S] x = x)
    (hprim : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) (h7 : 7 ≤ x)
    {t1 : ℕ} (ht1 : t1 < S) (hmax : ∀ t, shortcutStep^[t] x ≤ shortcutStep^[t1] x)
    (hred : ∃ gs fin uf, RChain (word x S) single gs fin uf ∧ ∃ ℓ, fin.count ℓ = 1) :
    S < 10 ^ 12 :=
  length_lt_of_eight hLF hS (count_word_le x S)
    (eight_of_reducible hS hcyc hprim hmin h7 ht1 hmax hred)

/-- **The finite statement still missing (not landed):** no shortcut cycle of length
`0 < S < 10^12` started at its minimum `x ≥ 7`. -/
def ShortCycleCheck : Prop :=
  ∀ x S : ℕ, 0 < S → S < 10 ^ 12 → shortcutStep^[S] x = x →
    (∀ t, x ≤ shortcutStep^[t] x) → 7 ≤ x → False

/-- **No reducible cycle, given Matveev and the finite check.** Both inputs are explicit
hypotheses; neither is proved here. -/
theorem no_reducible_cycle_of_finite (hLF : MatveevTwoThree) (hfin : ShortCycleCheck)
    {x S : ℕ} (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    (hprim : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) (h7 : 7 ≤ x)
    {t1 : ℕ} (ht1 : t1 < S) (hmax : ∀ t, shortcutStep^[t] x ≤ shortcutStep^[t1] x)
    (hred : ∃ gs fin uf, RChain (word x S) single gs fin uf ∧ ∃ ℓ, fin.count ℓ = 1) :
    False :=
  hfin x S hS (reducible_cycle_length_lt hLF hS hcyc hprim hmin h7 ht1 hmax hred) hcyc hmin h7

end ReturnIncidenceReducibleCutoff
end CollatzConjecture
