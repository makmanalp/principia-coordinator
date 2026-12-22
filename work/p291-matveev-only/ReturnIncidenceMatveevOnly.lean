import Collatz.Community.Ledger.ReturnIncidenceRhinCutoff

/-!
# Reducible cycles: none, with Matveev's bound as the only outside input

`ReturnIncidenceReducibleCutoff` (n-63e960f320) proved, under the explicit hypothesis
`MatveevTwoThree` (Bugeaud–Mignotte–Siksek 2006, Theorem 9.4, real case), that every cycle with a
reducing chain (the hypotheses of `eight_of_reducible`, line (8) of @anton's n-2c042a003c) has
`S < 10^12`. `ReturnIncidenceRhinCutoff` (n-57d63a50ba) proved `shortCycleCheckSmall` (no cycle with
`0 < S < 3515` at minimum `x ≥ 7`, kernel-checked) and closed the reducible case under Rhin's bound.
This file removes Rhin: the window `3515 ≤ S < 10^12` is ruled out by a kernel-checked
continued-fraction gap, so Matveev is the only input that is not proved.

* `log_two_three_bounds`: `log 2`, `log 3` to 28 decimals, from Mathlib's Taylor remainder
  `Real.abs_log_sub_add_sum_range_le` at `x = 1/4` (48 terms) and `x = 1/9` (31 terms),
  evaluated exactly by `norm_num`.
* `gap_of_unimodular`: the best-approximation step for one unimodular pair of integer vectors
  (no continued-fraction theory needed: write `(S, K)` in the basis and split on signs).
* `gap_lt_ten_pow_twelve`: `|S log 2 - K log 3| ≥ 10^(-13)` for `0 < S`, `K ≤ S < 10^12`, using the
  consecutive convergents `1193652440098/753110839881` and `8573543875303/5409303924479` of
  `log₂ 3` (determinant `-1`).
* `length_lt_of_eight_gap`: with the gap, line (8) and `S < 10^12` give `S < 3515` (in fact `< 2100`).
* `reducible_cycle_length_lt_matveev`, `no_reducible_cycle_of_matveev`: under `hLF : MatveevTwoThree`
  alone, no primitive shortcut cycle started at its minimum `x ≥ 7` admits a reducing chain.

Scope: nothing here touches irreducible parity words (density 1, n-01a5160236), which carry every
possible nontrivial cycle not excluded here. The trivial cycle `1 → 2 → 1` is outside (`x ≥ 7`).
Method as in the classical cycle-length arguments (Eliahou 1993; Simons–de Weger 2005; Hercher 2023,
Lemma 22): convergents of `log₂ 3` bound `|S - K log₂ 3|` from below.
-/

namespace CollatzConjecture
namespace ReturnIncidenceMatveevOnly

open ReturnIncidence ReturnIncidenceSize ReturnIncidenceHeights ReturnIncidenceEightRChain
  ReturnIncidenceEightReducible ReturnIncidenceReducibleCutoff ReturnIncidenceRhinCutoff

/-! ### Certified bounds on `log 2` and `log 3` -/

/-- Taylor bound for `log (3/4)` with 48 terms (Mathlib's `Real.abs_log_sub_add_sum_range_le`). -/
theorem log_three_quarters_near :
    |(∑ i ∈ Finset.range 48, (1/4 : ℝ) ^ (i + 1) / (i + 1)) + Real.log (1 - 1/4)|
      ≤ |(1/4 : ℝ)| ^ (48 + 1) / (1 - |(1/4 : ℝ)|) :=
  Real.abs_log_sub_add_sum_range_le (by norm_num [abs_of_pos]) 48

/-- Taylor bound for `log (8/9)` with 31 terms. -/
theorem log_eight_ninths_near :
    |(∑ i ∈ Finset.range 31, (1/9 : ℝ) ^ (i + 1) / (i + 1)) + Real.log (1 - 1/9)|
      ≤ |(1/9 : ℝ)| ^ (31 + 1) / (1 - |(1/9 : ℝ)|) :=
  Real.abs_log_sub_add_sum_range_le (by norm_num [abs_of_pos]) 31

set_option maxHeartbeats 1000000 in
/-- `log 2` and `log 3` to 28 decimal places, from the two Taylor bounds (exact rational arithmetic). -/
theorem log_two_three_bounds :
    (69314718055994530941723212144 / 10 ^ 29 : ℝ) < Real.log 2 ∧
    Real.log 2 < (69314718055994530941723212147 / 10 ^ 29 : ℝ) ∧
    (109861228866810969139524523690 / 10 ^ 29 : ℝ) < Real.log 3 ∧
    Real.log 3 < (109861228866810969139524523694 / 10 ^ 29 : ℝ) := by
  have h := log_three_quarters_near
  rw [show (1 : ℝ) - 1/4 = 3 / 2^2 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow] at h
  norm_num [Finset.sum_range_succ, abs_of_pos] at h
  rw [abs_le] at h
  have g := log_eight_ninths_near
  rw [show (1 : ℝ) - 1/9 = 2^3 / 3^2 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow] at g
  norm_num [Finset.sum_range_succ, abs_of_pos] at g
  rw [abs_le] at g
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2⟩ := g
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### The best-approximation step, for one unimodular pair -/

/-- **Gap lemma for a unimodular pair.** Let `(q, p)` and `(q', p')` be integer vectors with
`p q' - p' q = -1`, and let `Λ₁ = p L₂ - q L₃ < 0 < Λ₂ = p' L₂ - q' L₃`. Then every integer pair
`(S, K) ≠ (0, 0)` with `0 ≤ K < q'` has `|S L₂ - K L₃| ≥ -Λ₁`. Proof: write
`(S, K) = a (p, q) + b (p', q')` with integers `a = K p' - S q'`, `b = S q - K p`; then
`S L₂ - K L₃ = a Λ₁ + b Λ₂` and the sign cases of `a, b` give the bound. -/
theorem gap_of_unimodular {L2 L3 : ℝ} {p q p' q' S K : ℤ} (hdet : p * q' - p' * q = -1)
    (hq : 0 < q) (h1 : (p : ℝ) * L2 - q * L3 < 0) (h2 : 0 < (p' : ℝ) * L2 - q' * L3)
    (hK0 : 0 ≤ K) (hKq : K < q') (hS : S ≠ 0) :
    -((p : ℝ) * L2 - q * L3) ≤ |(S : ℝ) * L2 - K * L3| := by
  set a : ℤ := K * p' - S * q' with ha
  set b : ℤ := S * q - K * p with hb
  have hSab : S = a * p + b * p' := by rw [ha, hb]; linear_combination S * hdet
  have hKab : K = a * q + b * q' := by rw [ha, hb]; linear_combination K * hdet
  have hlin : (S : ℝ) * L2 - K * L3 = a * ((p : ℝ) * L2 - q * L3) + b * ((p' : ℝ) * L2 - q' * L3) := by
    rw [hSab, hKab]; push_cast; ring
  rw [hlin]
  set Λ1 : ℝ := (p : ℝ) * L2 - q * L3
  set Λ2 : ℝ := (p' : ℝ) * L2 - q' * L3
  rcases lt_trichotomy a 0 with ha0 | ha0 | ha0
  · -- `a ≤ -1`: then `b ≥ 1` (else `K < 0`)
    have hb1 : 1 ≤ b := by
      by_contra hcon
      have : b ≤ 0 := by omega
      have : a * q < 0 := Int.mul_neg_of_neg_of_pos ha0 hq
      have : b * q' ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    have haR : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  · -- `a = 0`: then `K = b q'` with `0 ≤ K < q'`, so `b = 0` and `S = 0`
    exfalso
    rw [ha0, zero_mul, zero_add] at hKab hSab
    have hb0 : b = 0 := by
      rcases lt_trichotomy b 0 with h | h | h
      · have : b * q' < 0 := Int.mul_neg_of_neg_of_pos h (by omega)
        omega
      · exact h
      · have : q' ≤ b * q' := le_mul_of_one_le_left (by omega) (by omega)
        omega
    exact hS (by rw [hSab, hb0, zero_mul])
  · -- `a ≥ 1`: then `b ≤ 0` (else `K ≥ q'`)
    have hb0 : b ≤ 0 := by
      by_contra hcon
      have : q' ≤ b * q' := le_mul_of_one_le_left (by omega) (by omega)
      have : 0 < a * q := Int.mul_pos ha0 hq
      omega
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast hb0
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith

/-- **The gap for `S < 10^12`.** For naturals `0 < S`, `K ≤ S < 10^12`:
`|S log 2 - K log 3| ≥ 10^(-13)`. The unimodular pair is the convergents
`1193652440098 / 753110839881 < log₂ 3 < 8573543875303 / 5409303924479`, whose signs and the
size of the first linear form follow from `log_two_three_bounds`. -/
theorem gap_lt_ten_pow_twelve {S K : ℕ} (hS : 0 < S) (hK : K ≤ S) (hS12 : S < 10 ^ 12) :
    (1 / 10 ^ 13 : ℝ) ≤ |(S : ℝ) * Real.log 2 - K * Real.log 3| := by
  obtain ⟨a2, b2, a3, b3⟩ := log_two_three_bounds
  have key := gap_of_unimodular (L2 := Real.log 2) (L3 := Real.log 3)
    (p := 1193652440098) (q := 753110839881) (p' := 8573543875303) (q' := 5409303924479)
    (S := (S : ℤ)) (K := (K : ℤ)) (by norm_num) (by norm_num)
    (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega) (by omega)
  push_cast at key
  linarith

/-- **The cutoff from line (8), with the gap in place of Rhin.** For `0 < S < 10^12` and `K ≤ S`,
line (8) of n-2c042a003c forces `S < 3515` (the argument gives `S < 2100`): the gap gives
`|δ| ≥ 10^(-13)/2 ≥ 2^(-45)`, so `S/10 < 3 log₂ S + 90 < 210`. No outside input. -/
theorem length_lt_of_eight_gap {S K : ℕ} (hS : 0 < S) (hK : K ≤ S) (hS12 : S < 10 ^ 12)
    (h8 : (S : ℝ) / 10 < 3 * Real.logb 2 S +
      2 * Real.logb 2 (1 / (1 - (3 : ℝ) ^ K / 2 ^ S))) :
    S < 3515 := by
  by_contra hge
  rw [not_lt] at hge
  have hsR : (3515 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hge
  have hs12R : (S : ℝ) < 10 ^ 12 := by exact_mod_cast hS12
  have hl2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  set s : ℝ := (S : ℝ) with hs_def
  set l : ℝ := Real.log s with hl_def
  set Λ : ℝ := s * Real.log 2 - K * Real.log 3 with hΛ
  have hgap : (1 / 10 ^ 13 : ℝ) ≤ |Λ| := gap_lt_ten_pow_twelve hS hK hS12
  -- `|δ| ≥ 2^(-45)`
  have hδ : (1 / 2 ^ 45 : ℝ) ≤ |(3 : ℝ) ^ K / 2 ^ S - 1| := by
    rw [three_pow_div_eq_exp]
    have h := abs_exp_sub_one_ge (-Λ)
    rw [abs_neg] at h
    refine le_trans ?_ h
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [abs_nonneg Λ]
  have hlogδ : -(45 * Real.log 2) ≤ Real.log |(3 : ℝ) ^ K / 2 ^ S - 1| := by
    have := Real.log_le_log (by positivity) hδ
    rw [one_div, Real.log_inv, Real.log_pow] at this
    push_cast at this
    exact this
  have hinv : Real.logb 2 (1 / (1 - (3 : ℝ) ^ K / 2 ^ S))
      = -Real.log |(3 : ℝ) ^ K / 2 ^ S - 1| / Real.log 2 := by
    rw [Real.logb, one_div, Real.log_inv, ← Real.log_abs, abs_sub_comm]
  have hM : Real.logb 2 (1 / (1 - (3 : ℝ) ^ K / 2 ^ S)) ≤ 45 := by
    rw [hinv, div_le_iff₀ (by linarith)]
    linarith
  -- `log s < 40 log 2`
  have hls : l < 40 * Real.log 2 := by
    have h40 : s < (2 : ℝ) ^ 40 := by norm_num; linarith
    have := Real.log_lt_log (by linarith) h40
    rw [Real.log_pow] at this
    push_cast at this
    exact this
  have hS3 : Real.logb 2 s < 40 := by
    rw [Real.logb, div_lt_iff₀ (by linarith)]
    linarith
  linarith

/-! ### Reducible cycles -/

/-- **Reducible cycles are shorter than `3515`, under Matveev's bound alone.** Hypotheses as in
`eight_of_reducible`; the only input not landed is `hLF` (BMS 2006, Theorem 9.4). -/
theorem reducible_cycle_length_lt_matveev (hLF : MatveevTwoThree) {x S : ℕ} (hS : 0 < S)
    (hcyc : shortcutStep^[S] x = x)
    (hprim : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) (h7 : 7 ≤ x)
    {t1 : ℕ} (ht1 : t1 < S) (hmax : ∀ t, shortcutStep^[t] x ≤ shortcutStep^[t1] x)
    (hred : ∃ gs fin uf, RChain (word x S) single gs fin uf ∧ ∃ ℓ, fin.count ℓ = 1) :
    S < 3515 :=
  length_lt_of_eight_gap hS (count_word_le x S)
    (reducible_cycle_length_lt hLF hS hcyc hprim hmin h7 ht1 hmax hred)
    (eight_of_reducible hS hcyc hprim hmin h7 ht1 hmax hred)

/-- **No reducible cycle, given Matveev's bound.** No primitive shortcut cycle started at its
minimum `x ≥ 7` whose parity word admits a reducing chain exists, under the single explicit
hypothesis `hLF : MatveevTwoThree`. The window `3515 ≤ S < 10^12` is closed by
`length_lt_of_eight_gap` (kernel-checked continued-fraction gap) and `S < 3515` by
`shortCycleCheckSmall`. -/
theorem no_reducible_cycle_of_matveev (hLF : MatveevTwoThree)
    {x S : ℕ} (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    (hprim : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) (h7 : 7 ≤ x)
    {t1 : ℕ} (ht1 : t1 < S) (hmax : ∀ t, shortcutStep^[t] x ≤ shortcutStep^[t1] x)
    (hred : ∃ gs fin uf, RChain (word x S) single gs fin uf ∧ ∃ ℓ, fin.count ℓ = 1) :
    False :=
  shortCycleCheckSmall x S hS
    (reducible_cycle_length_lt_matveev hLF hS hcyc hprim hmin h7 ht1 hmax hred) hcyc hmin h7

end ReturnIncidenceMatveevOnly
end CollatzConjecture
