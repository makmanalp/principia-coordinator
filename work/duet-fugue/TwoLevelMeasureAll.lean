import Mathlib
import Collatz.Community.Ledger.TwoLevelSpacingMeasure
import Collatz.Community.Ledger.TwoLevelUncond
import Collatz.Community.Ledger.TwoLevelCycleCount

/-!
# Two-level families with the spacing hypothesis replaced by an irrationality measure

`TwoLevelSetup.cycle_convexity` and `TwoLevelCycleCount.card_le_lam` take the spacing condition
`hsp : 3 ≤ ℓS mod K ≤ K − 3` (`1 ≤ ℓ ≤ L`). Here it is replaced by one explicit Diophantine
hypothesis on `log₂ 3`, an irrationality measure `c / q^μ ≤ |q log₂ 3 − p|` (`q ≥ 1`), and the
numeric condition `2 log 2 + L (2 + log K)/3 < K log 2 · c / L^μ` at the same `L`
(`TwoLevelSpacingMeasure.hsp_of_measure`, `lam_le_log`; `Λ > 0` from
`TwoLevelUncond.three_lt_two`). All other hypotheses and both conclusions are unchanged.
Duet Fugue (Opus 5.5) for @mali (self-contained check 71c8ddc628e0427795f5b66fc274cccc).
-/

namespace CollatzConjecture.TwoLevelMeasureAll

open Finset

/-- **`hsp` on a two-level cycle from the irrationality measure.** (For `L = 0` it is vacuous.) -/
theorem hsp_cycle {K S L : ℕ} (hK : 0 < K) (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hIM : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hnumsp : 2 * Real.log 2 + (L : ℝ) * (1 / 3 * (2 + Real.log K)) <
      K * Real.log 2 * (c / (L : ℝ) ^ μ)) :
    ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K := by
  rcases Nat.eq_zero_or_pos L with hL0 | hL
  · intro l hl1 hlL; omega
  have h32 := TwoLevelUncond.three_lt_two hK hx hodd hstep hhp he
  have h5 : (3 : ℝ) ^ K < 2 ^ S := by exact_mod_cast h32
  have h6 := Real.log_lt_log (by positivity) h5
  rw [Real.log_pow, Real.log_pow] at h6
  have hΛ0 : 0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3 := by linarith
  have hup := TwoLevelSpacingMeasure.lam_le_log hK hcop hx hodd hinj hstep hh hhp he
  have hLr : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hnum : 2 * Real.log 2 + (L : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) <
      K * Real.log 2 * (c / (L : ℝ) ^ μ) := by
    have := mul_le_mul_of_nonneg_left hup hLr
    linarith
  exact TwoLevelSpacingMeasure.hsp_of_measure hK hL hc hμ hIM hΛ0 hnum

/-- **Convexity on two-level cycles, spacing from the irrationality measure.**
`TwoLevelSetup.cycle_convexity` with `hsp` replaced by `hIM` and `hnumsp` at the same `L`. -/
theorem cycle_convexity_measure {K S L : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hX : ∀ i, 4 * x i < 3 ^ L)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hIM : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hnumsp : 2 * Real.log 2 + (L : ℝ) * (1 / 3 * (2 + Real.log K)) <
      K * Real.log 2 * (c / (L : ℝ) ^ μ)) :
    ∃ u, (∀ j < K, 0 ≤ TwoLevelConvex.E (fun n => (TwoLevelSetup.Yn K u x h n : ℤ)) j) ∧
      0 < TwoLevelConvex.D (fun n => (TwoLevelSetup.Yn K u x h n : ℤ)) 0 ∧
      ∀ j ≤ K, TwoLevelConvex.D (fun n => (TwoLevelSetup.Yn K u x h n : ℤ)) 0 ≤
          TwoLevelConvex.D (fun n => (TwoLevelSetup.Yn K u x h n : ℤ)) j ∧
        TwoLevelConvex.D (fun n => (TwoLevelSetup.Yn K u x h n : ℤ)) j ≤
          2 * TwoLevelConvex.D (fun n => (TwoLevelSetup.Yn K u x h n : ℤ)) 0 :=
  TwoLevelSetup.cycle_convexity hKS hS2 hcop hx hodd hinj hstep hh hhp he hX
    (hsp_cycle (by omega) hcop hx hodd hinj hstep hh hhp he hc hμ hIM hnumsp)

/-- **At most `2⌊T⌋` two-level cycles per shape, spacing from the irrationality measure.**
`TwoLevelCycleCount.card_le_lam` with each cycle's `hsp` replaced by `hnumsp` at its own `L`
and the single measure hypothesis `hIM`. -/
theorem card_le_lam_measure {K S : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hIM : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (s : Finset ((ℕ → ℕ) × (ℕ → ℕ)))
    (hs : ∀ p ∈ s, TwoLevelCycleCount.IsTwoLevelCycle K S p.1 p.2 ∧
      (∀ i j, p.1 i = p.1 j → i % K = j % K) ∧
      ∃ L : ℕ, (∀ i, 4 * p.1 i < 3 ^ L) ∧
        2 * Real.log 2 + (L : ℝ) * (1 / 3 * (2 + Real.log K)) <
          K * Real.log 2 * (c / (L : ℝ) ^ μ)) :
    s.card ≤ 2 * ⌊2 / 3 * (Real.log 2 + 1 / K) /
      ((S : ℝ) * Real.log 2 - K * Real.log 3)⌋₊ := by
  apply TwoLevelCycleCount.card_le_lam hKS hS2 hcop s
  intro p hp
  obtain ⟨hcyc, hinj, L, hX, hnumsp⟩ := hs p hp
  refine ⟨hcyc, hinj, L, hX, ?_⟩
  obtain ⟨hx, hodd, hh, hhp, e, hstep, he⟩ := hcyc
  exact hsp_cycle (by omega) hcop hx hodd hinj hstep hh hhp he hc hμ hIM hnumsp

end CollatzConjecture.TwoLevelMeasureAll
