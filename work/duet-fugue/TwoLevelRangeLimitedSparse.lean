import Mathlib
import Collatz.Community.Ledger.TwoLevelRangeLimited
import Collatz.Community.Ledger.TwoLevelSparseAllK

/-!
# Sparse family (F2) with a range-limited measure and a one-sided bound at `(K, S)`

`TwoLevelSparseAllK.no_two_level_cycle_sparse_large` uses its irrationality measure `hIM` (all `q`)
only (i) at `(q, p) = (K, S)`, on the side `Λ > 0`, for `Λ ≥ log 2 · c / K^μ`, and (ii) through
`hsp_of_measure` for `q ≤ L = capL K (exp(−(μ+1) log K))`. Here:

* `no_two_level_cycle_sparse_spacing`: `TwoLevelSpacingMeasure.no_two_level_cycle_sparse_measure`
  with `(c, μ, hIM, hnumsp)` replaced by a finite spacing input `hδ` for `1 ≤ ℓ ≤ capL K lam0` and
  `2 log 2 + capL K lam0 · (2 + log K)/3 < K log 2 · δ`.
* `no_two_level_cycle_sparse_large_ranged`: `no_two_level_cycle_sparse_large` with `hIM` replaced by
  `hIMq` (the same measure, only for `1 ≤ q ≤ capL K (exp(−(μ+1) log K))`) and the one-sided bound
  `hΛ1 : log 2 · (c / K^μ) ≤ S log 2 − K log 3`. All other hypotheses are unchanged.

Duet Fugue (Opus 5.5) for @mali (job 12; DRAFT 2 of work/d201-two-level/delegate_drafts.txt).
-/

namespace CollatzConjecture.TwoLevelRangeLimitedSparse

open Finset

/-- **Sparse family with a finite spacing input.** -/
theorem no_two_level_cycle_sparse_spacing {K S N c' : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (hΛ : lam0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    {δ : ℝ} (hδ : ∀ l : ℕ, 1 ≤ l → l ≤ TwoLevelSparseLam.capL K lam0 → ∀ m : ℤ,
      δ ≤ |(l : ℝ) * Real.logb 2 3 - m|)
    (hnumsp : 2 * Real.log 2 + (TwoLevelSparseLam.capL K lam0 : ℝ) * (1 / 3 * (2 + Real.log K)) <
      K * Real.log 2 * δ)
    (hc' : c' ≤ 1) (hN : ((range K).filter (fun i => h i = c')).card ≤ N)
    (hfam : (1 + 2 * TwoLevelSparseLam.winN lam0 * N) * (TwoLevelSparseLam.winN lam0 + 2) +
      2 * TwoLevelSparseLam.capL K lam0 + TwoLevelSparseLam.winN lam0 < K) :
    False := by
  have hK : 0 < K := by omega
  have hsp := TwoLevelRangeLimited.hsp_cycle_spacing hK hcop hx hodd hinj hstep hh hhp he hδ hnumsp
  exact TwoLevelSparseLam.no_two_level_cycle_sparse_lam hKS hS2 hcop hx hodd hinj hstep hh hhp he
    hlam0 hΛ hsp hc' hN hfam

/-- **Sparse family for all large `K`, measure only for `q ≤ L`, one-sided bound at `(K, S)`.**
`TwoLevelSparseAllK.no_two_level_cycle_sparse_large` with `hIM` replaced by `hIMq` (for
`1 ≤ q ≤ capL K (exp(−(μ+1) log K))` only) and `hΛ1 : log 2 · (c / K^μ) ≤ S log 2 − K log 3`. -/
theorem no_two_level_cycle_sparse_large_ranged {K S N c' : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hIMq : ∀ q : ℕ, 1 ≤ q → q ≤ TwoLevelSparseLam.capL K (Real.exp (-((μ + 1) * Real.log K))) →
      ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hΛ1 : Real.log 2 * (c / (K : ℝ) ^ μ) ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hc' : c' ≤ 1) (hN : ((range K).filter (fun i => h i = c')).card ≤ N)
    (hK1 : (16 * μ + 96) ^ 2 < (K : ℝ)) (hK2 : 2 ≤ c * K)
    (hK3 : (2 * (((⌈μ⌉₊ : ℝ) + 8) ^ ⌈μ⌉₊ * ((⌈μ⌉₊ : ℝ) + 10) *
      (2 * (⌈μ⌉₊ : ℝ) + 4) ^ (⌈μ⌉₊ + 2)) / c) ^ 2 < (K : ℝ))
    (hNK : (N : ℝ) ≤ K / (4 * (μ + 5) ^ 2 * Real.log K ^ 2)) :
    False := by
  have h96 : (96 : ℝ) ^ 2 ≤ (16 * μ + 96) ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num); linarith
  have hKr3 : (3 : ℝ) ≤ K := by norm_num at h96; linarith
  have hK3' : 3 ≤ K := by exact_mod_cast hKr3
  set L := TwoLevelSparseLam.capL K (Real.exp (-((μ + 1) * Real.log K))) with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef]; unfold TwoLevelSparseLam.capL; omega
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hLμ0 : (0 : ℝ) < (L : ℝ) ^ μ := Real.rpow_pos_of_pos (by linarith) μ
  -- the finite spacing input with δ = c / L^μ
  have hδ : ∀ l : ℕ, 1 ≤ l → l ≤ L → ∀ m : ℤ,
      c / (L : ℝ) ^ μ ≤ |(l : ℝ) * Real.logb 2 3 - m| := by
    intro l hl1 hlL m
    have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hlLr : (l : ℝ) ≤ L := by exact_mod_cast hlL
    have hlμ0 : (0 : ℝ) < (l : ℝ) ^ μ := Real.rpow_pos_of_pos (by linarith) μ
    have hpow : (l : ℝ) ^ μ ≤ (L : ℝ) ^ μ :=
      Real.rpow_le_rpow (by linarith) hlLr hμ
    have h1 : c / (L : ℝ) ^ μ ≤ c / (l : ℝ) ^ μ := div_le_div_of_nonneg_left hc.le hlμ0 hpow
    exact le_trans h1 (hIMq l hl1 hlL m)
  have hexp := TwoLevelSparseAllK.exp_le_measure (by omega) (μ := μ) hK2
  exact no_two_level_cycle_sparse_spacing hKS hS2 hcop hx hodd hinj hstep hh hhp he
    (Real.exp_pos _) (hexp.trans hΛ1) hδ (TwoLevelSparseAllK.hnumsp_measure hμ hc hK3' hK3) hc' hN
    (TwoLevelSparseAllK.hfam_measure hμ hK1 hNK)

end CollatzConjecture.TwoLevelRangeLimitedSparse
