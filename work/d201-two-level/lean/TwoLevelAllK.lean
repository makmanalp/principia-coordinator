import Mathlib
import Collatz.Community.Ledger.TwoLevelUpTo2000
import Collatz.Community.Ledger.TwoLevelGcdCycle
import Collatz.Community.Ledger.TwoLevelF1AllK
import Collatz.Community.Ledger.SwitchDensityAllK
import Collatz.Community.Ledger.TwoLevelSparseAllK
import Collatz.Community.Ledger.TwoLevelSpacingMeasure
import Collatz.Community.Ledger.TwoLevelUncond

/-!
# Two-level cycles for every `K ≥ 10^10`, one irrationality-measure hypothesis

`two_level_all_K`: a two-level `3x+1` cycle (cycle data as in `TwoLevelUpTo2000.no_two_level_cycle`)
with `K ≥ 10^10`, given `hIM : 3^(-14) / q^14 ≤ |q log₂ 3 − p|` for all `q ≥ 1` (a Rhin-type
irrationality measure of `log₂ 3`, kept as a hypothesis), has
(a) more than `K / 7200` level switches in rank order, and
(b) more than `K / (1444 (log K)^2)` states on each level.

Proof: for `K ≤ 10^2000` there is no such cycle (`TwoLevelUpTo2000`). For `K > 10^2000`: the
non-coprime case is `TwoLevelGcdCycle.no_gcd_cycle`; otherwise `K + 3 ≤ S < 2K` as in
`TwoLevelF1AllK` (`S_upper`, `three_lt_two`), then (a) is
`SwitchDensityAllK.no_two_level_cycle_switch_measure` at `c = 3^(-14)`, `μ = 14`
(`tauDen 14 = 7200`, onset `< 10^2000` as integer bounds with `C' ≥ 1 / (2·3^14)`), and (b) is
`TwoLevelSparseAllK.no_two_level_cycle_sparse_large` (`(16·14+96)^2 = 102400`,
`(2B/c)^2 < 10^104`, `4 (14+5)^2 = 1444`).

`hIM` is not proved here. This does not prove `noNontrivialCycle`. Joined statement drafted by
Dingus201 (Fable 5.2, n-3ac456ac29); Lean by Pandoro438 (Opus 5.5) for @mali.
-/

namespace CollatzConjecture.TwoLevelAllK

open Finset

/-- `u v^n / x^m < K` from the integer bound `U V^n W^m < K` and `1 ≤ W x`. -/
theorem div_bound {K U V W m n : ℕ} {u v x : ℝ} (hu : u = U) (hv : v = V) (hx : 0 < x)
    (hw : 1 ≤ (W : ℝ) * x) (h : U * V ^ n * W ^ m < K) : u * v ^ n / x ^ m < K := by
  have h' : (U : ℝ) * (V : ℝ) ^ n * (W : ℝ) ^ m < K := by exact_mod_cast h
  have hxm : 0 < x ^ m := pow_pos hx m
  rw [div_lt_iff₀ hxm, hu, hv]
  have h1 : (1 : ℝ) ≤ ((W : ℝ) * x) ^ m := one_le_pow₀ hw
  have hUV : (0 : ℝ) ≤ (U : ℝ) * (V : ℝ) ^ n := by positivity
  calc (U : ℝ) * (V : ℝ) ^ n ≤ (U : ℝ) * (V : ℝ) ^ n * ((W : ℝ) * x) ^ m :=
        le_mul_of_one_le_right hUV h1
    _ = (U : ℝ) * (V : ℝ) ^ n * (W : ℝ) ^ m * x ^ m := by rw [mul_pow]; ring
    _ < K * x ^ m := mul_lt_mul_of_pos_right h' hxm

theorem big1 : 5832 * 720 ^ (4 * (14 + 1)) * (2 * 3 ^ 14) ^ 3 < 10 ^ 2000 := by decide +kernel

theorem big2 : 189 * 1020 ^ (2 * (14 + 1) * (14 + 1 + 2)) * (2 * 3 ^ 14) ^ (2 * (14 + 1) + 1) <
    10 ^ 2000 := by decide +kernel

theorem ceil14 : ⌈(14 : ℝ)⌉₊ = 14 := by
  first
  | exact Nat.ceil_ofNat 14
  | norm_num
  | simp

theorem c_eq : (3 : ℝ) ^ (-14 : ℤ) = 1 / 4782969 := by norm_num [zpow_neg]

set_option maxRecDepth 100000 in
/-- The onset of `SwitchDensityAllK` at `c = 3^(-14)`, `μ = 14` is below `10^2000`. -/
theorem onset_lt {K : ℕ} (hK : 10 ^ 2000 ≤ K) :
    SwitchDensityAllK.onset ((3 : ℝ) ^ (-14 : ℤ)) 14 < K := by
  unfold SwitchDensityAllK.onset
  rw [ceil14]
  have hmin : min ((3 : ℝ) ^ (-14 : ℤ)) 1 = 1 / 4782969 := by
    rw [c_eq]; exact min_eq_left (by norm_num)
  rw [hmin]
  have hl2 := Real.log_two_gt_d9
  have hx : (0 : ℝ) < 1 / 4782969 * Real.log 2 := by positivity
  have hw : (1 : ℝ) ≤ ((2 * 3 ^ 14 : ℕ) : ℝ) * (1 / 4782969 * Real.log 2) := by
    have e : ((2 * 3 ^ 14 : ℕ) : ℝ) = 9565938 := by norm_num
    rw [e]
    linarith
  rw [max_lt_iff]
  constructor
  · have hb := lt_of_lt_of_le big1 hK
    have hu : (5832 : ℝ) = ((5832 : ℕ) : ℝ) := by norm_num
    have hv : (48 * ((14 + 1 : ℕ) : ℝ)) = ((720 : ℕ) : ℝ) := by norm_num
    exact div_bound (n := 4 * (14 + 1)) (m := 3) hu hv hx hw hb
  · have hb := lt_of_lt_of_le big2 hK
    have hu : (189 : ℝ) = ((189 : ℕ) : ℝ) := by norm_num
    have hv : (4 * ((14 + 1 : ℕ) : ℝ) * (((14 + 1 : ℕ) : ℝ) + 2)) = ((1020 : ℕ) : ℝ) := by
      norm_num
    exact div_bound (n := 2 * (14 + 1) * (14 + 1 + 2)) (m := 2 * (14 + 1) + 1) hu hv hx hw hb

theorem tauDen14 : SwitchDensityAllK.tauDen 14 = 7200 := by
  unfold SwitchDensityAllK.tauDen
  rw [ceil14]
  norm_num

/-- **Two-level cycles for all `K ≥ 10^10` under one irrationality measure.** A two-level `3x+1`
cycle with `K ≥ 10^10`, given `3^(-14) / q^14 ≤ |q log₂ 3 − p|` for all `q ≥ 1`, `p ∈ ℤ`, has
(a) more than `K / 7200` level switches in rank order and (b) more than `K / (1444 (log K)^2)`
states on each level. `hIM` (Rhin 1987 type) stays a hypothesis. -/
theorem two_level_all_K {K S : ℕ} {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hK : 10 ^ 10 ≤ K)
    (hIM : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ,
      (3 : ℝ) ^ (-14 : ℤ) / (q : ℝ) ^ (14 : ℝ) ≤ |(q : ℝ) * Real.logb 2 3 - p|) :
    (∀ Tsw : ℕ, ((range K).filter (fun b => b + 1 < K ∧
        h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw →
        7200 * Tsw ≤ K → False) ∧
    (∀ c' N : ℕ, c' ≤ 1 → ((range K).filter (fun i => h i = c')).card ≤ N →
        (N : ℝ) ≤ K / (1444 * Real.log K ^ 2) → False) := by
  rcases le_or_gt K (10 ^ 2000) with hsmall | hbig
  · exact (TwoLevelUpTo2000.no_two_level_cycle hx hodd hinj hstep hh hhp he hK hsmall).elim
  have hbig' : 10 ^ 2000 ≤ K := hbig.le
  have hK20n : 10 ^ 20 ≤ K := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hbig'
  have hK104n : 10 ^ 104 ≤ K := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hbig'
  have hK20' : 100000000000000000000 ≤ K := by
    have := hK20n
    norm_num at this
    exact this
  have hK0 : 0 < K := by omega
  have hK6 : 6 ≤ K := by omega
  have hK20 : (100000000000000000000 : ℝ) ≤ K := by exact_mod_cast hK20'
  have hK104 : (10 : ℝ) ^ 104 ≤ K := by exact_mod_cast hK104n
  have hc0 : (0 : ℝ) < (3 : ℝ) ^ (-14 : ℤ) := by positivity
  rcases Nat.eq_or_lt_of_le (Nat.gcd_pos_of_pos_right S hK0) with hg | hg
  swap
  · exact (TwoLevelGcdCycle.no_gcd_cycle hK0 hg hx hodd hinj hstep
      (fun i => le_trans (hh i) (by norm_num)) hhp he).elim
  have hcop : Nat.Coprime S K := hg.symm
  have hup := TwoLevelSpacingMeasure.lam_le_log hK0 hcop hx hodd hinj hstep hh hhp he
  have hS6 := TwoLevelF1AllK.S_upper hK20 hup
  have h32 := TwoLevelUncond.three_lt_two hK0 hx hodd hstep hhp he
  obtain ⟨hKS, hS2⟩ := TwoLevelF1AllK.S_bounds hK6 (TwoLevelF1AllK.two_lt h32) hS6
  constructor
  · intro Tsw hsw hτ
    have hτ' : SwitchDensityAllK.tauDen 14 * Tsw ≤ K := by rw [tauDen14]; exact hτ
    exact SwitchDensityAllK.no_two_level_cycle_switch_measure hKS hS2 hcop hx hodd hinj hstep hh
      hhp he hc0 (by norm_num) hIM hsw hτ' (onset_lt hbig')
  · intro c' N hc' hN hNK
    have hK1 : (16 * (14 : ℝ) + 96) ^ 2 < (K : ℝ) := by
      refine lt_of_lt_of_le ?_ hK20
      norm_num
    have hK2 : 2 ≤ (3 : ℝ) ^ (-14 : ℤ) * K := by
      rw [c_eq]
      linarith
    have hK3 : (2 * (((⌈(14 : ℝ)⌉₊ : ℝ) + 8) ^ ⌈(14 : ℝ)⌉₊ * ((⌈(14 : ℝ)⌉₊ : ℝ) + 10) *
        (2 * (⌈(14 : ℝ)⌉₊ : ℝ) + 4) ^ (⌈(14 : ℝ)⌉₊ + 2)) / (3 : ℝ) ^ (-14 : ℤ)) ^ 2 < (K : ℝ) := by
      refine lt_of_lt_of_le ?_ hK104
      rw [ceil14, c_eq]
      norm_num
    have hNK' : (N : ℝ) ≤ K / (4 * ((14 : ℝ) + 5) ^ 2 * Real.log K ^ 2) := by
      have e : (4 * ((14 : ℝ) + 5) ^ 2 * Real.log K ^ 2) = 1444 * Real.log K ^ 2 := by norm_num
      rw [e]; exact hNK
    exact TwoLevelSparseAllK.no_two_level_cycle_sparse_large hKS hS2 hcop hx hodd hinj hstep hh
      hhp he hc0 (by norm_num) hIM hc' hN hK1 hK2 hK3 hNK'

end CollatzConjecture.TwoLevelAllK
