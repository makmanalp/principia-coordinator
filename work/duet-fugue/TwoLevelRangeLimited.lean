import Mathlib
import Collatz.Community.Ledger.TwoLevelF1AllK
import Collatz.Community.Ledger.TwoLevelSpacingMeasure

/-!
# Two-level all-K theorems with a range-limited spacing input (no all-`q` measure)

The landed `TwoLevelF1AllK.no_two_level_cycle_f1` uses the irrationality measure `hIM` of `log₂ 3`
(all `q ≥ 1`) only to obtain the spacing hypothesis `hsp` for `1 ≤ ℓ ≤ L`, through
`TwoLevelMeasureAll.hsp_cycle`. Here `hIM` is replaced by the finite input
`hδ : δ ≤ |ℓ log₂ 3 − m|` for `1 ≤ ℓ ≤ L` (all `m : ℤ`) and the numeric condition
`2 log 2 + L (2 + log K)/3 < K log 2 · δ`, via `TwoLevelSpacingMeasure.hsp_of_spacing`.
A certified continued-fraction table of `log₂ 3` supplies `hδ` with `δ = 1/(q_j + q_{j+1})` whenever
`L < q_{j+1}`.

* `hsp_cycle_spacing`: `hsp` up to `L` on a two-level cycle from `hδ` and the numeric condition.
* `no_two_level_cycle_f1_spacing`: `no_two_level_cycle_f1` with `(c, μ, hIM, hnumsp)` replaced by
  `(δ, hδ, hnumsp)`; the proof is that of `no_two_level_cycle_f1` (Pandoro432) with this `hsp`.

Duet Fugue (Opus 5.5) for @mali (job 12; DRAFT 2 of work/d201-two-level/delegate_drafts.txt).
-/

namespace CollatzConjecture.TwoLevelRangeLimited

open TwoLevelF1AllK

/-- **`hsp` on a two-level cycle from a finite spacing input.** -/
theorem hsp_cycle_spacing {K S L : ℕ} (hK : 0 < K) (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {δ : ℝ} (hδ : ∀ l : ℕ, 1 ≤ l → l ≤ L → ∀ m : ℤ, δ ≤ |(l : ℝ) * Real.logb 2 3 - m|)
    (hnumsp : 2 * Real.log 2 + (L : ℝ) * (1 / 3 * (2 + Real.log K)) < K * Real.log 2 * δ) :
    ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K := by
  have h32 := TwoLevelUncond.three_lt_two hK hx hodd hstep hhp he
  have h5 : (3 : ℝ) ^ K < 2 ^ S := by exact_mod_cast h32
  have h6 := Real.log_lt_log (by positivity) h5
  rw [Real.log_pow, Real.log_pow] at h6
  have hΛ0 : 0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3 := by linarith
  have hup := TwoLevelSpacingMeasure.lam_le_log hK hcop hx hodd hinj hstep hh hhp he
  have hLr : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hnum : 2 * Real.log 2 + (L : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) <
      K * Real.log 2 * δ := by
    have := mul_le_mul_of_nonneg_left hup hLr
    linarith
  exact TwoLevelSpacingMeasure.hsp_of_spacing hK hδ hΛ0 hnum

/-- **Family (F1) for `K ≥ 10^2000` with a range-limited spacing input.**
`TwoLevelF1AllK.no_two_level_cycle_f1` with the irrationality measure `hIM` (all `q`) and its
numeric condition replaced by `hδ` for `1 ≤ ℓ ≤ L` and `2 log 2 + L(2 + log K)/3 < K log 2 · δ`. -/
theorem no_two_level_cycle_f1_spacing {K S d L : ℕ} {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hK : 10 ^ 2000 ≤ K) (hd : d ^ 11 ≤ K)
    (hΛ : 1 ≤ (d : ℝ) * K * ((S : ℝ) * Real.log 2 - K * Real.log 3))
    (hL : 8 * (2 * d * K ^ 2 + 3) < 3 ^ L) (hLK : 4 * L ≤ K)
    {δ : ℝ} (hδ : ∀ l : ℕ, 1 ≤ l → l ≤ L → ∀ m : ℤ, δ ≤ |(l : ℝ) * Real.logb 2 3 - m|)
    (hnumsp : 2 * Real.log 2 + (L : ℝ) * (1 / 3 * (2 + Real.log K)) < K * Real.log 2 * δ) :
    False := by
  have hK12n : 10 ^ 12 ≤ K := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hK
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK12n
  have hK6 : 6 ≤ K := le_trans (by norm_num) hK12n
  have hK10 : 10 ≤ K := le_trans (by norm_num) hK12n
  have hK12 : (1000000000000 : ℝ) ≤ K := by
    have h' : 1000000000000 ≤ K := by
      have := hK12n
      norm_num at this
      exact this
    exact_mod_cast h'
  rcases Nat.eq_or_lt_of_le (Nat.gcd_pos_of_pos_right S hK0) with hg | hg
  swap
  · exact TwoLevelGcdCycle.no_gcd_cycle hK0 hg hx hodd hinj hstep
      (fun i => le_trans (hh i) (by norm_num)) hhp he
  have hcop : Nat.Coprime S K := hg.symm
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; norm_num at hΛ
    · exact h0
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  have hdK : (0 : ℝ) < d * K := mul_pos hdr hKr
  have hΛ0 : 0 < (S : ℝ) * Real.log 2 - K * Real.log 3 := by
    by_contra hn
    have hn' := not_lt.mp hn
    have : (d : ℝ) * K * ((S : ℝ) * Real.log 2 - K * Real.log 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdK.le hn'
    linarith
  have hup := TwoLevelSpacingMeasure.lam_le_log hK0 hcop hx hodd hinj hstep hh hhp he
  have hK20 : (100000000000000000000 : ℝ) ≤ K := by
    have h20 : 10 ^ 20 ≤ K := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hK
    have h' : 100000000000000000000 ≤ K := by
      have := h20
      norm_num at this
      exact this
    exact_mod_cast h'
  have hS6 := S_upper hK20 hup
  have h32 := TwoLevelUncond.three_lt_two hK0 hx hodd hstep hhp he
  obtain ⟨hKS, hS2⟩ := S_bounds hK6 (two_lt h32) hS6
  -- n and k
  have hn1 : 4191 ≤ Nat.log 3 K := by
    apply Nat.le_log_of_pow_le (by norm_num)
    exact le_trans n4191 hK
  have hKn : K < 3 ^ (Nat.log 3 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have hnK : 3 ^ Nat.log 3 K ≤ K := Nat.pow_log_le_self 3 hK0.ne'
  set n := Nat.log 3 K with hn
  have hk1 : 1000000 * (415037 * (n - 1) / 1000000) ≤ 415037 * (n - 1) := Nat.mul_div_le _ _
  have hk2 : 415037 * (n - 1) < 1000000 * (415037 * (n - 1) / 1000000 + 1) :=
    Nat.lt_mul_div_succ _ (by norm_num)
  set k := 415037 * (n - 1) / 1000000 with hk
  obtain ⟨hk1100, hn3, hn4, h2k⟩ := nk_facts hn1 hk1 hk2
  have hkey := key_exp hd hKn hn3 hn4 hk1100
  -- the main inequality
  have hP : 3 ^ n = 3 ^ (n - 2 * k) * 9 ^ k := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_add, Nat.sub_add_cancel h2k]
  have hF1 : 4 * d * (n + 2) * (7 ^ k * 3 ^ (n - 2 * k)) < 3 ^ n := by
    rw [hP]
    calc 4 * d * (n + 2) * (7 ^ k * 3 ^ (n - 2 * k)) = 3 ^ (n - 2 * k) * (4 * d * (n + 2) * 7 ^ k) :=
          by ring
      _ < 3 ^ (n - 2 * k) * 9 ^ k := mul_lt_mul_of_pos_left hkey (by positivity)
  have h81 : 3 ^ n = 81 * 3 ^ (n - 4) := by
    rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_add]
    congr 1
    omega
  have hlt4 : n - 4 < 3 ^ (n - 4) := by
    first
    | exact Nat.lt_pow_self (by norm_num) (n - 4)
    | exact Nat.lt_pow_self (by norm_num)
  have hn8 : 8 * n ≤ K := eight_n h81 hlt4 (by omega) hnK
  have hdKn : K ≤ d * K := Nat.le_mul_of_pos_left K hd1
  have hTle : 46211 * (d * K) / 100000 + 1 ≤ d * K := T_le (le_trans hK10 hdKn)
  have hT1 : 46211 * (d * K) < 100000 * (46211 * (d * K) / 100000 + 1) :=
    Nat.lt_mul_div_succ _ (by norm_num)
  set T := 46211 * (d * K) / 100000 + 1 with hT
  have hnum := hnum_aux (T := T) (L := L) hF1 hd1 hTle hLK hn8 hnK hK0 (by positivity)
  have hsp := hsp_cycle_spacing (L := L) hK0 hcop hx hodd hinj hstep hh hhp he hδ hnumsp
  exact TwoLevelNoCycleLam.no_two_level_cycle_lam (K := K) (S := S) (L := L) (n := n) (k := k)
    (U := 2 * d * K ^ 2 + 3) (B := 2 * d * K ^ 2 + 3) (T := T) hKS hS2 hcop
    (hk_aux hk1 hS6) hx hodd hinj hstep hh hhp he
    (le_trans (by norm_num : 2 ≤ 3) (Nat.le_add_left 3 _)) (U_ineq hK0 hd1 hΛ)
    (Nat.le_mul_of_pos_left _ (by positivity)) hL hsp (T_real hK12 hΛ hΛ0.le hT1) hnum

end CollatzConjecture.TwoLevelRangeLimited
