import Mathlib
import Collatz.Community.Ledger.TwoLevelRange
import Collatz.Community.Ledger.TwoLevelKLambda5
import Collatz.Community.Ledger.TwoLevelUncond

/-!
# No two-level cycle with `10^2000 ≤ K ≤ 10^10499`

The argument of @svenullrich's `TwoLevelRange4`, one band further (part lean-3ea1c24938fb, constants
from n-f852573eba, Theorem 1):
* `L = 44030` and `U = B = 3^44020`, where `2 · 12000 · K² < U - 2` for `K ≤ 10^10499`;
* `Λ < 8100`, from `Λ ≤ (2 + log K)/3`;
* a spacing bound `|ℓ log₂ 3 - m| > 10^-6` for `ℓ ≤ 44030` (`spacing5`, a kernel-checked table);
* one row, `(d, n, k) = (12000, 86, 35)`, `K_0 = 10^2000`.

`12000 K Λ ≥ 1` is `TwoLevelKLambda5.klam`, and `3^K < 2^S` is `TwoLevelUncond.three_lt_two`.
-/

namespace CollatzConjecture.TwoLevelRange5

open Finset TwoLevelSetup TwoLevelRange

/-- `n = ⌊ℓ·176251/111202⌋` is also `⌊ℓ·301994/190537⌋`, and both ends stay `10^-6` away. -/
def chk5 (l : ℕ) : Bool :=
  let n : ℤ := ((l : ℤ) * 176251) / 111202
  decide (((l : ℤ) * 301994) / 190537 = n) &&
    decide (111202 < 1000000 * ((l : ℤ) * 176251 - n * 111202)) &&
    decide (190537 < 1000000 * ((n + 1) * 190537 - (l : ℤ) * 301994))

set_option maxRecDepth 100000 in
theorem chk5_all : (List.range' 1 44030).all chk5 = true := by decide +kernel

theorem spacing5 {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 44030) (m : ℤ) :
    1 / 1000000 < |(l : ℝ) * Real.logb 2 3 - m| := by
  have hlo := TwoLevelSpacing.beta_bounds.1
  have hhi := TwoLevelSpacing.beta_bounds.2
  have hc : chk5 l = true :=
    List.all_eq_true.1 chk5_all l (List.mem_range'_1.2 ⟨hl1, by omega⟩)
  simp only [chk5, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨_, h1⟩, h2⟩ := hc
  generalize ((l : ℤ) * 176251) / 111202 = n at h1 h2
  have h1r : (111202 : ℝ) < 1000000 * ((l : ℝ) * 176251 - n * 111202) := by exact_mod_cast h1
  have h2r : (190537 : ℝ) < 1000000 * ((n + 1) * 190537 - (l : ℝ) * 301994) := by
    exact_mod_cast h2
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (by omega)
  have a1 : (l : ℝ) * (176251 / 111202) < l * Real.logb 2 3 := mul_lt_mul_of_pos_left hlo hl
  have a2 : (l : ℝ) * Real.logb 2 3 < l * (301994 / 190537) := mul_lt_mul_of_pos_left hhi hl
  rcases le_or_gt m n with hm | hm
  · have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    rw [abs_of_pos (by linarith)]
    linarith
  · have hm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hm
    rw [abs_of_neg (by linarith)]
    linarith

/-- The element-bound parameter `U = B = 3^44020`. -/
@[irreducible] def U3 : ℕ := 3 ^ 44020

theorem U3_two : 2 ≤ U3 := by
  unfold U3
  calc 2 ≤ 3 := by norm_num
    _ ≤ 3 ^ 44020 := Nat.le_self_pow (by norm_num) 3

theorem U3_three : 3 ≤ U3 := by
  unfold U3
  exact Nat.le_self_pow (by norm_num) 3

theorem U3_big : 24000 * 10 ^ 10499 * 10 ^ 10499 + 2 < U3 := by
  unfold U3; decide +kernel

set_option linter.constructorNameAsVariable false in
theorem small_of5 {K d : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 10 ^ 10499) (_hd0 : 0 ≤ d) (hd : d ≤ 12000) :
    K * 2 * (d * K) < 1 * ((U3 : ℝ) - 2) := by
  have h3 : ((24000 * 10 ^ 10499 * 10 ^ 10499 + 2 : ℕ) : ℝ) < (U3 : ℝ) := Nat.cast_lt.2 U3_big
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h3
  generalize (10 : ℝ) ^ 10499 = M at hK h3
  have h1 : K * K ≤ M * M := mul_le_mul hK hK hK0 (le_trans hK0 hK)
  have h2 : d * (K * K) ≤ 12000 * (M * M) :=
    mul_le_mul hd h1 (by positivity) (by norm_num)
  nlinarith

theorem U3_L : 8 * U3 < 3 ^ 44030 := by
  unfold U3
  have hp : 0 < 3 ^ 44020 := by positivity
  rw [show (44030 : ℕ) = 44020 + 10 by norm_num, pow_add]
  generalize 3 ^ 44020 = a at hp ⊢
  omega

theorem pK_nat : 10 ^ 10499 ≤ 2 ^ 34878 := by decide +kernel

theorem pK : (10 : ℝ) ^ 10499 ≤ 2 ^ 34878 := by
  have h : ((10 ^ 10499 : ℕ) : ℝ) ≤ ((2 ^ 34878 : ℕ) : ℝ) := Nat.cast_le.2 pK_nat
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

theorem hnum_of5 {K K0 d n N T : ℕ} (hK0 : K0 ≤ K) (hc1 : 46211 * d * N < 10 ^ 5 * 3 ^ n)
    (hrow : 10 ^ 5 * N + 10 ^ 5 * 3 ^ n * (N * (n + 1) + 2 * 44030 + n) + 46211 * d * N * K0 <
      10 ^ 5 * 3 ^ n * K0)
    (hT2 : 10 ^ 5 * T ≤ 46211 * d * K + 10 ^ 5) :
    T * N + 3 ^ n * (N * (n + 1) + 2 * 44030 + n) < 3 ^ n * K := by
  zify at hK0 hc1 hrow hT2 ⊢
  have hpq : (0 : ℤ) ≤ 10 ^ 5 * 3 ^ n - 46211 * d * N := by linarith
  have A := mul_le_mul_of_nonneg_left hK0 hpq
  have hNz : (0 : ℤ) ≤ N := by positivity
  have B := mul_le_mul_of_nonneg_right hT2 hNz
  nlinarith

set_option maxHeartbeats 2000000 in
theorem no_two_level_cycle_row5 {K S d n k K0 : ℕ} (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hK10 : 10 ^ 20 ≤ K0) (hK0 : K0 ≤ K) (hK200 : K ≤ 10 ^ 10499) (hd4 : d ≤ 12000)
    (hΛ : 1 ≤ (d : ℝ) * K * ((S : ℝ) * Real.log 2 - K * Real.log 3))
    (hkn : 10 ^ 6 * k ≤ 415037 * (n - 1))
    (hc1 : 46211 * d * (7 ^ k * 3 ^ (n - 2 * k)) < 10 ^ 5 * 3 ^ n)
    (hrow : 10 ^ 5 * (7 ^ k * 3 ^ (n - 2 * k)) +
      10 ^ 5 * 3 ^ n * ((7 ^ k * 3 ^ (n - 2 * k)) * (n + 1) + 2 * 44030 + n) +
      46211 * d * (7 ^ k * 3 ^ (n - 2 * k)) * K0 < 10 ^ 5 * 3 ^ n * K0) : False := by
  have hKK20 : 100000000000000000000 ≤ K := by
    have : (10 : ℕ) ^ 20 = 100000000000000000000 := by norm_num
    omega
  have hKK : 10000000000 ≤ K := by omega
  have hK : 0 < K := by omega
  have : NeZero K := ⟨by omega⟩
  set u := ((S : ZMod K)⁻¹).val with hudef
  have hu' : S * u % K = 1 % K := by
    have h1 : ((S * u : ℕ) : ZMod K) = ((1 : ℕ) : ZMod K) := by
      push_cast
      rw [hudef, ZMod.natCast_zmod_val]
      exact ZMod.coe_mul_inv_eq_one S hcop
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  set Y : ℕ → ℤ := fun n => (Yn K u x h n : ℤ) with hY
  set F : ℕ → ℤ := fun n => (Fn K u h n : ℤ) with hF
  have hYd : ∀ n, Y (n + K) = 2 * Y n := fun n => by
    simp only [hY]; exact_mod_cast Yn_wrap hK u x h n
  have hFd : ∀ n, F (n + K) = 2 * F n := fun n => by
    simp only [hF]; exact_mod_cast Fn_wrap hK u h n
  have hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r := fun r hr => by
    simp only [hY, hF]; exact_mod_cast rank_rec hK hu' hx hstep hh hhp he hr
  have hF12 : ∀ r < K, F r = 1 ∨ F r = 2 := fun r hr => by
    simp only [hF]
    rw [Fn_lt hr]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hh (idx K u r)) with h0 | h0
    · right; rw [h0]; norm_num
    · left; rw [h0]; norm_num
  have hY0 : 0 < Y 0 := by
    simp only [hY]
    rw [Yn_lt hK]
    have := hodd (idx K u 0)
    have hx0 : 0 < x (idx K u 0) := by omega
    exact_mod_cast Nat.mul_pos (by positivity) hx0
  have hpos : ∀ r < K, 0 < Y r := fun r hr => by
    simp only [hY]
    rw [Yn_lt hr]
    have := hodd (idx K u r)
    have hx0 : 0 < x (idx K u r) := by omega
    exact_mod_cast Nat.mul_pos (by positivity) hx0
  set Λ : ℝ := (S : ℝ) * Real.log 2 - K * Real.log 3 with hΛdef
  have hKr : (10000000000 : ℝ) ≤ K := by exact_mod_cast hKK
  have hKr20 : (100000000000000000000 : ℝ) ≤ K := by exact_mod_cast hKK20
  have hKpos : (0 : ℝ) < K := by linarith
  have hdr : (d : ℝ) ≤ 12000 := by exact_mod_cast hd4
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  -- Λ > 0
  have hΛpos : 0 < Λ := by
    rcases lt_or_ge 0 Λ with h0 | h0
    · exact h0
    · have : (d : ℝ) * K * Λ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      linarith
  -- Λ ≤ (2 + log K)/3 < 800
  have hall := TwoLevelD0Harm.pos_all hK hYd hpos
  have hlam := TwoLevelD0Harm.lam_le (TwoLevelD0Harm.prod_id hYd hall hrec) hpos
    (fun r hr => by rcases hF12 r hr with h0 | h0 <;> rw [h0] <;> norm_num)
  have hterm : ∀ r ∈ range K, (F r : ℝ) / (3 * Y r) = 1 / 3 * (1 / (x (idx K u r) : ℝ)) := by
    intro r hr
    have hr' := mem_range.1 hr
    simp only [hF, hY]
    rw [Fn_lt hr', Yn_lt hr']
    have hx0 : (0 : ℝ) < x (idx K u r) := by
      have := hodd (idx K u r); exact_mod_cast (by omega : 0 < x (idx K u r))
    push_cast
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum] at hlam
  have hrs := recip_sum (K := K) (fun r => x (idx K u r))
    (fun r _ => by have := hodd (idx K u r); omega)
    (fun r s hr hs hrs => by
      have h1 := hinj _ _ hrs
      have i1 : idx K u r < K := Nat.mod_lt _ hK
      have i2 : idx K u s < K := Nat.mod_lt _ hK
      rw [Nat.mod_eq_of_lt i1, Nat.mod_eq_of_lt i2] at h1
      rw [← rank_idx hu' hr, ← rank_idx hu' hs, h1])
  have hlogK : Real.log K ≤ 34878 * Real.log 2 := by
    rw [show (34878 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 34878) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log hKpos
    have : (K : ℝ) ≤ (10 : ℝ) ^ 10499 := by exact_mod_cast hK200
    exact le_trans this pK
  have hΛup : Λ < 8100 := by
    have : Λ ≤ 1 / 3 * (2 + Real.log K) := by
      have := mul_le_mul_of_nonneg_left hrs (by norm_num : (0 : ℝ) ≤ 1 / 3)
      linarith
    linarith
  -- bounds on S
  have hβ := TwoLevelSpacing.beta_bounds
  have hβl : Real.logb 2 3 * Real.log 2 = Real.log 3 := by
    rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hSeq : (S : ℝ) * Real.log 2 = K * Real.logb 2 3 * Real.log 2 + Λ := by
    rw [hΛdef, mul_assoc, hβl]; ring
  have hSlo : (K : ℝ) * (176251 / 111202) * Real.log 2 < S * Real.log 2 := by
    rw [hSeq]
    have := mul_lt_mul_of_pos_left hβ.1 hKpos
    clear hK200
    nlinarith
  have hSlo' : (K : ℝ) * (176251 / 111202) < S :=
    lt_of_mul_lt_mul_right hSlo (by linarith)
  have hShi : (S : ℝ) * 1000000 ≤ K * 1584963 := by
    have h1 : (S : ℝ) * Real.log 2 < K * (301994 / 190537) * Real.log 2 + 8100 := by
      rw [hSeq]
      have := mul_lt_mul_of_pos_left hβ.2 hKpos
      clear hK200
      nlinarith
    clear hK200
    nlinarith
  have hKS : K + 3 ≤ S := by
    have : (K : ℝ) + 3 < S := by linarith
    exact_mod_cast this.le
  have hSn : S * 1000000 ≤ K * 1584963 := by exact_mod_cast hShi
  have hS2 : S < 2 * K := by omega
  have hk : K * k + (n - 1) * S ≤ 2 * (n - 1) * K := by
    have e1 : 10 ^ 6 * (K * k + (n - 1) * S) ≤ 10 ^ 6 * (2 * (n - 1) * K) := by
      calc 10 ^ 6 * (K * k + (n - 1) * S) = K * (10 ^ 6 * k) + (n - 1) * (S * 1000000) := by ring
        _ ≤ K * (415037 * (n - 1)) + (n - 1) * (K * 1584963) := by gcongr
        _ = 10 ^ 6 * (2 * (n - 1) * K) := by ring
    exact Nat.le_of_mul_le_mul_left e1 (by norm_num)
  -- spacing
  have hnear : ∀ l : ℕ, 1 ≤ l → l ≤ 44030 → ∀ m : ℤ,
      |(l : ℝ) * S - m * K| ≤ 2 → False := by
    intro l hl1 hl2 m hm
    have hsp := spacing5 hl1 hl2 m
    have key : (K : ℝ) * Real.log 2 * ((l : ℝ) * Real.logb 2 3 - m) =
        Real.log 2 * ((l : ℝ) * S - m * K) - l * Λ := by
      rw [hΛdef]; linear_combination ((K : ℝ) * l) * hβl
    have hl : (l : ℝ) ≤ 44030 := by exact_mod_cast hl2
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hlg0 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have b1 : |Real.log 2 * ((l : ℝ) * S - m * K)| ≤ 1 * 2 := by
      rw [abs_mul, abs_of_pos hlg0]
      exact mul_le_mul (by linarith) hm (abs_nonneg _) (by norm_num)
    have b1' := abs_le.1 b1
    have b2 : (l : ℝ) * Λ ≤ 44030 * 8100 := mul_le_mul hl hΛup.le hΛpos.le (by norm_num)
    have b2' : (0 : ℝ) ≤ l * Λ := mul_nonneg hl0 hΛpos.le
    have b3 : (100000000000000000000 : ℝ) * (69 / 100) ≤ K * Real.log 2 :=
      mul_le_mul hKr20 (by linarith) (by norm_num) (by positivity)
    have hKl : (0 : ℝ) < K * Real.log 2 := by positivity
    rcases lt_abs.1 hsp with h0 | h0
    · have := mul_lt_mul_of_pos_left h0 hKl
      linarith
    · have := mul_lt_mul_of_pos_left h0 hKl
      linarith
  have hsp : ∀ l, 1 ≤ l → l ≤ 44030 → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K := by
    intro l hl1 hl2
    have hdm := Nat.div_add_mod (l * S) K
    have hlt := Nat.mod_lt (l * S) hK
    constructor
    · by_contra hc
      apply hnear l hl1 hl2 ((l * S / K : ℕ) : ℤ)
      have : ((l * S : ℕ) : ℝ) = K * ((l * S / K : ℕ) : ℝ) + ((l * S % K : ℕ) : ℝ) := by
        exact_mod_cast hdm.symm
      have hr : ((l * S % K : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : l * S % K ≤ 2)
      have hr0 : (0 : ℝ) ≤ ((l * S % K : ℕ) : ℝ) := Nat.cast_nonneg _
      have e2 : (l : ℝ) * S - (((l * S / K : ℕ) : ℤ) : ℝ) * K = ((l * S % K : ℕ) : ℝ) := by
        rw [Int.cast_natCast]; push_cast at this; linarith
      rw [e2, abs_le]; constructor <;> linarith
    · by_contra hc
      apply hnear l hl1 hl2 ((l * S / K : ℕ) + 1 : ℤ)
      have : ((l * S : ℕ) : ℝ) = K * ((l * S / K : ℕ) : ℝ) + ((l * S % K : ℕ) : ℝ) := by
        exact_mod_cast hdm.symm
      have hr : (K : ℝ) ≤ ((l * S % K : ℕ) : ℝ) + 2 := by
        exact_mod_cast (by omega : K ≤ l * S % K + 2)
      have hr0 : ((l * S % K : ℕ) : ℝ) < K := by exact_mod_cast hlt
      have e2 : (l : ℝ) * S - ((((l * S / K : ℕ) : ℤ) + 1 : ℤ) : ℝ) * K =
          ((l * S % K : ℕ) : ℝ) - K := by
        rw [Int.cast_add, Int.cast_natCast, Int.cast_one]; push_cast at this; linarith
      rw [e2, abs_le]; constructor <;> linarith
  -- T
  set N : ℕ := 7 ^ k * 3 ^ (n - 2 * k) with hN
  obtain ⟨T, hTdef⟩ : ∃ T, T = 46211 * d * K / 10 ^ 5 + 1 := ⟨_, rfl⟩
  have hT1 : 46211 * d * K < 10 ^ 5 * T := by rw [hTdef]; exact (t_of _).1
  have hT2 : 10 ^ 5 * T ≤ 46211 * d * K + 10 ^ 5 := by rw [hTdef]; exact (t_of _).2
  have hT : 2 / 3 * (Real.log 2 + 1 / K) ≤ (T : ℝ) * Λ := by
    have hT1r : (46211 : ℝ) * d * K ≤ 10 ^ 5 * T := by exact_mod_cast hT1.le
    have hiK : (1 : ℝ) / K ≤ 1 / 10000000000 := one_div_le_one_div_of_le (by norm_num) hKr
    have : (46211 : ℝ) * (d * K * Λ) ≤ 10 ^ 5 * (T * Λ) := by
      have := mul_le_mul_of_nonneg_right hT1r hΛpos.le
      linarith
    linarith
  have hnum : T * N + 3 ^ n * (N * (n + 1) + 2 * 44030 + n) < 3 ^ n * K :=
    hnum_of5 hK0 hc1 hrow hT2
  -- element bound with U = B = 3^890
  have hU3 : 2 ≤ U3 := U3_two
  have hU : 3 ^ K * U3 ^ K < 2 ^ S * (U3 - 2) ^ K := by
    have hUr : ((U3 - 2 : ℕ) : ℝ) = (U3 : ℝ) - 2 := by
      rw [Nat.cast_sub hU3, Nat.cast_two]
    have hU3 : (2 : ℝ) < U3 := by
      have := U3_three
      exact_mod_cast (by omega : 2 < U3)
    have hUm : (0 : ℝ) < (U3 : ℝ) - 2 := by linarith
    suffices hR : (3 : ℝ) ^ K * (U3 : ℝ) ^ K < 2 ^ S * ((U3 : ℝ) - 2) ^ K by
      rw [← hUr] at hR; exact_mod_cast hR
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow]
    have hlg := Real.one_sub_inv_le_log_of_pos (show 0 < ((U3 : ℝ) - 2) / U3 by positivity)
    rw [Real.log_div hUm.ne' (by positivity), inv_div] at hlg
    have hfr : 1 - (U3 : ℝ) / (U3 - 2) = -(2 / (U3 - 2)) := by field_simp; ring
    rw [hfr] at hlg
    -- need K * 2/(U-2) < Λ
    have hK2 : (K : ℝ) ≤ 10 ^ 10499 := by exact_mod_cast hK200
    have hsmall : (K : ℝ) * (2 / (U3 - 2)) < Λ := by
      have hdK : 1 / ((d : ℝ) * K) ≤ Λ := by
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0; exfalso; norm_num at hΛ
        · have : (0 : ℝ) < d * K := by positivity
          rw [div_le_iff₀ this]; linarith
      have hd1 : (1 : ℝ) ≤ d := by
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0; exfalso; norm_num at hΛ
        · exact_mod_cast hd0
      have : (K : ℝ) * (2 / (U3 - 2)) < 1 / (d * K) := by
        rw [mul_div_assoc', div_lt_div_iff₀ hUm (by positivity)]
        exact small_of5 hKpos.le hK2 (Nat.cast_nonneg d) hdr
      linarith
    have := mul_le_mul_of_nonneg_left hlg hKpos.le
    linarith
  exact TwoLevelNoCycleLam.no_two_level_cycle_lam (L := 44030) (U := U3) (B := U3)
    (T := T) hKS hS2 hcop hk hx hodd hinj hstep hh hhp he hU3 hU
    (Nat.le_mul_of_pos_left _ (by positivity)) U3_L hsp hT hnum


set_option linter.constructorNameAsVariable false in
set_option exponentiation.threshold 4000 in
set_option maxRecDepth 100000 in
/-- **No two-level cycle with `10^2000 ≤ K ≤ 10^10499`** (cycle data only). -/
theorem no_two_level_cycle {K S : ℕ} {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hK1 : 10 ^ 2000 ≤ K) (hK2 : K ≤ 10 ^ 10499) : False := by
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) hK1
  have h32 := TwoLevelUncond.three_lt_two hK hx hodd hstep hhp he
  have hΛ : (K : ℝ) * Real.log 3 < S * Real.log 2 := by
    have : ((3 : ℝ)) ^ K < (2 : ℝ) ^ S := by exact_mod_cast h32
    have := Real.log_lt_log (by positivity) this
    rwa [Real.log_pow, Real.log_pow] at this
  have hkl := TwoLevelKLambda5.klam (K := K) (S := S) hK1 hK2 hΛ
  by_cases hg : Nat.gcd S K = 1
  · exact no_two_level_cycle_row5 (d := 12000) (n := 86) (k := 35) (K0 := 10 ^ 2000) hg hx hodd
      hinj hstep hh hhp he (by norm_num) hK1 hK2 (by norm_num) hkl (by norm_num) (by norm_num)
      (by norm_num)
  · have hg0 : 0 < Nat.gcd S K := Nat.gcd_pos_of_pos_right _ hK
    exact TwoLevelGcdCycle.no_gcd_cycle hK (by omega) hx hodd hinj hstep
      (fun i => le_trans (hh i) (by norm_num)) hhp he

end CollatzConjecture.TwoLevelRange5
