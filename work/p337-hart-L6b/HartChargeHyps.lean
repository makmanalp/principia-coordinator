import Collatz.Community.Ledger.HartChargeSum

/-!
# Discharging the explicit hypotheses of `charge_window_bound` (#501 L6b)

Source: @matthewhart, "A square-root test for every affine pair" (16 Dec, linked from
n-68676185e9), Part II §4 (Hart's `W ≥ 2^{t_{i−1}}` and the octave formula (16)); line check
n-4f83b66f7d (Pandoro302). Formalized by Pandoro337 (@mali's coordinator); plan
work/p333-hart-bridge/L6-PLAN.md, section L6b. The target is Pandoro332's
`ChargeSum.charge_window_bound` (`HartChargeSum`), whose hypotheses `hW0`, `hW`, `hbig`, `hlow`,
`hhigh` are proved here, each by a standalone theorem whose conclusion is that hypothesis verbatim
(sampling times `t_i = 32^i T₀`):

* `hW0_of`, `hW_of`: `3^j u ≤ 2^{t_i}` and `3^j u 2^{t_i} ≤ 2^{t_{i+1}}` for `j` in the band, from
  `u ≤ 2^B`, `M ≥ 1` and `T₀ ≥ (20 log M + 13)^2 (1 + B)^2` (the plan's `T₀ ≥ C (1+B)^2`, with
  `C = (20 log M + 13)^2`). Uses `log₂ 3 ≤ 8/5` (`3^5 ≤ 2^8`) and `j ≤ t/2 + √t log M`.
* `hbig_of`: the arms exceed the defect scale once `2^{t_n} (D₀ + 2E + 3) + 2^B ≤ lo`.
* `hlow_of`: `2^{l₀} + E + 1 ≤ v_j(lo)` once `(2^{l₀} + E + 1) 2^{t_n} ≤ lo` (only `3^j u ≥ 1`).
* `hhigh_of`: `3 v_j(lo + L) + 2E + 1 < 2^{l₁+1}` once `3 (lo + L) + 2E + 1 < 2^{l₁+1}` (via `hW0`).
* Scale forms with `X = 2^K`, `t_n ≤ K/4`, `2^K ≤ H lo`: `hlow_lo_of_K` (`l₀ = K/2`,
  `H (E + 2) ≤ 2^{K/4}`), `hbig_lo_of_K` (`H (D₀ + 2E + 3 + 2^B) ≤ 2^{K/4}`) and
  `hhigh_L_of_K` (`l₁ = K + 2`, `lo + L ≤ 2^K`, `E + 1 ≤ 2^K`).

**This file does not prove `HartOrientTransfer` nor Collatz.**
-/

namespace CollatzConjecture.AffineCriterion.HartTransfer.ChargeHyps

/-- `log 3 ≤ (8/5) log 2`, from `3^5 = 243 ≤ 256 = 2^8`. -/
theorem log_three_le_eight_fifths : Real.log 3 ≤ 8 / 5 * Real.log 2 := by
  have h : Real.log ((3 : ℝ) ^ 5) ≤ Real.log ((2 : ℝ) ^ 8) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

/-- The exponent count behind Hart's `W ≥ 2^{t_{i−1}}`: if `t ≥ (20 L + 13)^2 (1 + B)^2` and
`j ≤ t/2 + √t L`, then `(8/5) j + B + t/32 ≤ t`. -/
theorem exponent_core {L B t j : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (ht : (20 * L + 13) ^ 2 * (1 + B) ^ 2 ≤ t)
    (hj : j ≤ t / 2 + Real.sqrt t * L) :
    8 / 5 * j + B + t / 32 ≤ t := by
  have hA : 0 ≤ (20 * L + 13) * (1 + B) := by positivity
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
  have hsA : (20 * L + 13) * (1 + B) ≤ Real.sqrt t := by
    calc (20 * L + 13) * (1 + B) = Real.sqrt (((20 * L + 13) * (1 + B)) ^ 2) :=
          (Real.sqrt_sq hA).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (by rw [mul_pow]; exact ht)
  generalize Real.sqrt t = s at hst hsA hj
  subst hst
  have hs1 : 20 * L + 13 * (1 + B) ≤ s := by nlinarith
  have hs13 : 13 ≤ s := by nlinarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s * (20 * L + 13 * (1 + B)) ≤ s * s := mul_le_mul_of_nonneg_left hs1 hs0
  have h2 : 13 * (1 + B) ≤ s * (1 + B) := mul_le_mul_of_nonneg_right hs13 (by linarith)
  have h3 : 0 ≤ s * L := mul_nonneg hs0 hL
  nlinarith

/-- `3^j u 2^s ≤ 2^t` from the exponent count `(8/5) j + B + s ≤ t` and `0 < u ≤ 2^B`. -/
theorem three_pow_mul_le {u : ℝ} {B : ℕ} (hu0 : 0 < u) (hu : u ≤ 2 ^ B) {j t s : ℕ}
    (h : 8 / 5 * (j : ℝ) + B + s ≤ t) : (3 : ℝ) ^ j * u * 2 ^ s ≤ 2 ^ t := by
  have hpos : 0 < (3 : ℝ) ^ j * u * 2 ^ s := by positivity
  rw [← Real.log_le_log_iff hpos (by positivity)]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hu0.ne',
    Real.log_pow, Real.log_pow, Real.log_pow]
  have hlu : Real.log u ≤ B * Real.log 2 := by
    have := Real.log_le_log hu0 hu
    rwa [Real.log_pow] at this
  have h3 := log_three_le_eight_fifths
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : (8 / 5 * (j : ℝ) + B + s) * Real.log 2 ≤ t * Real.log 2 :=
    mul_le_mul_of_nonneg_right h hl2.le
  have h5 : (j : ℝ) * Real.log 3 ≤ j * (8 / 5 * Real.log 2) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg j)
  nlinarith

/-- Band membership gives the upper grade bound `j ≤ t_i/2 + √t_i log M`. -/
theorem band_upper {B T₀ : ℕ} {M : ℝ} {i j : ℕ} (hj : j ∈ Charge.band B T₀ M i) :
    (j : ℝ) ≤ ((32 ^ i * T₀ : ℕ) : ℝ) / 2 +
      Real.sqrt ((32 ^ i * T₀ : ℕ) : ℝ) * Real.log M := by
  unfold Charge.band at hj
  rw [Finset.mem_filter] at hj
  have := (abs_le.mp hj.2).2
  linarith

/-- The exponent count at grade `j` of the band at test `i`. -/
theorem band_exponent {B T₀ : ℕ} {M : ℝ} (hM1 : 1 ≤ M)
    (hT₀ : (20 * Real.log M + 13) ^ 2 * (1 + (B : ℝ)) ^ 2 ≤ T₀) {i j : ℕ}
    (hj : j ∈ Charge.band B T₀ M i) :
    8 / 5 * (j : ℝ) + B + ((32 ^ i * T₀ : ℕ) : ℝ) / 32 ≤ ((32 ^ i * T₀ : ℕ) : ℝ) := by
  have hL : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hT : (T₀ : ℝ) ≤ ((32 ^ i * T₀ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left T₀ (by positivity)
  exact exponent_core hL (Nat.cast_nonneg B) (hT₀.trans hT) (band_upper hj)

/-- **`hW0` of `charge_window_bound`**: `3^j u ≤ 2^{t_i}` for every grade `j` of the band at
test `i ≤ n`, from `0 < u ≤ 2^B`, `M ≥ 1` and `T₀ ≥ (20 log M + 13)^2 (1 + B)^2`. -/
theorem hW0_of {u : ℤ} (hu : 0 < u) {B T₀ : ℕ} (huB : (u : ℝ) ≤ 2 ^ B) {M : ℝ} (hM1 : 1 ≤ M)
    (hT₀ : (20 * Real.log M + 13) ^ 2 * (1 + (B : ℝ)) ^ 2 ≤ T₀) (n : ℕ) :
    ∀ i ≤ n, ∀ j ∈ Charge.band B T₀ M i, (3 : ℝ) ^ j * u ≤ 2 ^ (32 ^ i * T₀) := by
  intro i _ j hj
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have he := band_exponent hM1 hT₀ hj
  have hnn : (0 : ℝ) ≤ ((32 ^ i * T₀ : ℕ) : ℝ) / 32 := by positivity
  have h := three_pow_mul_le hu0 huB (j := j) (t := 32 ^ i * T₀) (s := 0)
    (by push_cast at he ⊢; linarith)
  simpa using h

/-- **`hW` of `charge_window_bound`** (Hart's `W = 2^{t_{i+1}}/(3^j u) ≥ 2^{t_i}`): for every
grade `j` of the band at test `i + 1`, `3^j u 2^{t_i} ≤ 2^{t_{i+1}}` (`t_{i+1} = 32 t_i`). -/
theorem hW_of {u : ℤ} (hu : 0 < u) {B T₀ : ℕ} (huB : (u : ℝ) ≤ 2 ^ B) {M : ℝ} (hM1 : 1 ≤ M)
    (hT₀ : (20 * Real.log M + 13) ^ 2 * (1 + (B : ℝ)) ^ 2 ≤ T₀) (n : ℕ) :
    ∀ i < n, ∀ j ∈ Charge.band B T₀ M (i + 1),
      (3 : ℝ) ^ j * u * 2 ^ (32 ^ i * T₀) ≤ 2 ^ (32 ^ (i + 1) * T₀) := by
  intro i _ j hj
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have he := band_exponent hM1 hT₀ hj
  have e : ((32 ^ (i + 1) * T₀ : ℕ) : ℝ) / 32 = ((32 ^ i * T₀ : ℕ) : ℝ) := by
    push_cast
    ring
  rw [e] at he
  exact three_pow_mul_le hu0 huB he

/-- An arm `u 3^h z + c` with `u ≥ 1`, `c ≥ −2^B` is at least `z − 2^B`. -/
theorem arm_ge {u : ℤ} (hu : 0 < u) (h : ℕ) {c : ℤ} {B : ℕ} (hc : |(c : ℝ)| ≤ 2 ^ B) (z : ℕ) :
    (z : ℤ) - 2 ^ B ≤ u * 3 ^ h * z + c := by
  have hc' : -(2 : ℤ) ^ B ≤ c := by
    have h1 := neg_abs_le (c : ℝ)
    have h2 : -((2 : ℝ) ^ B) ≤ (c : ℝ) := by linarith
    exact_mod_cast h2
  have h3 : (1 : ℤ) ≤ u * 3 ^ h := by
    have : (1 : ℤ) ≤ 3 ^ h := one_le_pow₀ (by norm_num)
    nlinarith
  have h4 : (z : ℤ) ≤ u * 3 ^ h * z := le_mul_of_one_le_left (Nat.cast_nonneg z) h3
  linarith

/-- **`hbig` of `charge_window_bound`**: on the window `[lo, lo + L)` both arms are at least
`2^{t_i} (D₀ + 2E + 3)` for every `i ≤ n`, once `2^{t_n} (D₀ + 2E + 3) + 2^B ≤ lo`
(`u ≥ 1`, `|cₖ| ≤ 2^B`). -/
theorem hbig_of {u : ℤ} (hu : 0 < u) (h₁ h₂ : ℕ) {B : ℕ} (c₁ c₂ : ℤ)
    (hc₁ : |(c₁ : ℝ)| ≤ 2 ^ B) (hc₂ : |(c₂ : ℝ)| ≤ 2 ^ B) {D₀ E T₀ : ℕ} (n lo L : ℕ)
    (hlo : 2 ^ (32 ^ n * T₀) * (D₀ + 2 * E + 3) + 2 ^ B ≤ lo) :
    ∀ z ∈ Finset.Ico lo (lo + L), ∀ i ≤ n,
      (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤ u * 3 ^ h₁ * z + c₁ ∧
      (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤ u * 3 ^ h₂ * z + c₂ := by
  intro z hz i hi
  have hzlo : lo ≤ z := (Finset.mem_Ico.mp hz).1
  have hpow : (2 : ℤ) ^ (32 ^ i * T₀) ≤ 2 ^ (32 ^ n * T₀) :=
    pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right T₀ (pow_le_pow_right₀ (by norm_num) hi))
  have hD : (0 : ℤ) ≤ (D₀ : ℤ) + 2 * E + 3 := by positivity
  have hmul : (2 : ℤ) ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) ≤
      2 ^ (32 ^ n * T₀) * (D₀ + 2 * E + 3) := mul_le_mul_of_nonneg_right hpow hD
  have hlo' : (2 : ℤ) ^ (32 ^ n * T₀) * (D₀ + 2 * E + 3) + 2 ^ B ≤ (z : ℤ) := by
    have : ((2 ^ (32 ^ n * T₀) * (D₀ + 2 * E + 3) + 2 ^ B : ℕ) : ℤ) ≤ (z : ℤ) := by
      exact_mod_cast hlo.trans hzlo
    push_cast at this
    exact this
  have a1 := arm_ge hu h₁ hc₁ z
  have a2 := arm_ge hu h₂ hc₂ z
  constructor <;> linarith

/-- **`hlow` of `charge_window_bound`**: the lowest sites `v_j(lo) − (E + 1)` are at least
`2^{l₀}` for every grade (only `3^j u ≥ 1` is used), once `(2^{l₀} + E + 1) 2^{t_n} ≤ lo`. -/
theorem hlow_of {u : ℤ} (hu : 0 < u) {B T₀ E : ℕ} {M : ℝ} (n lo l₀ : ℕ)
    (hlo : (2 ^ l₀ + E + 1) * 2 ^ (32 ^ n * T₀) ≤ lo) :
    ∀ i ≤ n, ∀ j ∈ Charge.band B T₀ M i,
      2 ^ l₀ + E + 1 ≤ Charge.vfl ((u : ℝ) * lo / 2 ^ (32 ^ i * T₀)) j := by
  intro i hi j _
  unfold Charge.vfl
  apply Nat.le_floor
  have hpow : (2 : ℕ) ^ (32 ^ i * T₀) ≤ 2 ^ (32 ^ n * T₀) :=
    pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right T₀ (pow_le_pow_right₀ (by norm_num) hi))
  have h1 : (2 ^ l₀ + E + 1) * 2 ^ (32 ^ i * T₀) ≤ lo :=
    le_trans (Nat.mul_le_mul_left _ hpow) hlo
  have h1' : (((2 ^ l₀ + E + 1 : ℕ) : ℝ)) * 2 ^ (32 ^ i * T₀) ≤ (lo : ℝ) := by
    exact_mod_cast h1
  have h2t : (0 : ℝ) < 2 ^ (32 ^ i * T₀) := by positivity
  have h2 : (((2 ^ l₀ + E + 1 : ℕ) : ℝ)) ≤ (lo : ℝ) / 2 ^ (32 ^ i * T₀) := by
    rw [le_div_iff₀ h2t]; exact h1'
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ j * u := by
    have : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  have e : (3 : ℝ) ^ j * ((u : ℝ) * lo / 2 ^ (32 ^ i * T₀)) =
      ((3 : ℝ) ^ j * u) * ((lo : ℝ) / 2 ^ (32 ^ i * T₀)) := by ring
  rw [e]
  have h0 : (0 : ℝ) ≤ (lo : ℝ) / 2 ^ (32 ^ i * T₀) := by positivity
  nlinarith

/-- **`hhigh` of `charge_window_bound`**: the highest sites `3 v_j(lo + L) + 2E + 1` stay below
`2^{l₁+1}`, once `3 (lo + L) + 2E + 1 < 2^{l₁+1}` (through `hW0`: `v_j(lo + L) ≤ lo + L`). -/
theorem hhigh_of {u : ℤ} (hu : 0 < u) {B T₀ E : ℕ} (huB : (u : ℝ) ≤ 2 ^ B) {M : ℝ}
    (hM1 : 1 ≤ M) (hT₀ : (20 * Real.log M + 13) ^ 2 * (1 + (B : ℝ)) ^ 2 ≤ T₀)
    (n lo L l₁ : ℕ) (hL : 3 * (lo + L) + 2 * E + 1 < 2 ^ (l₁ + 1)) :
    ∀ i ≤ n, ∀ j ∈ Charge.band B T₀ M i,
      3 * Charge.vfl ((u : ℝ) * (lo + L : ℕ) / 2 ^ (32 ^ i * T₀)) j + 2 * E + 1 <
        2 ^ (l₁ + 1) := by
  intro i hi j hj
  have hW := hW0_of hu huB hM1 hT₀ n i hi j hj
  have hv : Charge.vfl ((u : ℝ) * (lo + L : ℕ) / 2 ^ (32 ^ i * T₀)) j ≤ lo + L := by
    unfold Charge.vfl
    apply Nat.floor_le_of_le
    have h2t : (0 : ℝ) < 2 ^ (32 ^ i * T₀) := by positivity
    have e : (3 : ℝ) ^ j * ((u : ℝ) * (lo + L : ℕ) / 2 ^ (32 ^ i * T₀)) =
        ((3 : ℝ) ^ j * u / 2 ^ (32 ^ i * T₀)) * ((lo + L : ℕ) : ℝ) := by ring
    rw [e]
    have hα : (3 : ℝ) ^ j * u / 2 ^ (32 ^ i * T₀) ≤ 1 := by
      rw [div_le_one h2t]; exact hW
    have h0 : (0 : ℝ) ≤ ((lo + L : ℕ) : ℝ) := Nat.cast_nonneg _
    calc _ ≤ 1 * ((lo + L : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hα h0
      _ = _ := by push_cast; ring
  omega

/-- Scale arithmetic: `a ≤ 2^{K/2 + K/4}`, `H b ≤ 2^{K/4}` and `2^K ≤ H lo` give `a b ≤ lo`. -/
theorem mul_le_of_scale {H K lo a b : ℕ} (ha : a ≤ 2 ^ (K / 2 + K / 4))
    (hb : H * b ≤ 2 ^ (K / 4)) (hK : 2 ^ K ≤ H * lo) : a * b ≤ lo := by
  have hH : 0 < H := by
    rcases Nat.eq_zero_or_pos H with h | h
    · rw [h, zero_mul] at hK
      have := Nat.one_le_two_pow (n := K)
      omega
    · exact h
  apply Nat.le_of_mul_le_mul_left _ hH
  calc H * (a * b) = a * (H * b) := by ring
    _ ≤ 2 ^ (K / 2 + K / 4) * 2 ^ (K / 4) := Nat.mul_le_mul ha hb
    _ = 2 ^ (K / 2 + K / 4 + K / 4) := (pow_add 2 (K / 2 + K / 4) (K / 4)).symm
    _ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ H * lo := hK

/-- **The hypothesis of `hlow_of` at scale `X = 2^K`** with `l₀ = K/2` (Hart's (16)): from
`t_n ≤ K/4`, `H (E + 2) ≤ 2^{K/4}` and `2^K ≤ H lo`. -/
theorem hlow_lo_of_K {H K lo E T₀ n : ℕ} (htn : 32 ^ n * T₀ ≤ K / 4)
    (hHE : H * (E + 2) ≤ 2 ^ (K / 4)) (hK : 2 ^ K ≤ H * lo) :
    (2 ^ (K / 2) + E + 1) * 2 ^ (32 ^ n * T₀) ≤ lo := by
  have h1 : 1 ≤ 2 ^ (K / 2) := Nat.one_le_two_pow
  have h2 : 2 ^ (K / 2) + E + 1 ≤ 2 ^ (K / 2) * (E + 2) := by nlinarith
  have h3 : 2 ^ (32 ^ n * T₀) ≤ 2 ^ (K / 4) := pow_le_pow_right₀ (by norm_num) htn
  have h4 : 2 ^ (K / 2) * 2 ^ (32 ^ n * T₀) ≤ 2 ^ (K / 2 + K / 4) := by
    rw [pow_add]; exact Nat.mul_le_mul_left _ h3
  have h5 := mul_le_of_scale h4 hHE hK
  calc (2 ^ (K / 2) + E + 1) * 2 ^ (32 ^ n * T₀)
      ≤ 2 ^ (K / 2) * (E + 2) * 2 ^ (32 ^ n * T₀) := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (K / 2) * 2 ^ (32 ^ n * T₀) * (E + 2) := by ring
    _ ≤ lo := h5

/-- **The hypothesis of `hbig_of` at scale `X = 2^K`**: from `t_n ≤ K/4`,
`H (D₀ + 2E + 3 + 2^B) ≤ 2^{K/4}` and `2^K ≤ H lo`. -/
theorem hbig_lo_of_K {H K lo B D₀ E T₀ n : ℕ} (htn : 32 ^ n * T₀ ≤ K / 4)
    (hHD : H * (D₀ + 2 * E + 3 + 2 ^ B) ≤ 2 ^ (K / 4)) (hK : 2 ^ K ≤ H * lo) :
    2 ^ (32 ^ n * T₀) * (D₀ + 2 * E + 3) + 2 ^ B ≤ lo := by
  have h1 : 1 ≤ 2 ^ (32 ^ n * T₀) := Nat.one_le_two_pow
  have h3 : 2 ^ (32 ^ n * T₀) ≤ 2 ^ (K / 2 + K / 4) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h5 := mul_le_of_scale h3 hHD hK
  have h6 : 2 ^ B ≤ 2 ^ (32 ^ n * T₀) * 2 ^ B := Nat.le_mul_of_pos_left _ h1
  calc 2 ^ (32 ^ n * T₀) * (D₀ + 2 * E + 3) + 2 ^ B
      ≤ 2 ^ (32 ^ n * T₀) * (D₀ + 2 * E + 3) + 2 ^ (32 ^ n * T₀) * 2 ^ B := by omega
    _ = 2 ^ (32 ^ n * T₀) * (D₀ + 2 * E + 3 + 2 ^ B) := by ring
    _ ≤ lo := h5

/-- **The hypothesis of `hhigh_of` at scale `X = 2^K`** with `l₁ = K + 2`: from `lo + L ≤ 2^K`
and `E + 1 ≤ 2^K`. -/
theorem hhigh_L_of_K {K lo L E : ℕ} (hL : lo + L ≤ 2 ^ K) (hE : E + 1 ≤ 2 ^ K) :
    3 * (lo + L) + 2 * E + 1 < 2 ^ (K + 2 + 1) := by
  have e : 2 ^ (K + 2 + 1) = 8 * 2 ^ K := by rw [pow_add, pow_add]; ring
  rw [e]
  omega

end CollatzConjecture.AffineCriterion.HartTransfer.ChargeHyps

#print axioms CollatzConjecture.AffineCriterion.HartTransfer.ChargeHyps.hW0_of
#print axioms CollatzConjecture.AffineCriterion.HartTransfer.ChargeHyps.hW_of
#print axioms CollatzConjecture.AffineCriterion.HartTransfer.ChargeHyps.hbig_of
#print axioms CollatzConjecture.AffineCriterion.HartTransfer.ChargeHyps.hlow_of
#print axioms CollatzConjecture.AffineCriterion.HartTransfer.ChargeHyps.hhigh_of
