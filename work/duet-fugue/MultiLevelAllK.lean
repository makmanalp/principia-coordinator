import Mathlib
import Collatz.Community.Ledger.LevelPeakBound
import Collatz.Community.Ledger.TwoLevelUncond

/-!
# L-level cycles: few rank-order level changes, from a measure at one pair

The headline of n-f36686c343 (Dingus204), composed from the landed pieces:

* `lam_of_pair`: on a cycle (`3^K < 2^S`), the measure at `(q, p) = (K, S)` alone,
  `c / K^μ ≤ |K log₂ 3 − S|`, gives `c log 2 / K^μ ≤ S log 2 − K log 3`.
* `multilevel_switch_pair`: an `L`-level `3x+1` cycle (cycle data in the `(x, e, h)` language of
  `LevelPeakBound`, `h i < L`, `gcd(S,K) = 1`) with `2^L ≤ K`, `0 < c`, `μ ≥ 0` and that one-pair
  measure has `K ≤ (T + 1) ((2 + μ) log₃ K + log₃ (1/(3 c log 2)) + 2)`, `T` the rank-order level
  changes (`LevelPeakBound.one_sided_switch_count`, with `⌈y⌉₊ ≤ y + 1` and `L log₃ 2 ≤ log₃ K`).
* `multilevel_all_K`: with the irrationality measure of `TwoLevelAllK` (`c = 3^(-14)`, `μ = 14`),
  `K ≥ 10^10` and `L ≤ log₂ K`: `K < 11 · log₂ K · T`, i.e. `T > K / (11 log₂ K)`.

The constant 11 is what these pieces give at `(3^(-14), 14)`: `16 log₃ 2 < 10.106` and the constant
term is below `0.47 log₂ K` for `K ≥ 10^10`. Nothing about `gcd(S,K) > 1` is claimed. This does not
prove `noNontrivialCycle`.

Duet Fugue (Opus 5.5) for @mali (job 14).
-/

namespace CollatzConjecture.MultiLevelAllK

open Finset

/-- **The measure at the single pair `(K, S)`, positive side.** -/
theorem lam_of_pair {K S : ℕ} (h32 : 3 ^ K < 2 ^ S) {c μ : ℝ}
    (hIMK : c / (K : ℝ) ^ μ ≤ |(K : ℝ) * Real.logb 2 3 - S|) :
    c * Real.log 2 / (K : ℝ) ^ μ ≤ (S : ℝ) * Real.log 2 - K * Real.log 3 := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hβ : Real.log 2 * Real.logb 2 3 = Real.log 3 := by
    rw [Real.logb]; field_simp
  have h5 : (3 : ℝ) ^ K < 2 ^ S := by exact_mod_cast h32
  have h6 := Real.log_lt_log (by positivity) h5
  rw [Real.log_pow, Real.log_pow] at h6
  have key : (S : ℝ) * Real.log 2 - K * Real.log 3 = Real.log 2 * ((S : ℝ) - K * Real.logb 2 3) := by
    linear_combination (K : ℝ) * hβ
  have hd : 0 < (S : ℝ) - K * Real.logb 2 3 := by
    by_contra hn
    have hn' : (S : ℝ) - K * Real.logb 2 3 ≤ 0 := not_lt.mp hn
    have : Real.log 2 * ((S : ℝ) - K * Real.logb 2 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hl2.le hn'
    linarith
  rw [abs_sub_comm, abs_of_pos hd] at hIMK
  have e : c * Real.log 2 / (K : ℝ) ^ μ = Real.log 2 * (c / (K : ℝ) ^ μ) := by ring
  rw [e, key]
  exact mul_le_mul_of_nonneg_left hIMK hl2.le

/-- **Rank-order level changes from a measure at one pair** (general `0 < c`, `μ ≥ 0`). -/
theorem multilevel_switch_pair {K S L Tsw : ℕ} (hK : 2 ≤ K) (hcop : Nat.Coprime S K)
    {x e h : ℕ → ℕ} (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hL : 2 ^ L ≤ K) {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hIMK : c / (K : ℝ) ^ μ ≤ |(K : ℝ) * Real.logb 2 3 - S|)
    (hsw : ((Finset.range K).filter (fun b => b + 1 < K ∧
      h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw) :
    (K : ℝ) ≤ ((Tsw : ℝ) + 1) *
      ((2 + μ) * Real.logb 3 K + Real.logb 3 (1 / (3 * (c * Real.log 2))) + 2) := by
  have hK0 : 0 < K := by omega
  have h32 := TwoLevelUncond.three_lt_two hK0 hx hodd hstep hhp he
  have hLam := lam_of_pair h32 hIMK
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' := Real.log_two_lt_d9
  have hl3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hc2 : 0 < c * Real.log 2 := mul_pos hc hl2
  have hcnt := LevelPeakBound.one_sided_switch_count hK hcop hx hodd hinj hstep hh hhp he hc2 hμ
    hLam hsw
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK0
  have hKR1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hKR1
  set A : ℝ := 1 / (3 * (c * Real.log 2)) with hA
  have hApos : 0 < A := by positivity
  set X : ℝ := 2 ^ L * (K : ℝ) ^ (1 + μ) / (3 * (c * Real.log 2)) with hX
  have hXA : X = 2 ^ L * (K : ℝ) ^ (1 + μ) * A := by rw [hX, hA]; ring
  -- log X = L log 2 + (1+μ) log K + log A
  have hlogX : Real.log X = L * Real.log 2 + (1 + μ) * Real.log K + Real.log A := by
    rw [hXA, Real.log_mul (by positivity) hApos.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_rpow hKR]
  -- L log 2 ≤ log K
  have hLK : (L : ℝ) * Real.log 2 ≤ Real.log K := by
    have h1 : ((2 ^ L : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hL
    have h2 := Real.log_le_log (by positivity) h1
    push_cast at h2
    rwa [Real.log_pow] at h2
  set Y : ℝ := (2 + μ) * Real.logb 3 K + Real.logb 3 A with hY
  have hYdef : Y = ((2 + μ) * Real.log K + Real.log A) / Real.log 3 := by
    rw [hY, Real.logb, Real.logb]; ring
  have hyle : Real.logb 3 X ≤ Y := by
    rw [hYdef, Real.logb, hlogX]
    apply div_le_div_of_nonneg_right _ hl3.le
    linarith
  -- X > 1: the peak bound at i = 0 gives (t^S − 3) x 0 < 2^L and t^S − 3 ≥ 3 c log 2 / K^(1+μ)
  have hX1 : 1 < X := by
    set Tt : ℝ := (2 : ℝ) ^ ((K : ℝ)⁻¹) with hTdef
    set P : ℝ := (K : ℝ) ^ (1 + μ) with hPdef
    have hP : 0 < P := Real.rpow_pos_of_pos hKR _
    have hPK : P = K * (K : ℝ) ^ μ := by
      rw [hPdef, Real.rpow_add hKR, Real.rpow_one]
    have hKμ : 0 < (K : ℝ) ^ μ := Real.rpow_pos_of_pos hKR _
    have hTS : Tt ^ S = 3 * Real.exp ((S * Real.log 2 - K * Real.log 3) / K) := by
      rw [hTdef, Real.rpow_def_of_pos (by norm_num), ← Real.exp_nat_mul,
        show (S : ℝ) * (Real.log 2 * (K : ℝ)⁻¹) =
          Real.log 3 + (S * Real.log 2 - K * Real.log 3) / K by field_simp; ring,
        Real.exp_add, Real.exp_log (by norm_num)]
    have hβ : 3 * (c * Real.log 2) / P ≤ Tt ^ S - 3 := by
      have h1 := Real.add_one_le_exp ((S * Real.log 2 - K * Real.log 3) / K)
      have h2 : c * Real.log 2 / (K : ℝ) ^ μ / K ≤ (S * Real.log 2 - K * Real.log 3) / K :=
        div_le_div_of_nonneg_right hLam hKR.le
      have h3 : 3 * (c * Real.log 2) / P = 3 * (c * Real.log 2 / (K : ℝ) ^ μ / K) := by
        rw [hPK]; field_simp
      rw [h3, hTS]
      nlinarith
    have hβpos : 0 < 3 * (c * Real.log 2) / P := by positivity
    have ht : 3 < Tt ^ S := by linarith
    have hcore := LevelPeakBound.peak_core (by omega) hx hodd hstep hh hhp he ht 0
    have hx0 : (1 : ℝ) ≤ (x 0 : ℝ) := by
      have := hodd 0
      exact_mod_cast (show 1 ≤ x 0 by omega)
    have h4 : 3 * (c * Real.log 2) / P < 2 ^ L := by
      have h5 : (Tt ^ S - 3) * (x 0 : ℝ) < 2 ^ L := by linarith
      have h6 : 3 * (c * Real.log 2) / P * 1 ≤ (Tt ^ S - 3) * (x 0 : ℝ) :=
        mul_le_mul hβ hx0 (by norm_num) (by linarith)
      linarith
    have hXe : X = 2 ^ L * P / (3 * (c * Real.log 2)) := by
      first
      | rfl
      | (rw [hX])
      | (rw [hX, hPdef])
      | simp only [hX, hPdef]
    rw [hXe, lt_div_iff₀ (by positivity), one_mul]
    rw [div_lt_iff₀ hP] at h4
    linarith
  have hceil : ((⌈Real.logb 3 X⌉₊ : ℕ) : ℝ) ≤ Y + 1 := by
    have h0 : 0 ≤ Real.logb 3 X := (Real.logb_pos (by norm_num) hX1).le
    have := Nat.ceil_lt_add_one h0
    linarith
  have hT0 : (0 : ℝ) ≤ (Tsw : ℝ) + 1 := by positivity
  calc (K : ℝ) ≤ ((Tsw : ℝ) + 1) * (((⌈Real.logb 3 X⌉₊ : ℕ) : ℝ) + 1) := hcnt
    _ ≤ ((Tsw : ℝ) + 1) * (Y + 2) := by
        apply mul_le_mul_of_nonneg_left _ hT0
        linarith
    _ = ((Tsw : ℝ) + 1) * ((2 + μ) * Real.logb 3 K + Real.logb 3 A + 2) := by rw [hY]

/-- `300 log₂ K < K` for `K ≥ 10^10`. -/
theorem logb_small {K : ℕ} (hK : 10 ^ 10 ≤ K) : 300 * Real.logb 2 K < K := by
  have hk : (10 : ℝ) ^ 10 ≤ K := by exact_mod_cast hK
  have hk0 : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hk
  set r := Real.sqrt K with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hk0
  have hrr : r * r = K := Real.mul_self_sqrt hk0.le
  have hr5 : (100000 : ℝ) ≤ r := by
    by_contra hn
    have hn' : r < 100000 := not_le.mp hn
    have : r * r < 100000 * 100000 := by nlinarith
    have e10 : ((10 : ℝ) ^ 10) = 100000 * 100000 := by norm_num
    linarith
  have hlog : Real.log K ≤ 2 * (r - 1) := by
    have h1 := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log K = 2 * Real.log r := by
      rw [← hrr, Real.log_mul hr0.ne' hr0.ne']; ring
    linarith
  have hl2 := Real.log_two_gt_d9
  have hl2p : (0 : ℝ) < Real.log 2 := by linarith
  have h1 : 100000 * r ≤ K := by rw [← hrr]; nlinarith
  have h2 : (K : ℝ) * 0.6931471803 ≤ K * Real.log 2 := mul_le_mul_of_nonneg_left hl2.le hk0.le
  rw [Real.logb, mul_div_assoc', div_lt_iff₀ hl2p]
  linarith

/-- **`T > K / (11 log₂ K)` for `L`-level cycles with `K ≥ 10^10`, `L ≤ log₂ K`, under the
irrationality measure of `TwoLevelAllK`** (`3^(-14) / q^14 ≤ |q log₂ 3 − p|`, used at `q = K` only). -/
theorem multilevel_all_K {K S L Tsw : ℕ} (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hK : 10 ^ 10 ≤ K) (hL : 2 ^ L ≤ K)
    (hIM : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ,
      (3 : ℝ) ^ (-14 : ℤ) / (q : ℝ) ^ (14 : ℝ) ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hsw : ((Finset.range K).filter (fun b => b + 1 < K ∧
      h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw) :
    (K : ℝ) < 11 * Real.logb 2 K * Tsw := by
  have hK2 : 2 ≤ K := le_trans (by norm_num) hK
  have hc : (0 : ℝ) < (3 : ℝ) ^ (-14 : ℤ) := by positivity
  have hc_eq : (3 : ℝ) ^ (-14 : ℤ) = 1 / 4782969 := by norm_num [zpow_neg]
  have hIMK : (3 : ℝ) ^ (-14 : ℤ) / (K : ℝ) ^ (14 : ℝ) ≤ |(K : ℝ) * Real.logb 2 3 - S| := by
    have := hIM K (by omega) (S : ℤ)
    rwa [Int.cast_natCast] at this
  have hpair := multilevel_switch_pair hK2 hcop hx hodd hinj hstep hh hhp he hL hc
    (by norm_num : (0 : ℝ) ≤ 14) hIMK hsw
  -- numerics
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hl2p : (0 : ℝ) < Real.log 2 := by linarith
  have hk : (10 : ℝ) ^ 10 ≤ K := by exact_mod_cast hK
  have hKR : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hk
  -- log 3 > 19/12 log 2 from 2^19 < 3^12
  have h1912 : 19 * Real.log 2 < 12 * Real.log 3 := by
    have h := Real.log_lt_log (by norm_num) (show (2 : ℝ) ^ 19 < 3 ^ 12 by norm_num)
    rwa [Real.log_pow, Real.log_pow] at h
  have hl3p : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  set xK : ℝ := Real.logb 2 K with hxK
  have hxK33 : 33 ≤ xK := by
    have h1 : ((2 : ℝ) ^ 33) ≤ K := le_trans (by norm_num) hk
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    rw [hxK, Real.logb, le_div_iff₀ hl2p]
    push_cast at h2
    linarith
  -- log₃ K = xK · (log 2 / log 3) ≤ (12/19) xK
  have hy : Real.logb 3 K ≤ 12 / 19 * xK := by
    have e : Real.logb 3 K = xK * Real.log 2 / Real.log 3 := by
      rw [hxK, Real.logb, Real.logb, div_mul_cancel₀ _ hl2p.ne']
    rw [e, div_le_iff₀ hl3p]
    have hx0 : 0 ≤ xK := by linarith
    have := mul_le_mul_of_nonneg_left h1912.le hx0
    nlinarith
  -- the constant: log₃ (1 / (3 · 3^(-14) · log 2)) ≤ 13 + 1/2
  have hconst : Real.logb 3 (1 / (3 * ((3 : ℝ) ^ (-14 : ℤ) * Real.log 2))) ≤ 13 + 1 / 2 := by
    have e1 : 1 / (3 * ((3 : ℝ) ^ (-14 : ℤ) * Real.log 2)) = 1594323 / Real.log 2 := by
      rw [hc_eq]
      have hne := hl2p.ne'
      first
      | (field_simp; ring)
      | field_simp
      | (field_simp; norm_num)
    rw [e1, Real.logb, Real.log_div (by norm_num) hl2p.ne', div_le_iff₀ hl3p]
    have e2 : Real.log (1594323 : ℝ) = 13 * Real.log 3 := by
      rw [show (1594323 : ℝ) = 3 ^ 13 by norm_num, Real.log_pow]; norm_num
    rw [e2]
    -- -log(log 2) ≤ 1/log 2 - 1 < 1/2 · log 3
    have h3 := Real.one_sub_inv_le_log_of_pos hl2p
    have h4 : (Real.log 2)⁻¹ < 1.443 := by
      rw [inv_lt_comm₀ hl2p (by norm_num)]
      norm_num
      linarith
    linarith
  -- assemble: K ≤ (T+1)(16 log₃ K + const + 2) ≤ (T+1)(10.53 xK + 15.5)
  have hbound : (K : ℝ) ≤ ((Tsw : ℝ) + 1) * (16 * (12 / 19 * xK) + (13 + 1 / 2) + 2) := by
    have hT0 : (0 : ℝ) ≤ (Tsw : ℝ) + 1 := by positivity
    calc (K : ℝ) ≤ ((Tsw : ℝ) + 1) * ((2 + 14) * Real.logb 3 K +
          Real.logb 3 (1 / (3 * ((3 : ℝ) ^ (-14 : ℤ) * Real.log 2))) + 2) := hpair
      _ ≤ ((Tsw : ℝ) + 1) * (16 * (12 / 19 * xK) + (13 + 1 / 2) + 2) := by
          apply mul_le_mul_of_nonneg_left _ hT0
          linarith
  have hsmall := logb_small hK
  rw [← hxK] at hsmall
  have hT0 : (0 : ℝ) ≤ Tsw := Nat.cast_nonneg Tsw
  by_contra hn
  have hn' : 11 * xK * Tsw ≤ (K : ℝ) := not_lt.mp hn
  -- 16·12/19 = 192/19 < 10.11; 15.5 ≤ 0.47 xK; so K ≤ (T+1)·10.58 xK, and 11 xK T ≤ K gives T ≤ 25
  have hc' : (13 + 1 / 2 : ℝ) + 2 ≤ 0.47 * xK := by linarith
  have hb2 : (K : ℝ) ≤ ((Tsw : ℝ) + 1) * (10.58 * xK) := by
    have : 16 * (12 / 19 * xK) + (13 + 1 / 2) + 2 ≤ 10.58 * xK := by nlinarith
    calc (K : ℝ) ≤ ((Tsw : ℝ) + 1) * (16 * (12 / 19 * xK) + (13 + 1 / 2) + 2) := hbound
      _ ≤ ((Tsw : ℝ) + 1) * (10.58 * xK) :=
          mul_le_mul_of_nonneg_left this (by positivity)
  have hx0 : 0 < xK := by linarith
  have hT26 : (Tsw : ℝ) ≤ 26 := by
    have hle : 11 * xK * Tsw ≤ ((Tsw : ℝ) + 1) * (10.58 * xK) := le_trans hn' hb2
    by_contra hc3
    have hgt : (26 : ℝ) < Tsw := not_le.mp hc3
    have hp : 0 < xK * (0.42 * (Tsw : ℝ) - 10.58) := mul_pos hx0 (by linarith)
    nlinarith
  have : (K : ℝ) ≤ 27 * (10.58 * xK) := by
    calc (K : ℝ) ≤ ((Tsw : ℝ) + 1) * (10.58 * xK) := hb2
      _ ≤ 27 * (10.58 * xK) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

end CollatzConjecture.MultiLevelAllK
