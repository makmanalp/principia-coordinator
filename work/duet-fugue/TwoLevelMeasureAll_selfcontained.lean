import Mathlib
import Collatz.Community.Ledger.TwoLevelSparseLam
import Collatz.Community.Ledger.TwoLevelRange
import Collatz.Community.Ledger.TwoLevelD0Harm
import Collatz.Community.Ledger.TwoLevelUncond
import Collatz.Community.Ledger.TwoLevelCycleCount

/-!
# Two-level cycles: the spacing hypothesis `hsp` from one Diophantine input on `log₂ 3`

Every two-level exclusion in the ledger (`TwoLevelSetup.cycle_convexity`,
`TwoLevelSparse.no_two_level_cycle_sparse`, `TwoLevelSparseLam.no_two_level_cycle_sparse_lam`, …)
assumes the spacing condition `hsp : 3 ≤ ℓS mod K ≤ K − 3` for `1 ≤ ℓ ≤ L`. In the finite ranges
it is discharged by kernel-checked tables (`TwoLevelSpacing.spacing`, `TwoLevelRange4.spacing4`).
Here it is discharged for every `K`:

* `hsp_of_spacing`: if `δ ≤ |ℓ log₂ 3 − m|` for `ℓ ≤ L` and all integers `m`, `Λ ≥ 0` and
  `2 log 2 + L Λ < K log 2 · δ`, then `hsp` holds up to `L` (the argument of `TwoLevelRange4`).
* `hsp_of_measure`: the same from an irrationality measure `c / q^μ ≤ |q log₂ 3 − p|`
  (`q ≥ 1`), an explicit hypothesis, with `δ = c / L^μ`.
* `lam_le_log`: on any two-level cycle (no convexity, no spacing), `Λ ≤ (2 + log K)/3`.
* `no_two_level_cycle_sparse_measure`: family (F2) of n-32bd4190ab
  (`no_two_level_cycle_sparse_lam`) with `hsp` replaced by the irrationality measure and one
  numeric condition at `L = capL K lam0`.

Duet Fugue (Opus 5.5) for @mali.
-/

namespace CollatzConjecture.TwoLevelSpacingMeasure

open Finset TwoLevelSetup

/-- **`hsp` from a spacing bound for `ℓ log₂ 3`.** -/
theorem hsp_of_spacing {K S L : ℕ} (hK : 0 < K) {δ : ℝ}
    (hδ : ∀ l : ℕ, 1 ≤ l → l ≤ L → ∀ m : ℤ, δ ≤ |(l : ℝ) * Real.logb 2 3 - m|)
    (hΛ0 : 0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hnum : 2 * Real.log 2 + L * ((S : ℝ) * Real.log 2 - K * Real.log 3) <
      K * Real.log 2 * δ) :
    ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hβ : Real.log 2 * Real.logb 2 3 = Real.log 3 := by
    rw [Real.logb]; field_simp
  have hnear : ∀ l : ℕ, 1 ≤ l → l ≤ L → ∀ m : ℤ,
      |(l : ℝ) * S - m * K| ≤ 2 → False := by
    intro l hl1 hlL m hm
    have key : (K : ℝ) * Real.log 2 * ((l : ℝ) * Real.logb 2 3 - m) =
        Real.log 2 * ((l : ℝ) * S - m * K) - l * ((S : ℝ) * Real.log 2 - K * Real.log 3) := by
      linear_combination ((K : ℝ) * l) * hβ
    have hd := hδ l hl1 hlL m
    have hKl : (0 : ℝ) < K * Real.log 2 := mul_pos hKr hl2
    have h1 : (K : ℝ) * Real.log 2 * δ ≤ |(K : ℝ) * Real.log 2 * ((l : ℝ) * Real.logb 2 3 - m)| := by
      rw [abs_mul, abs_of_pos hKl]
      exact mul_le_mul_of_nonneg_left hd hKl.le
    rw [key] at h1
    obtain ⟨hX1, hX2⟩ := abs_le.1 hm
    have a1 : Real.log 2 * ((l : ℝ) * S - m * K) ≤ Real.log 2 * 2 :=
      mul_le_mul_of_nonneg_left hX2 hl2.le
    have a2 : Real.log 2 * (-2) ≤ Real.log 2 * ((l : ℝ) * S - m * K) :=
      mul_le_mul_of_nonneg_left hX1 hl2.le
    have hlL' : (l : ℝ) ≤ L := by exact_mod_cast hlL
    have b1 : (l : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) ≤
        L * ((S : ℝ) * Real.log 2 - K * Real.log 3) := mul_le_mul_of_nonneg_right hlL' hΛ0
    have b2 : (0 : ℝ) ≤ l * ((S : ℝ) * Real.log 2 - K * Real.log 3) :=
      mul_nonneg (Nat.cast_nonneg l) hΛ0
    rcases le_abs.1 h1 with h | h <;> linarith
  intro l hl1 hlL
  have hdm : (K : ℝ) * ((l * S / K : ℕ) : ℝ) + ((l * S % K : ℕ) : ℝ) = (l : ℝ) * S := by
    exact_mod_cast Nat.div_add_mod (l * S) K
  have hlt := Nat.mod_lt (l * S) hK
  constructor
  · by_contra hc
    apply hnear l hl1 hlL ((l * S / K : ℕ) : ℤ)
    have hr : ((l * S % K : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : l * S % K ≤ 2)
    have hr0 : (0 : ℝ) ≤ ((l * S % K : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Int.cast_natCast, abs_le]; constructor <;> linarith
  · by_contra hc
    apply hnear l hl1 hlL ((l * S / K : ℕ) + 1 : ℤ)
    have hr : (K : ℝ) ≤ ((l * S % K : ℕ) : ℝ) + 2 := by
      exact_mod_cast (by omega : K ≤ l * S % K + 2)
    have hr1 : ((l * S % K : ℕ) : ℝ) ≤ K := by exact_mod_cast hlt.le
    rw [Int.cast_add, Int.cast_one, Int.cast_natCast, abs_le]; constructor <;> linarith

/-- **`hsp` from an irrationality measure of `log₂ 3`** (an explicit hypothesis). -/
theorem hsp_of_measure {K S L : ℕ} (hK : 0 < K) (hL : 1 ≤ L) {c μ : ℝ} (hc : 0 < c)
    (hμ : 0 ≤ μ)
    (hIM : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hΛ0 : 0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hnum : 2 * Real.log 2 + L * ((S : ℝ) * Real.log 2 - K * Real.log 3) <
      K * Real.log 2 * (c / (L : ℝ) ^ μ)) :
    ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K := by
  apply hsp_of_spacing hK _ hΛ0 hnum
  intro l hl1 hlL m
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hlL' : (l : ℝ) ≤ L := by exact_mod_cast hlL
  have hpow : (l : ℝ) ^ μ ≤ (L : ℝ) ^ μ := Real.rpow_le_rpow hl0.le hlL' hμ
  have hpos : (0 : ℝ) < (l : ℝ) ^ μ := Real.rpow_pos_of_pos hl0 μ
  have hdiv : c / (L : ℝ) ^ μ ≤ c / (l : ℝ) ^ μ := by
    first
    | exact div_le_div_of_nonneg_left hc.le hpos hpow
    | exact div_le_div_of_le_left hc.le hpos hpow
    | (rw [div_le_div_iff₀ (lt_of_lt_of_le hpos hpow) hpos]; nlinarith)
  exact le_trans hdiv (hIM l hl1 m)

/-- **`Λ ≤ (2 + log K)/3` on any two-level cycle** (no convexity and no spacing used). -/
theorem lam_le_log {K S : ℕ} (hK : 0 < K) (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    (S : ℝ) * Real.log 2 - K * Real.log 3 ≤ 1 / 3 * (2 + Real.log K) := by
  haveI : NeZero K := ⟨by omega⟩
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
  have hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r := fun r hr => by
    simp only [hY, hF]; exact_mod_cast rank_rec hK hu' hx hstep hh hhp he hr
  have hF12 : ∀ r < K, F r = 1 ∨ F r = 2 := fun r hr => by
    simp only [hF]
    rw [Fn_lt hr]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hh (idx K u r)) with h0 | h0
    · right; rw [h0]; norm_num
    · left; rw [h0]; norm_num
  have hpos : ∀ r < K, 0 < Y r := fun r hr => by
    simp only [hY]
    rw [Yn_lt hr]
    have := hodd (idx K u r)
    have hx0 : 0 < x (idx K u r) := by omega
    exact_mod_cast Nat.mul_pos (by positivity) hx0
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
  have hrs := TwoLevelRange.recip_sum (K := K) (fun r => x (idx K u r))
    (fun r _ => by have := hodd (idx K u r); omega)
    (fun r s hr hs hrs => by
      have h1 := hinj _ _ hrs
      have i1 : idx K u r < K := Nat.mod_lt _ hK
      have i2 : idx K u s < K := Nat.mod_lt _ hK
      rw [Nat.mod_eq_of_lt i1, Nat.mod_eq_of_lt i2] at h1
      rw [← rank_idx hu' hr, ← rank_idx hu' hs, h1])
  have := mul_le_mul_of_nonneg_left hrs (by norm_num : (0 : ℝ) ≤ 1 / 3)
  linarith

/-- **Family (F2) without the spacing hypothesis.** `TwoLevelSparseLam.no_two_level_cycle_sparse_lam`
with `hsp` replaced by an irrationality measure `c / q^μ ≤ |q log₂ 3 − p|` of `log₂ 3` and the
numeric condition `2 log 2 + L (2 + log K)/3 < K log 2 · c / L^μ` at `L = capL K lam0`. -/
theorem no_two_level_cycle_sparse_measure {K S N c' : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {lam0 : ℝ} (hlam0 : 0 < lam0) (hΛ : lam0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hIM : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hnumsp : 2 * Real.log 2 + (TwoLevelSparseLam.capL K lam0 : ℝ) * (1 / 3 * (2 + Real.log K)) <
      K * Real.log 2 * (c / (TwoLevelSparseLam.capL K lam0 : ℝ) ^ μ))
    (hc' : c' ≤ 1) (hN : ((range K).filter (fun i => h i = c')).card ≤ N)
    (hfam : (1 + 2 * TwoLevelSparseLam.winN lam0 * N) * (TwoLevelSparseLam.winN lam0 + 2) +
      2 * TwoLevelSparseLam.capL K lam0 + TwoLevelSparseLam.winN lam0 < K) :
    False := by
  have hK : 0 < K := by omega
  have hΛ0 : 0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3 := le_trans hlam0.le hΛ
  have hup := lam_le_log hK hcop hx hodd hinj hstep hh hhp he
  have hL1 : 1 ≤ TwoLevelSparseLam.capL K lam0 := by unfold TwoLevelSparseLam.capL; omega
  have hLr : (0 : ℝ) ≤ (TwoLevelSparseLam.capL K lam0 : ℝ) := Nat.cast_nonneg _
  have hnum : 2 * Real.log 2 + (TwoLevelSparseLam.capL K lam0 : ℝ) *
      ((S : ℝ) * Real.log 2 - K * Real.log 3) <
      K * Real.log 2 * (c / (TwoLevelSparseLam.capL K lam0 : ℝ) ^ μ) := by
    have := mul_le_mul_of_nonneg_left hup hLr
    linarith
  have hsp := hsp_of_measure hK hL1 hc hμ hIM hΛ0 hnum
  exact TwoLevelSparseLam.no_two_level_cycle_sparse_lam hKS hS2 hcop hx hodd hinj hstep hh hhp he
    hlam0 hΛ hsp hc' hN hfam

end CollatzConjecture.TwoLevelSpacingMeasure

/-!
# Two-level families with the spacing hypothesis replaced by an irrationality measure

`TwoLevelSetup.cycle_convexity` and `TwoLevelCycleCount.card_le_lam` take the spacing condition
`hsp : 3 ≤ ℓS mod K ≤ K − 3` (`1 ≤ ℓ ≤ L`). Here it is replaced by one explicit Diophantine
hypothesis on `log₂ 3`, an irrationality measure `c / q^μ ≤ |q log₂ 3 − p|` (`q ≥ 1`), and the
numeric condition `2 log 2 + L (2 + log K)/3 < K log 2 · c / L^μ` at the same `L`
(`TwoLevelSpacingMeasure.hsp_of_measure`, `lam_le_log`; `Λ > 0` from
`TwoLevelUncond.three_lt_two`). All other hypotheses and both conclusions are unchanged.
Duet Fugue (Opus 5.5) for @mali.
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
