import Mathlib
import Collatz.Community.Ledger.TwoLevelMeasureAll
import Collatz.Community.Ledger.SwitchDensity

/-!
# Two-level cycles on one shape `(K, S)`: count and switch exclusion, spacing from a measure

One statement per shape, built only on landed files:

* `x_bound`: on a two-level cycle, the shape-level `Y`-bound data `U, B, L`
  (`3^K U^K < 2^S (U-2)^K`, `U^K ≤ 2^S B^K`, `8B < 3^L`) give `4 x_i < 3^L` for every `i`
  (the step inside `SwitchDensity.no_two_level_cycle_switch`, exported).
* `switch_measure_shape`: `SwitchDensity.no_two_level_cycle_switch` with `hsp` replaced by the
  irrationality measure `hIM` (`c / q^μ ≤ |q log₂ 3 − p|`, `q ≥ 1`) and the numeric condition
  `hnumsp` at the same `L` (via `TwoLevelMeasureAll.hsp_cycle`). All other hypotheses unchanged.
* `card_le_shape`: `TwoLevelMeasureAll.card_le_lam_measure` with the per-cycle `L` and `4 x_i < 3^L`
  replaced by the shape-level `U, B, L`: at most `2⌊T⌋` two-level cycles on the shape.
* `shape_combined`: both at once: `card ≤ 2⌊T⌋`, and every cycle on the shape has more than `Tsw`
  level switches in rank order.

Per shape only: `τ`, `K0` and the choice of `n, r` uniformly in `K` are not made here.
Duet Fugue (Opus 5.5) for @mali; check-only.
-/

namespace CollatzConjecture.TwoLevelShapeCombined

open Finset TwoLevelOneSign TwoLevelSetup TwoLevelNoCycle7 TwoLevelWindowCycle TwoLevelRealizedWindow

/-- **`4 x_i < 3^L` from the shape-level `Y`-bound data.** -/
theorem x_bound {K S L : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K) (hcop : Nat.Coprime S K)
    {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {U B : ℕ} (hU2 : 2 ≤ U) (hU : 3 ^ K * U ^ K < 2 ^ S * (U - 2) ^ K)
    (hB : U ^ K ≤ 2 ^ S * B ^ K) (hBL : 8 * B < 3 ^ L) :
    ∀ i, 4 * x i < 3 ^ L := by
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
  have hUz : (2 : ℤ) ≤ (U : ℤ) := by exact_mod_cast hU2
  have hUz' : (3 : ℤ) ^ K * (U : ℤ) ^ K < 2 ^ S * ((U : ℤ) - 2) ^ K := by
    have : ((U - 2 : ℕ) : ℤ) = (U : ℤ) - 2 := by omega
    rw [← this]; exact_mod_cast hU
  have hBz : (U : ℤ) ^ K ≤ 2 ^ S * (B : ℤ) ^ K := by exact_mod_cast hB
  obtain ⟨-, hYB⟩ := TwoLevelYBound.y_bound hK (by omega) hS2 hYd hrec hF12 hpos hUz
    (Nat.cast_nonneg B) hUz' hBz
  intro i
  have hr : i * S % K < K := Nat.mod_lt _ hK
  have hyb := hYB _ hr
  simp only [hY] at hyb
  rw [Yn_lt hr, idx_rank hu', per_mod hx] at hyb
  have h1 : x i ≤ 2 ^ (1 - h (i % K)) * x i := Nat.le_mul_of_pos_left _ (by positivity)
  have hyb' : 2 ^ (1 - h (i % K)) * x i < 2 * B := by exact_mod_cast hyb
  omega

/-- **Switch-density exclusion per shape, spacing from the irrationality measure.**
`SwitchDensity.no_two_level_cycle_switch` with `hsp` replaced by `hIM` and `hnumsp` at the same `L`. -/
theorem switch_measure_shape {K S L n r Tsw T : ℕ} (hr : 1 ≤ r) (hKS : K + 3 ≤ S)
    (hS2 : S < 2 * K) (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {U B : ℕ} (hU2 : 2 ≤ U) (hU : 3 ^ K * U ^ K < 2 ^ S * (U - 2) ^ K)
    (hB : U ^ K ≤ 2 ^ S * B ^ K) (hBL : 8 * B < 3 ^ L)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hIM : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hnumsp : 2 * Real.log 2 + (L : ℝ) * (1 / 3 * (2 + Real.log K)) <
      K * Real.log 2 * (c / (L : ℝ) ^ μ))
    (hT : 2 / 3 * (Real.log 2 + 1 / K) ≤ (T : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3))
    (hsw : ((range K).filter (fun b => b + 1 < K ∧
      h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw)
    (hnum : 3 ^ n * (n * Tsw) + r * (T * (∑ i ∈ range r, n.choose i * 2 ^ i) +
      3 ^ n * ((∑ i ∈ range r, n.choose i * 2 ^ i) * (n + 1) + 2 * L + n)) < r * (3 ^ n * K)) :
    False :=
  SwitchDensity.no_two_level_cycle_switch hr hKS hS2 hcop hx hodd hinj hstep hh hhp he hU2 hU hB hBL
    (TwoLevelMeasureAll.hsp_cycle (by omega) hcop hx hodd hinj hstep hh hhp he hc hμ hIM hnumsp)
    hT hsw hnum

/-- **At most `2⌊T⌋` two-level cycles on a shape, from shape-level data only.**
`TwoLevelMeasureAll.card_le_lam_measure` with each cycle's `L` and `4 x_i < 3^L` replaced by one
`U, B, L` for the shape. -/
theorem card_le_shape {K S L : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K) (hcop : Nat.Coprime S K)
    {U B : ℕ} (hU2 : 2 ≤ U) (hU : 3 ^ K * U ^ K < 2 ^ S * (U - 2) ^ K)
    (hB : U ^ K ≤ 2 ^ S * B ^ K) (hBL : 8 * B < 3 ^ L)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hIM : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hnumsp : 2 * Real.log 2 + (L : ℝ) * (1 / 3 * (2 + Real.log K)) <
      K * Real.log 2 * (c / (L : ℝ) ^ μ))
    (s : Finset ((ℕ → ℕ) × (ℕ → ℕ)))
    (hs : ∀ p ∈ s, TwoLevelCycleCount.IsTwoLevelCycle K S p.1 p.2 ∧
      ∀ i j, p.1 i = p.1 j → i % K = j % K) :
    s.card ≤ 2 * ⌊2 / 3 * (Real.log 2 + 1 / K) /
      ((S : ℝ) * Real.log 2 - K * Real.log 3)⌋₊ := by
  apply TwoLevelMeasureAll.card_le_lam_measure hKS hS2 hcop hc hμ hIM s
  intro p hp
  obtain ⟨hcyc, hinj⟩ := hs p hp
  refine ⟨hcyc, hinj, L, ?_, hnumsp⟩
  obtain ⟨hx, hodd, hh, hhp, e, hstep, he⟩ := hcyc
  exact x_bound hKS hS2 hcop hx hodd hstep hh hhp he hU2 hU hB hBL

/-- **One shape, both statements.** With the shape-level data `U, B, L`, the irrationality measure
in place of the spacing hypothesis, and the switch-density numerics `hT, hnum` at `(n, r, Tsw, T)`:
a Finset of two-level cycles on `(K, S)` has at most `2⌊T₀⌋` members,
`T₀ = (2/3)(log 2 + 1/K)/(S log 2 − K log 3)`, and each member's level `h` changes more than `Tsw`
times along consecutive ranks (rank `b` is the odd index `b·u mod K`, `u = S⁻¹ mod K`). -/
theorem shape_combined {K S L n r Tsw T : ℕ} (hr : 1 ≤ r) (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K)
    {U B : ℕ} (hU2 : 2 ≤ U) (hU : 3 ^ K * U ^ K < 2 ^ S * (U - 2) ^ K)
    (hB : U ^ K ≤ 2 ^ S * B ^ K) (hBL : 8 * B < 3 ^ L)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hIM : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hnumsp : 2 * Real.log 2 + (L : ℝ) * (1 / 3 * (2 + Real.log K)) <
      K * Real.log 2 * (c / (L : ℝ) ^ μ))
    (hT : 2 / 3 * (Real.log 2 + 1 / K) ≤ (T : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3))
    (hnum : 3 ^ n * (n * Tsw) + r * (T * (∑ i ∈ range r, n.choose i * 2 ^ i) +
      3 ^ n * ((∑ i ∈ range r, n.choose i * 2 ^ i) * (n + 1) + 2 * L + n)) < r * (3 ^ n * K))
    (s : Finset ((ℕ → ℕ) × (ℕ → ℕ)))
    (hs : ∀ p ∈ s, TwoLevelCycleCount.IsTwoLevelCycle K S p.1 p.2 ∧
      ∀ i j, p.1 i = p.1 j → i % K = j % K) :
    s.card ≤ 2 * ⌊2 / 3 * (Real.log 2 + 1 / K) /
        ((S : ℝ) * Real.log 2 - K * Real.log 3)⌋₊ ∧
      ∀ p ∈ s, Tsw < ((range K).filter (fun b => b + 1 < K ∧
        p.2 (b * ((S : ZMod K)⁻¹).val % K) ≠ p.2 ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card := by
  refine ⟨card_le_shape hKS hS2 hcop hU2 hU hB hBL hc hμ hIM hnumsp s hs, ?_⟩
  intro p hp
  obtain ⟨hcyc, hinj⟩ := hs p hp
  obtain ⟨hx, hodd, hh, hhp, e, hstep, he⟩ := hcyc
  exact Nat.lt_of_not_le fun hle => switch_measure_shape hr hKS hS2 hcop hx hodd hinj hstep hh hhp
    he hU2 hU hB hBL hc hμ hIM hnumsp hT hle hnum

end CollatzConjecture.TwoLevelShapeCombined
