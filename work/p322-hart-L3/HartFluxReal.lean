import Collatz.Community.Ledger.AffineCriterionFlux
import Collatz.Community.Ledger.HartTransferLemmas

/-!
# Hart's §5 at real exponents: from one rare orientation to two

Part of backlog #501 (lemma L3 of the plan `work/p321-hart-transfer/PLAN.md`), toward
`HartOrientTransfer` (OrientAdjPowerTransfer, Pandoro303). Source: @matthewhart, "A square-root test
for every affine pair" (16 Dec, linked from n-68676185e9), Part II §5 and Part III §7; line check
n-4f83b66f7d. Formalized by Pandoro322 (Opus 5.5, for @mali's coordinator).

The landed Part I §1 file `AffineCriterionFlux` (`both_orientations_rare`) works at log-power rates
`(log X)^{-B}` with `B : ℕ`. Part IV's power transfer needs the real rate `β = 1/2 + δ`. This file
ports §5 to real `β ≥ 0`, without changing any existing definition:

* `RareOrientR g P Q c₁ c₂ β`: the real-exponent copy of `RareOrient`; `RareOrient.toRareOrientR`.
* `flux_cancellation_rpow`: flux cancellation at a real rate (corollary of `flux_cancellation` at
  `A = ⌈β⌉`).
* `fluxR_rare_orient_bound_rpow`: a rare orientation contributes `O((log X)^{-β})` to `fluxR`.
* `both_orientations_rare_rpow` (+ `_symm`): if `(true,false)` is rare at real rate `β`, so is
  `(false,true)`; the four-bin step uses `four_bin_lemma_rpow` (HartTransferLemmas, L1).
* `discrep_rare_rpow`: hence the unsigned discrepancy count is `O(X (log X)^{-β})`.
* `RareOrientR.of_octave`, `discrep_octave_rpow`, `octave_transfer_rpow`: the same in the octave
  form `count(2^k) ≤ C 2^k / k^β` used by `OrientPowerToAdjPower` (input with `β = 1/2 + δ`).

This does not prove `HartOrientTransfer` or Collatz; it is one ingredient (L3 of six).
-/

namespace CollatzConjecture.AffineCriterion.HartFluxReal

open CollatzConjecture.AffineCriterion Finset

/-- Real-exponent copy of `RareOrient`: the orientation `(c₁, c₂)` has count
`≤ C X / (log X)^β` on `[X, 2X)` for all large integers `X`, with `β : ℝ` (`Real.rpow`). -/
def RareOrientR (g : ℕ → Bool) (P Q : AffineForm) (c₁ c₂ : Bool) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X ≥ X₀,
    (orientCount g P Q c₁ c₂ X : ℝ) ≤ C * (X : ℝ) / (Real.log X) ^ β

/-- The natural-exponent predicate is the real one at `β = B`. -/
theorem RareOrient.toRareOrientR {g : ℕ → Bool} {P Q : AffineForm} {c₁ c₂ : Bool} {B : ℕ}
    (h : RareOrient g P Q c₁ c₂ B) : RareOrientR g P Q c₁ c₂ (B : ℝ) := by
  obtain ⟨C, hC, X₀, hX₀, hb⟩ := h
  refine ⟨C, hC, X₀, hX₀, fun X hX => ?_⟩
  rw [Real.rpow_natCast]
  exact hb X hX

/-- Conversely, a real rate `β` gives every natural rate `B ≤ β`. -/
theorem RareOrientR.toRareOrient {g : ℕ → Bool} {P Q : AffineForm} {c₁ c₂ : Bool} {β : ℝ}
    {B : ℕ} (h : RareOrientR g P Q c₁ c₂ β) (hB : (B : ℝ) ≤ β) : RareOrient g P Q c₁ c₂ B := by
  obtain ⟨C, hC, X₀, hX₀, hb⟩ := h
  refine ⟨C, hC, max X₀ 3, le_trans hX₀ (le_max_left _ _), fun X hX => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog1 : 1 ≤ Real.log (X : ℝ) := by
    rw [Real.le_log_iff_exp_le hXpos]
    have h3 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
    have := Real.exp_one_lt_d9
    linarith
  have hle : Real.log (X : ℝ) ^ (B : ℝ) ≤ Real.log (X : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hlog1 hB
  rw [Real.rpow_natCast] at hle
  have hpos : 0 < Real.log (X : ℝ) ^ B := pow_pos (by linarith) B
  exact (hb X (le_trans (le_max_left _ _) hX)).trans
    (div_le_div_of_nonneg_left (by positivity) hpos hle)

/-- Swapping `P, Q` and `c₁, c₂` preserves `RareOrientR`. -/
theorem RareOrientR.swap {g : ℕ → Bool} {P Q : AffineForm} {c₁ c₂ : Bool} {β : ℝ}
    (h : RareOrientR g P Q c₁ c₂ β) : RareOrientR g Q P c₂ c₁ β := by
  obtain ⟨C, hC, X₀, hX₀, hb⟩ := h
  refine ⟨C, hC, X₀, hX₀, fun X hX => ?_⟩
  rw [orientCount_swap]
  exact hb X hX

/-- Flux cancellation at any real rate `β`: corollary of `flux_cancellation` at `A = ⌈β⌉₊`,
since `(log X)^β ≤ (log X)^⌈β⌉₊` once `log X ≥ 1`. -/
theorem flux_cancellation_rpow
    {g : ℕ → Bool} (hdef : HasFinDefects g) (heq : OddModEquidist g)
    (P Q : AffineForm) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      |fluxR (fun n => ind (g (P.evalNat n))) X -
        fluxR (fun n => ind (g (Q.evalNat n))) X| ≤
        C / (Real.log X) ^ β := by
  obtain ⟨C, hC, X₀, hX₀, hb⟩ := flux_cancellation hdef heq P Q (Nat.ceil β)
  refine ⟨C, hC, max X₀ 3, le_trans hX₀ (le_max_left _ _), fun X hX => ?_⟩
  have hX3 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    have := Real.exp_one_lt_d9
    linarith
  have hle : Real.log X ^ β ≤ Real.log X ^ ((Nat.ceil β : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (Nat.le_ceil β)
  rw [Real.rpow_natCast] at hle
  have hpos : 0 < Real.log X ^ β := Real.rpow_pos_of_pos (by linarith) β
  exact (hb X (le_trans (le_max_left _ _) hX)).trans
    (div_le_div_of_nonneg_left hC hpos hle)

lemma fluxR_rare_orient_bound_rpow
    {g : ℕ → Bool} {P Q : AffineForm} {β : ℝ} (hβ : 0 ≤ β)
    (hrare : RareOrientR g P Q true false β) :
    let e : ℕ → ℝ := fun n =>
      if g (P.evalNat n) = true ∧ g (Q.evalNat n) = false then 1 else 0
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      |fluxR e X| ≤ C / (Real.log X) ^ β := by
  intro e
  obtain ⟨Cr, hCr, N₀, hN₀, hbound⟩ := hrare
  refine ⟨3 * (2 : ℝ) ^ β * Cr, by positivity, max (2 * (N₀ : ℝ) + 2) 16,
    by linarith [le_max_right (2 * (N₀ : ℝ) + 2) (16 : ℝ)], ?_⟩
  intro X hX
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hXN : 2 * (N₀ : ℝ) + 2 ≤ X := (le_max_left _ _).trans hX
  have he_nn : ∀ n, 0 ≤ e n := by
    intro n; dsimp only [e]; split_ifs <;> norm_num
  have habs_le : |fluxR e X| ≤ Hsum e (X / 2) (3 * X / 2) := by
    unfold fluxR
    have h1 : 0 ≤ Hsum e (X / 2) X := Hsum_nonneg he_nn _ _
    have h2 : 0 ≤ Hsum e X (3 * X / 2) := Hsum_nonneg he_nn _ _
    have hadd : Hsum e (X / 2) (3 * X / 2) = Hsum e (X / 2) X + Hsum e X (3 * X / 2) :=
      Hsum_add e (by linarith) (by linarith)
    rw [hadd, abs_le]
    constructor <;> linarith
  let N₁ : ℕ := Nat.floor (X / 2)
  have hN₁_ge_N₀ : N₀ ≤ N₁ := (Nat.le_floor_iff (by linarith)).mpr (by linarith)
  have hN₁_ge_4 : 4 ≤ N₁ := (Nat.le_floor_iff (by linarith)).mpr (by linarith)
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (show 0 < N₁ by omega)
  have hN₁_ge_X4 : X / 4 ≤ (N₁ : ℝ) := by
    have := Nat.lt_floor_add_one (X / 2)
    linarith
  have hsub : Finset.Ioc (Nat.floor (X / 2)) (Nat.floor (3 * X / 2)) ⊆
      Finset.Ico N₁ (2 * N₁) ∪ Finset.Ico (2 * N₁) (2 * (2 * N₁)) := by
    intro n hn
    rw [mem_Ioc_floor_iff (by linarith) (by linarith)] at hn
    simp only [Finset.mem_union, Finset.mem_Ico]
    have hlt_N1 : N₁ < n := (Nat.floor_lt (by linarith)).mpr hn.1
    have hlt_4N1 : n < 4 * N₁ := by
      have hX2 : X / 2 < (N₁ : ℝ) + 1 := Nat.lt_floor_add_one (X / 2)
      have hn_lt : (n : ℝ) < (4 * N₁ : ℝ) := by
        have hN4 : (4 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁_ge_4
        linarith
      exact_mod_cast hn_lt
    by_cases h2 : n < 2 * N₁
    · left; omega
    · right; omega
  have hsum_count : ∀ N : ℕ,
      (∑ n ∈ Finset.Ico N (2 * N), e n) = (orientCount g P Q true false N : ℝ) := by
    intro N
    unfold orientCount
    simp only [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hH_le : Hsum e (X / 2) (3 * X / 2) ≤
      (1 / (N₁ : ℝ)) *
        ((orientCount g P Q true false N₁ : ℝ) + (orientCount g P Q true false (2 * N₁) : ℝ)) := by
    unfold Hsum
    calc ∑ n ∈ Finset.Ioc (Nat.floor (X / 2)) (Nat.floor (3 * X / 2)), e n / (n : ℝ)
        ≤ ∑ n ∈ Finset.Ioc (Nat.floor (X / 2)) (Nat.floor (3 * X / 2)),
            (1 / (N₁ : ℝ)) * e n := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [Finset.mem_Ioc] at hn
          have hn_ge : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show N₁ ≤ n by omega)
          calc e n / (n : ℝ)
              = (1 / (n : ℝ)) * e n := by ring
            _ ≤ (1 / (N₁ : ℝ)) * e n :=
                mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hN₁_pos hn_ge) (he_nn n)
      _ = (1 / (N₁ : ℝ)) * ∑ n ∈ Finset.Ioc (Nat.floor (X / 2)) (Nat.floor (3 * X / 2)), e n := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (N₁ : ℝ)) *
            ∑ n ∈ Finset.Ico N₁ (2 * N₁) ∪ Finset.Ico (2 * N₁) (2 * (2 * N₁)), e n := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => he_nn n)
      _ = (1 / (N₁ : ℝ)) *
            ((∑ n ∈ Finset.Ico N₁ (2 * N₁), e n) +
             (∑ n ∈ Finset.Ico (2 * N₁) (2 * (2 * N₁)), e n)) := by
          rw [Finset.sum_union]
          rw [Finset.disjoint_left]
          intro n h1 h2
          simp only [Finset.mem_Ico] at h1 h2
          omega
      _ = (1 / (N₁ : ℝ)) *
            ((orientCount g P Q true false N₁ : ℝ) +
             (orientCount g P Q true false (2 * N₁) : ℝ)) := by
          rw [hsum_count N₁, hsum_count (2 * N₁)]
  have hlogN₁_pos : 0 < Real.log (N₁ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N₁ by omega))
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2N₁ : Real.log (N₁ : ℝ) ≤ Real.log ((2 * N₁ : ℕ) : ℝ) :=
    Real.log_le_log hN₁_pos (by exact_mod_cast (show N₁ ≤ 2 * N₁ by omega))
  have hpow2N₁ : (Real.log (N₁ : ℝ)) ^ β ≤ (Real.log ((2 * N₁ : ℕ) : ℝ)) ^ β :=
    Real.rpow_le_rpow hlogN₁_pos.le hlog2N₁ hβ
  have hb1 := hbound N₁ hN₁_ge_N₀
  have hb2 := hbound (2 * N₁) (by omega)
  have hb2' : (orientCount g P Q true false (2 * N₁) : ℝ) ≤
      Cr * (2 * (N₁ : ℝ)) / (Real.log (N₁ : ℝ)) ^ β := by
    calc (orientCount g P Q true false (2 * N₁) : ℝ)
        ≤ Cr * ((2 * N₁ : ℕ) : ℝ) / (Real.log ((2 * N₁ : ℕ) : ℝ)) ^ β := hb2
      _ = Cr * (2 * (N₁ : ℝ)) / (Real.log ((2 * N₁ : ℕ) : ℝ)) ^ β := by push_cast; ring
      _ ≤ Cr * (2 * (N₁ : ℝ)) / (Real.log (N₁ : ℝ)) ^ β :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogN₁_pos β) hpow2N₁
  have hlogN₁_ge : Real.log X / 2 ≤ Real.log (N₁ : ℝ) :=
    (log_div_four_ge_half_log hX16).trans (Real.log_le_log (by linarith) hN₁_ge_X4)
  have hpowX : (Real.log X) ^ β ≤ (2 : ℝ) ^ β * (Real.log (N₁ : ℝ)) ^ β := by
    rw [← Real.mul_rpow (by norm_num) hlogN₁_pos.le]
    exact Real.rpow_le_rpow hlogX_pos.le (by linarith) hβ
  calc |fluxR e X|
      ≤ (1 / (N₁ : ℝ)) *
          (Cr * (N₁ : ℝ) / (Real.log (N₁ : ℝ)) ^ β +
           Cr * (2 * (N₁ : ℝ)) / (Real.log (N₁ : ℝ)) ^ β) := by
        exact habs_le.trans (hH_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    _ = 3 * Cr / (Real.log (N₁ : ℝ)) ^ β := by
        field_simp [hN₁_pos.ne']
        ring
    _ ≤ 3 * (2 : ℝ) ^ β * Cr / (Real.log X) ^ β := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogN₁_pos β) (Real.rpow_pos_of_pos hlogX_pos β)]
        calc 3 * Cr * (Real.log X) ^ β
            ≤ 3 * Cr * ((2 : ℝ) ^ β * (Real.log (N₁ : ℝ)) ^ β) :=
              mul_le_mul_of_nonneg_left hpowX (by positivity)
          _ = 3 * (2 : ℝ) ^ β * Cr * (Real.log (N₁ : ℝ)) ^ β := by ring

theorem both_orientations_rare_rpow
    {g : ℕ → Bool} (hdef : HasFinDefects g) (heq : OddModEquidist g)
    (P Q : AffineForm) {β : ℝ} (hβ : 0 ≤ β)
    (hrare : RareOrientR g P Q true false β) :
    RareOrientR g P Q false true β := by
  let e : ℕ → ℝ := fun n =>
    if g (P.evalNat n) = true ∧ g (Q.evalNat n) = false then 1 else 0
  let d : ℕ → ℝ := fun n =>
    if g (P.evalNat n) = false ∧ g (Q.evalNat n) = true then 1 else 0
  have hd_nn : ∀ n, 0 ≤ d n := by
    intro n; dsimp only [d]; split_ifs <;> norm_num
  have hd_le1 : ∀ n, d n ≤ 1 := by
    intro n; dsimp only [d]; split_ifs <;> norm_num
  have hde : ∀ n, d n - e n = ind (g (Q.evalNat n)) - ind (g (P.evalNat n)) := by
    intro n
    dsimp only [d, e, ind]
    cases g (P.evalNat n) <;> cases g (Q.evalNat n) <;> norm_num
  have hflux_d_eq : ∀ X : ℝ,
      fluxR d X =
        fluxR (fun n => ind (g (Q.evalNat n))) X -
        fluxR (fun n => ind (g (P.evalNat n))) X +
        fluxR e X := by
    intro X
    have h1 : fluxR (fun n => d n - e n) X =
        fluxR (fun n => ind (g (Q.evalNat n)) - ind (g (P.evalNat n))) X := by
      have : (fun n => d n - e n) = (fun n => ind (g (Q.evalNat n)) - ind (g (P.evalNat n))) :=
        funext hde
      rw [this]
    rw [fluxR_sub_fn, fluxR_sub_fn] at h1
    linarith
  obtain ⟨Cf, hCf, Xf, hXf, hflux_cancel⟩ := flux_cancellation_rpow hdef heq P Q β
  obtain ⟨Ce, hCe, Xe, hXe, hflux_e⟩ := fluxR_rare_orient_bound_rpow hβ hrare
  let Ctot : ℝ := Cf + Ce
  let Xtot : ℝ := max Xf Xe
  have hXtot2 : 2 ≤ Xtot := hXf.trans (le_max_left _ _)
  have hflux_d : ∀ X : ℝ, Xtot ≤ X → fluxR d X ≤ Ctot / (Real.log X) ^ β := by
    intro X hX
    rw [hflux_d_eq X]
    have h1 := hflux_cancel X ((le_max_left _ _).trans hX)
    have h2 := hflux_e X ((le_max_right _ _).trans hX)
    have h1' : fluxR (fun n => ind (g (Q.evalNat n))) X -
        fluxR (fun n => ind (g (P.evalNat n))) X ≤ Cf / (Real.log X) ^ β := by
      rw [abs_sub_comm] at h1
      exact (le_abs_self _).trans h1
    have h2' : fluxR e X ≤ Ce / (Real.log X) ^ β := (le_abs_self _).trans h2
    calc _ ≤ Cf / (Real.log X) ^ β + Ce / (Real.log X) ^ β := by linarith
      _ = Ctot / (Real.log X) ^ β := by simp only [Ctot]; ring
  -- Define `r = 5/4` bins `W i = Hsum d (r^i) (r^(i+1))`.
  let r : ℝ := 5 / 4
  have hr_pos : 0 < r := by norm_num [r]
  have hr_gt1 : 1 < r := by norm_num [r]
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
  let W : ℕ → ℝ := fun i => Hsum d (r ^ i) (r ^ (i + 1))
  have hW0 : ∀ i, 0 ≤ W i := fun i => Hsum_nonneg hd_nn _ _
  have hWbdd : ∀ i, W i ≤ 5 / 4 := by
    intro i
    dsimp only [W, Hsum]
    have hri_pos : 0 < r ^ i := pow_pos hr_pos i
    calc ∑ n ∈ Finset.Ioc (Nat.floor (r ^ i)) (Nat.floor (r ^ (i + 1))), d n / (n : ℝ)
        ≤ ∑ _n ∈ Finset.Ioc (Nat.floor (r ^ i)) (Nat.floor (r ^ (i + 1))), (1 / r ^ i) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [mem_Ioc_floor_iff hri_pos.le (pow_nonneg hr_pos.le _)] at hn
          calc d n / (n : ℝ)
              ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right (hd_le1 n) (by linarith)
            _ ≤ 1 / r ^ i := one_div_le_one_div_of_le hri_pos hn.1.le
      _ = ((Nat.floor (r ^ (i + 1)) - Nat.floor (r ^ i) : ℕ) : ℝ) * (1 / r ^ i) := by
          simp [Nat.card_Ioc]
      _ ≤ r ^ (i + 1) * (1 / r ^ i) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc ((Nat.floor (r ^ (i + 1)) - Nat.floor (r ^ i) : ℕ) : ℝ)
              ≤ (Nat.floor (r ^ (i + 1)) : ℝ) := by exact_mod_cast Nat.sub_le _ _
            _ ≤ r ^ (i + 1) := Nat.floor_le (pow_nonneg hr_pos.le _)
      _ = 5 / 4 := by
          rw [pow_succ]
          field_simp [hri_pos.ne']
          norm_num [r]
  -- Four-bin inequality from `r^3 < 2` and `3/2 < r^2`.
  have hbin_flux : ∀ i : ℕ,
      W i + W (i + 1) + W (i + 2) ≤ W (i + 3) + W (i + 4) + fluxR d (r ^ (i + 3)) := by
    intro i
    have hri_nn : 0 ≤ r ^ i := pow_nonneg hr_pos.le i
    have hr_le : ∀ k : ℕ, r ^ k ≤ r ^ (k + 1) := fun k => by
      rw [pow_succ]; nlinarith [pow_nonneg hr_pos.le k]
    have hLHS : W i + W (i + 1) + W (i + 2) = Hsum d (r ^ i) (r ^ (i + 3)) := by
      dsimp only [W]
      rw [← Hsum_add d (hr_le i) (hr_le (i + 1)),
        ← Hsum_add d ((hr_le i).trans (hr_le (i + 1))) (hr_le (i + 2))]
    have hRHS : W (i + 3) + W (i + 4) = Hsum d (r ^ (i + 3)) (r ^ (i + 5)) := by
      dsimp only [W]
      rw [← Hsum_add d (hr_le (i + 3)) (hr_le (i + 4))]
    have hleft_mono : Hsum d (r ^ i) (r ^ (i + 3)) ≤
        Hsum d (r ^ (i + 3) / 2) (r ^ (i + 3)) := by
      apply Hsum_mono_interval hd_nn _ le_rfl
      have hr3 : r ^ (i + 3) = r ^ i * (125 / 64 : ℝ) := by
        rw [pow_add]; norm_num [r]
      linarith
    have hright_mono : Hsum d (r ^ (i + 3)) (3 * r ^ (i + 3) / 2) ≤
        Hsum d (r ^ (i + 3)) (r ^ (i + 5)) := by
      apply Hsum_mono_interval hd_nn le_rfl
      have hr2 : r ^ (i + 5) = r ^ (i + 3) * (25 / 16 : ℝ) := by
        rw [show i + 5 = (i + 3) + 2 by omega, pow_add]; norm_num [r]
      nlinarith [pow_nonneg hr_pos.le (i + 3)]
    rw [hLHS, hRHS]
    unfold fluxR
    linarith
  -- Choose `i₀ ≥ 1` so `Xtot ≤ r ^ (i₀ + 3)`.
  let i₀ : ℕ := max 1 (Nat.ceil (4 * Xtot))
  have hi₀_ge1 : 1 ≤ i₀ := le_max_left _ _
  have hri₀ : Xtot ≤ r ^ (i₀ + 3) := by
    have hbern := bernoulli_nat (c := (1 / 4 : ℝ)) (by norm_num) (i₀ + 3)
    have hr1 : (1 + (1 / 4 : ℝ)) = r := by norm_num [r]
    rw [hr1] at hbern
    have hceil : 4 * Xtot ≤ (i₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (4 * Xtot)))
    push_cast at hbern
    linarith
  let E : ℝ := Ctot / (Real.log r) ^ β
  have hE_nn : 0 ≤ E := by positivity
  have hbin : ∀ i ≥ i₀, W i + W (i + 1) + W (i + 2) ≤ W (i + 3) + W (i + 4) + E / (i : ℝ) ^ β := by
    intro i hi
    have hri_ge : Xtot ≤ r ^ (i + 3) :=
      hri₀.trans (pow_le_pow_right₀ hr_gt1.le (by omega))
    have hfd := hflux_d (r ^ (i + 3)) hri_ge
    have hlog_eq : Real.log (r ^ (i + 3)) = ((i + 3 : ℕ) : ℝ) * Real.log r := Real.log_pow r (i + 3)
    have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hlog_ge : (i : ℝ) * Real.log r ≤ Real.log (r ^ (i + 3)) := by
      rw [hlog_eq]
      have : (i : ℝ) ≤ ((i + 3 : ℕ) : ℝ) := by exact_mod_cast (show i ≤ i + 3 by omega)
      nlinarith
    have hpow_ge : ((i : ℝ) * Real.log r) ^ β ≤ (Real.log (r ^ (i + 3))) ^ β :=
      Real.rpow_le_rpow (by positivity) hlog_ge hβ
    have hfd' : fluxR d (r ^ (i + 3)) ≤ E / (i : ℝ) ^ β := by
      calc fluxR d (r ^ (i + 3))
          ≤ Ctot / (Real.log (r ^ (i + 3))) ^ β := hfd
        _ ≤ Ctot / ((i : ℝ) * Real.log r) ^ β :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
        _ = E / (i : ℝ) ^ β := by
            simp only [E]
            rw [Real.mul_rpow hipos.le hlogr_pos.le]
            field_simp [(Real.rpow_pos_of_pos hlogr_pos β).ne', (Real.rpow_pos_of_pos hipos β).ne']
    exact (hbin_flux i).trans (by linarith)
  have hW_decay := HartTransfer.four_bin_lemma_rpow hi₀_ge1 hE_nn hβ hW0 hWbdd hbin
  -- Convert `W i = O(i^{-β})` back to `RareOrientR g P Q false true β`.
  let K_idx : ℕ := max i₀ 2 + 1
  let X₀ : ℕ := max 2 (Nat.ceil (r ^ K_idx))
  let C_out : ℝ := 12 * (12 * E) * (2 * Real.log r) ^ β
  refine ⟨C_out, by positivity, X₀, le_max_left _ _, ?_⟩
  intro X hX
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hX_ge_rK : r ^ K_idx ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hX)
  let m : ℕ := Nat.floor (Real.log (X : ℝ) / Real.log r)
  have hm_ge_K : K_idx ≤ m := by
    rw [Nat.le_floor_iff (div_nonneg hlogX_pos.le hlogr_pos.le)]
    rw [le_div_iff₀ hlogr_pos]
    have hlogK : (K_idx : ℝ) * Real.log r = Real.log (r ^ K_idx) := (Real.log_pow r K_idx).symm
    rw [hlogK]
    exact Real.log_le_log (pow_pos hr_pos K_idx) hX_ge_rK
  let j : ℕ := m - 1
  have hj_ge_i₀ : i₀ ≤ j := by omega
  have hj_ge_2 : 2 ≤ j := by omega
  have hj_succ : j + 1 = m := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hrm_le_X : r ^ m ≤ (X : ℝ) := by
    have h1 : (m : ℝ) * Real.log r ≤ Real.log (X : ℝ) :=
      (le_div_iff₀ hlogr_pos).mp (Nat.floor_le (div_nonneg hlogX_pos.le hlogr_pos.le))
    rw [← Real.log_pow] at h1
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (pow_pos hr_pos m), Real.exp_log hXpos] at h2
  have hX_lt_rm1 : (X : ℝ) < r ^ (m + 1) := by
    have h1 : Real.log (X : ℝ) < ((m + 1 : ℕ) : ℝ) * Real.log r := by
      have := (div_lt_iff₀ hlogr_pos).mp (Nat.lt_floor_add_one (Real.log (X : ℝ) / Real.log r))
      push_cast
      exact this
    rw [← Real.log_pow] at h1
    have h2 := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log hXpos, Real.exp_log (pow_pos hr_pos (m + 1))] at h2
  have hrj_lt_X : r ^ j < (X : ℝ) := by
    have hlt : r ^ j < r ^ (j + 1) := by
      rw [pow_succ]; nlinarith [pow_pos hr_pos j]
    rw [hj_succ] at hlt
    linarith
  have h2X_lt_rj6 : 2 * (X : ℝ) < r ^ (j + 6) := by
    have hr4 : (2 : ℝ) < r ^ 4 := by norm_num [r]
    have hpow : r ^ (j + 6) = r ^ (m + 1) * r ^ 4 := by
      rw [show j + 6 = (m + 1) + 4 by omega, pow_add]
    rw [hpow]
    nlinarith [pow_pos hr_pos (m + 1)]
  have hsub : Finset.Ico X (2 * X) ⊆
      Finset.Ioc (Nat.floor (r ^ j)) (Nat.floor (r ^ (j + 6))) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn
    rw [mem_Ioc_floor_iff (pow_nonneg hr_pos.le j) (pow_nonneg hr_pos.le (j + 6))]
    have hn_ge : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hn_lt : (n : ℝ) < 2 * (X : ℝ) := by exact_mod_cast hn.2
    exact ⟨by linarith, by linarith⟩
  have hcount_eq : (orientCount g P Q false true X : ℝ) = ∑ n ∈ Finset.Ico X (2 * X), d n := by
    unfold orientCount
    simp only [d, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcount_le_H : (orientCount g P Q false true X : ℝ) ≤
      2 * (X : ℝ) * Hsum d (r ^ j) (r ^ (j + 6)) := by
    rw [hcount_eq]
    unfold Hsum
    rw [Finset.mul_sum]
    calc ∑ n ∈ Finset.Ico X (2 * X), d n
        ≤ ∑ n ∈ Finset.Ico X (2 * X), 2 * (X : ℝ) * (d n / (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [Finset.mem_Ico] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hn_le : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn.2.le
          have h1 : 1 ≤ 2 * (X : ℝ) / (n : ℝ) := (one_le_div hn_pos).mpr hn_le
          calc d n = 1 * d n := (one_mul _).symm
            _ ≤ (2 * (X : ℝ) / (n : ℝ)) * d n := mul_le_mul_of_nonneg_right h1 (hd_nn n)
            _ = 2 * (X : ℝ) * (d n / (n : ℝ)) := by ring
      _ ≤ ∑ n ∈ Finset.Ioc (Nat.floor (r ^ j)) (Nat.floor (r ^ (j + 6))),
            2 * (X : ℝ) * (d n / (n : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro n _ _
          exact mul_nonneg (by positivity) (div_nonneg (hd_nn n) (Nat.cast_nonneg n))
  have hH_split : Hsum d (r ^ j) (r ^ (j + 6)) =
      W j + W (j + 1) + W (j + 2) + W (j + 3) + W (j + 4) + W (j + 5) := by
    have hr_le : ∀ k : ℕ, r ^ k ≤ r ^ (k + 1) := fun k => by
      rw [pow_succ]; nlinarith [pow_nonneg hr_pos.le k]
    have hr_le_add : ∀ a b : ℕ, a ≤ b → r ^ a ≤ r ^ b := fun a b hab =>
      pow_le_pow_right₀ hr_gt1.le hab
    dsimp only [W]
    rw [Hsum_add d (hr_le_add j (j + 5) (by omega)) (hr_le (j + 5)),
      Hsum_add d (hr_le_add j (j + 4) (by omega)) (hr_le (j + 4)),
      Hsum_add d (hr_le_add j (j + 3) (by omega)) (hr_le (j + 3)),
      Hsum_add d (hr_le_add j (j + 2) (by omega)) (hr_le (j + 2)),
      Hsum_add d (hr_le j) (hr_le (j + 1))]
  have hWt : ∀ t : ℕ, W (j + t) ≤ 12 * E / (j : ℝ) ^ β := by
    intro t
    have h1 := hW_decay (j + t) (by omega)
    have hpow : (j : ℝ) ^ β ≤ ((j + t : ℕ) : ℝ) ^ β :=
      Real.rpow_le_rpow hj_pos.le (by exact_mod_cast (Nat.le_add_right j t)) hβ
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hj_pos β) hpow)
  have hH_bound : Hsum d (r ^ j) (r ^ (j + 6)) ≤ 6 * (12 * E) / (j : ℝ) ^ β := by
    rw [hH_split]
    have h0 := hWt 0
    have h1 := hWt 1
    have h2 := hWt 2
    have h3 := hWt 3
    have h4 := hWt 4
    have h5 := hWt 5
    simp only [Nat.add_zero] at h0
    have h6 : 6 * (12 * E) / (j : ℝ) ^ β = 6 * (12 * E / (j : ℝ) ^ β) := by ring
    rw [h6]
    linarith
  have hlogX_le : Real.log (X : ℝ) ≤ (2 * Real.log r) * (j : ℝ) := by
    have h1 : Real.log (X : ℝ) ≤ Real.log (r ^ (j + 2)) := by
      have : (X : ℝ) ≤ r ^ (j + 2) := by
        rw [show j + 2 = m + 1 by omega]
        exact hX_lt_rm1.le
      exact Real.log_le_log hXpos this
    rw [Real.log_pow] at h1
    have hj2 : ((j + 2 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
      exact_mod_cast (show j + 2 ≤ 2 * j by omega)
    nlinarith
  have hpow_log : (Real.log (X : ℝ)) ^ β ≤ (2 * Real.log r) ^ β * (j : ℝ) ^ β := by
    rw [← Real.mul_rpow (by positivity) hj_pos.le]
    exact Real.rpow_le_rpow hlogX_pos.le hlogX_le hβ
  have hinv_j : 1 / (j : ℝ) ^ β ≤ (2 * Real.log r) ^ β / (Real.log (X : ℝ)) ^ β := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hj_pos β) (Real.rpow_pos_of_pos hlogX_pos β)]
    linarith
  calc (orientCount g P Q false true X : ℝ)
      ≤ 2 * (X : ℝ) * (6 * (12 * E) / (j : ℝ) ^ β) :=
        hcount_le_H.trans (mul_le_mul_of_nonneg_left hH_bound (by positivity))
    _ = 12 * (12 * E) * (X : ℝ) * (1 / (j : ℝ) ^ β) := by ring
    _ ≤ 12 * (12 * E) * (X : ℝ) * ((2 * Real.log r) ^ β / (Real.log (X : ℝ)) ^ β) :=
        mul_le_mul_of_nonneg_left hinv_j (by positivity)
    _ = C_out * (X : ℝ) / (Real.log (X : ℝ)) ^ β := by simp only [C_out]; ring


/-- Symmetric version: if `(false, true)` is rare at real rate `β`, so is `(true, false)`. -/
theorem both_orientations_rare_rpow_symm
    {g : ℕ → Bool} (hdef : HasFinDefects g) (heq : OddModEquidist g)
    (P Q : AffineForm) {β : ℝ} (hβ : 0 ≤ β)
    (hrare : RareOrientR g P Q false true β) :
    RareOrientR g P Q true false β :=
  (both_orientations_rare_rpow hdef heq Q P hβ hrare.swap).swap

/-- §5 output at a real rate: one rare orientation makes the unsigned discrepancy count
`discrepCount g P Q X` (both orientations) `O(X (log X)^{-β})`. -/
theorem discrep_rare_rpow
    {g : ℕ → Bool} (hdef : HasFinDefects g) (heq : OddModEquidist g)
    (P Q : AffineForm) {β : ℝ} (hβ : 0 ≤ β)
    (hrare : RareOrientR g P Q true false β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X ≥ X₀,
      (discrepCount g P Q X : ℝ) ≤ C * (X : ℝ) / (Real.log X) ^ β := by
  obtain ⟨C₁, hC₁, X₁, hX₁, h₁⟩ := hrare
  obtain ⟨C₂, hC₂, X₂, hX₂, h₂⟩ :=
    both_orientations_rare_rpow hdef heq P Q hβ ⟨C₁, hC₁, X₁, hX₁, h₁⟩
  refine ⟨C₁ + C₂, by positivity, max X₁ X₂, le_trans hX₁ (le_max_left _ _), fun X hX => ?_⟩
  have a := h₁ X (le_trans (le_max_left _ _) hX)
  have b := h₂ X (le_trans (le_max_right _ _) hX)
  rw [discrepCount_eq_add]
  push_cast
  have : (C₁ + C₂) * (X : ℝ) / Real.log X ^ β =
      C₁ * (X : ℝ) / Real.log X ^ β + C₂ * (X : ℝ) / Real.log X ^ β := by ring
  rw [this]
  linarith

/-! ## Octave form (`X = 2^k`, rate `k^{-β}`), as in `OrientPowerToAdjPower` -/

/-- An octave bound `count(2^k) ≤ C 2^k / k^β` (for `k ≥ k₀`, any real `C`) gives
`RareOrientR` at the same real rate `β ≥ 0`. -/
theorem RareOrientR.of_octave {g : ℕ → Bool} {P Q : AffineForm} {c₁ c₂ : Bool} {β : ℝ}
    (hβ : 0 ≤ β) {C : ℝ} {k₀ : ℕ}
    (h : ∀ k ≥ k₀, (orientCount g P Q c₁ c₂ (2 ^ k) : ℝ) ≤ C * 2 ^ k / (k : ℝ) ^ β) :
    RareOrientR g P Q c₁ c₂ β := by
  set Cp : ℝ := max C 0 with hCp
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  have h' : ∀ k ≥ k₀, (orientCount g P Q c₁ c₂ (2 ^ k) : ℝ) ≤ Cp * 2 ^ k / (k : ℝ) ^ β := by
    intro k hk
    refine (h k hk).trans (div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg k) β))
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3 * Cp * (2 * Real.log 2) ^ β, by positivity, 2 ^ (k₀ + 2), ?_, ?_⟩
  · have : 2 ^ 1 ≤ 2 ^ (k₀ + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  intro X hX
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX
  set k := Nat.log 2 X with hkdef
  have hk_le : 2 ^ k ≤ X := Nat.pow_log_le_self 2 hXpos.ne'
  have hX_lt : X < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) X
  have hk_ge : k₀ + 2 ≤ k := Nat.le_log_of_pow_le (by decide) hX
  have hsub :
      (Finset.Ico X (2 * X)).filter (fun n => g (P.evalNat n) = c₁ ∧ g (Q.evalNat n) = c₂) ⊆
      (Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter
          (fun n => g (P.evalNat n) = c₁ ∧ g (Q.evalNat n) = c₂) ∪
      (Finset.Ico (2 ^ (k + 1)) (2 * 2 ^ (k + 1))).filter
          (fun n => g (P.evalNat n) = c₁ ∧ g (Q.evalNat n) = c₂) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union] at hn ⊢
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    by_cases hlt : n < 2 ^ (k + 1)
    · left; exact ⟨⟨by omega, by omega⟩, hn.2⟩
    · right; exact ⟨⟨by omega, by omega⟩, hn.2⟩
  have hcard : (orientCount g P Q c₁ c₂ X : ℝ) ≤
      (orientCount g P Q c₁ c₂ (2 ^ k) : ℝ) + (orientCount g P Q c₁ c₂ (2 ^ (k + 1)) : ℝ) := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    unfold orientCount
    exact_mod_cast this
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkβ : 0 < (k : ℝ) ^ β := Real.rpow_pos_of_pos hkpos β
  have hk1β : (k : ℝ) ^ β ≤ ((k + 1 : ℕ) : ℝ) ^ β :=
    Real.rpow_le_rpow hkpos.le (by exact_mod_cast Nat.le_succ k) hβ
  have h1 := h' k (by omega)
  have h2 : (orientCount g P Q c₁ c₂ (2 ^ (k + 1)) : ℝ) ≤ Cp * 2 ^ (k + 1) / (k : ℝ) ^ β :=
    (h' (k + 1) (by omega)).trans (div_le_div_of_nonneg_left (by positivity) hkβ hk1β)
  have hXr : (2 : ℝ) ^ k ≤ (X : ℝ) := by exact_mod_cast hk_le
  have hXr' : (X : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hX_lt
  have hcount : (orientCount g P Q c₁ c₂ X : ℝ) ≤ 3 * Cp * (X : ℝ) / (k : ℝ) ^ β := by
    have e : Cp * 2 ^ k / (k : ℝ) ^ β + Cp * 2 ^ (k + 1) / (k : ℝ) ^ β =
        3 * Cp * (2 : ℝ) ^ k / (k : ℝ) ^ β := by rw [pow_succ]; ring
    refine hcard.trans ((add_le_add h1 h2).trans ?_)
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith) hkβ.le
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXpos
  have hlogX_pos : 0 < Real.log (X : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hlogX_le : Real.log (X : ℝ) ≤ (2 * Real.log 2) * (k : ℝ) := by
    have h1' : Real.log (X : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) := Real.log_le_log hXposR hXr'.le
    rw [Real.log_pow] at h1'
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (show k + 1 ≤ 2 * k by omega)
    nlinarith
  have hpow : Real.log (X : ℝ) ^ β ≤ (2 * Real.log 2) ^ β * (k : ℝ) ^ β := by
    rw [← Real.mul_rpow (by positivity) hkpos.le]
    exact Real.rpow_le_rpow hlogX_pos.le hlogX_le hβ
  have hlXβ : 0 < Real.log (X : ℝ) ^ β := Real.rpow_pos_of_pos hlogX_pos β
  refine hcount.trans ?_
  rw [div_le_div_iff₀ hkβ hlXβ]
  calc 3 * Cp * (X : ℝ) * Real.log (X : ℝ) ^ β
      ≤ 3 * Cp * (X : ℝ) * ((2 * Real.log 2) ^ β * (k : ℝ) ^ β) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 3 * Cp * (2 * Real.log 2) ^ β * (X : ℝ) * (k : ℝ) ^ β := by ring

/-- A bound `count(X) ≤ C X / (log X)^β` for large integers `X` gives the octave form
`count(2^k) ≤ C' 2^k / k^β` for large `k`. -/
theorem discrep_octave_rpow {g : ℕ → Bool} {P Q : AffineForm} {β : ℝ} {C : ℝ} {X₀ : ℕ}
    (h : ∀ X ≥ X₀, (discrepCount g P Q X : ℝ) ≤ C * (X : ℝ) / (Real.log X) ^ β) :
    ∃ (C' : ℝ) (k₁ : ℕ), ∀ k ≥ k₁,
      (discrepCount g P Q (2 ^ k) : ℝ) ≤ C' * 2 ^ k / (k : ℝ) ^ β := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C / Real.log 2 ^ β, X₀ + 1, fun k hk => ?_⟩
  have hkX : X₀ ≤ 2 ^ k := le_trans (by omega) (Nat.lt_two_pow_self (n := k)).le
  have hb := h (2 ^ k) hkX
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog : Real.log (((2 ^ k : ℕ) : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  rw [hlog, Real.mul_rpow hkpos.le hlog2.le] at hb
  push_cast at hb
  have e : C * (2 : ℝ) ^ k / ((k : ℝ) ^ β * Real.log 2 ^ β) =
      C / Real.log 2 ^ β * 2 ^ k / (k : ℝ) ^ β := by
    have := (Real.rpow_pos_of_pos hlog2 β).ne'
    have := (Real.rpow_pos_of_pos hkpos β).ne'
    field_simp
  rw [e] at hb
  exact hb

/-- Hart §5 in the octave form of `OrientPowerToAdjPower`: if the orientation `(true, false)`
has `count(2^k) ≤ C 2^k / k^β` for large `k` (real `β ≥ 0`), then the unsigned discrepancy
`discrepCount g P Q (2^k)` (both orientations) is `≤ C' 2^k / k^β` for large `k`. -/
theorem octave_transfer_rpow
    {g : ℕ → Bool} (hdef : HasFinDefects g) (heq : OddModEquidist g)
    (P Q : AffineForm) {β : ℝ} (hβ : 0 ≤ β) (C : ℝ) (k₀ : ℕ)
    (h : ∀ k ≥ k₀, (orientCount g P Q true false (2 ^ k) : ℝ) ≤ C * 2 ^ k / (k : ℝ) ^ β) :
    ∃ (C' : ℝ) (k₁ : ℕ), ∀ k ≥ k₁,
      (discrepCount g P Q (2 ^ k) : ℝ) ≤ C' * 2 ^ k / (k : ℝ) ^ β := by
  obtain ⟨C₁, -, X₁, -, h₁⟩ :=
    discrep_rare_rpow hdef heq P Q hβ (RareOrientR.of_octave hβ h)
  exact discrep_octave_rpow h₁

end CollatzConjecture.AffineCriterion.HartFluxReal

#print axioms CollatzConjecture.AffineCriterion.HartFluxReal.both_orientations_rare_rpow
#print axioms CollatzConjecture.AffineCriterion.HartFluxReal.discrep_rare_rpow
#print axioms CollatzConjecture.AffineCriterion.HartFluxReal.octave_transfer_rpow
