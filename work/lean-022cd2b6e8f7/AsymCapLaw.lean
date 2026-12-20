import Mathlib
import Collatz.Community.Ledger.TwoAtomCapLaw

/-!
# Asymmetric two-atom + uniform cap law (abstract)

Law of `c`: atom `pL` at `3/100`, atom `pH` at `8/100`, remaining mass `q = 1 - pL - pH` uniform on
`[mu - s, mu + s] ⊆ [3/100, 8/100]`, with `mu` fixed by the mean `11/200`.
No measure is built.  `R` (stop-loss `E[(x-c)+]`) and `M2` (second moment) are closed forms.
This extends `TwoAtomCapLaw` (landed, lean-95d95a85d1c8, symmetric case): we reuse its `G`
(`g(x) = E0 - A/(d+x)`), `G_deriv` and `tangent_inv`, and define a new asymmetric `R`.
The general `c1 < m < c2` midpoint form is not done.
-/

namespace AsymCapLaw

open TwoAtomCapLaw (G G_deriv tangent_inv)

/-- Stop-loss of the uniform part on `[mu - s, mu + s]`. -/
noncomputable def RUm (mu s x : ℝ) : ℝ :=
  if x ≤ mu - s then 0
  else if x ≤ mu + s then (x - (mu - s))^2 / (4*s)
  else x - mu

/-- Asymmetric stop-loss `E[(x-c)+]`, closed form. -/
noncomputable def R (pL pH mu s x : ℝ) : ℝ :=
  pL * max (x - 3/100) 0 + pH * max (x - 8/100) 0 + (1 - pL - pH) * RUm mu s x

/-- Mean of the law. -/
noncomputable def mean (pL pH mu : ℝ) : ℝ := pL * (3/100) + pH * (8/100) + (1 - pL - pH) * mu

/-- Second moment of the law (closed form; uniform part contributes `mu^2 + s^2/3`). -/
noncomputable def M2 (pL pH mu s : ℝ) : ℝ :=
  pL * (3/100)^2 + pH * (8/100)^2 + (1 - pL - pH) * (mu^2 + s^2/3)

/-- Claimed variance formula. -/
noncomputable def Vform (pL pH s : ℝ) : ℝ :=
  (pL + pH)/1600 + (1 - pL - pH) * s^2 / 3 + (pL - pH)^2 / (1600 * (1 - pL - pH))

/-- Standing hypotheses. -/
structure Hyp (pL pH mu s : ℝ) : Prop where
  hpL : 0 ≤ pL
  hpH : 0 ≤ pH
  hq : 0 < 1 - pL - pH
  hs : 0 < s
  hlo : 3/100 ≤ mu - s
  hhi : mu + s ≤ 8/100
  hmu : (1 - pL - pH) * (mu - 11/200) = (pL - pH) / 40

/-! ### Clause (1) -/

theorem mean_eq_iff (pL pH mu : ℝ) :
    mean pL pH mu = 11/200 ↔ (1 - pL - pH) * (mu - 11/200) = (pL - pH) / 40 := by
  unfold mean
  constructor <;> intro h <;> linear_combination h

theorem mean_eq_iff_div {pL pH mu : ℝ} (hq : 0 < 1 - pL - pH) :
    mean pL pH mu = 11/200 ↔ mu = 11/200 + (pL - pH) / (40 * (1 - pL - pH)) := by
  have hne : 40 * (1 - pL - pH) ≠ 0 := (mul_pos (by norm_num) hq).ne'
  rw [mean_eq_iff]
  constructor
  · intro h
    have e : (mu - 11/200) * (40 * (1 - pL - pH)) = pL - pH := by linear_combination 40 * h
    have := (eq_div_iff hne).2 e
    linarith
  · intro h
    have h2 : mu - 11/200 = (pL - pH) / (40 * (1 - pL - pH)) := by linarith
    rw [eq_div_iff hne] at h2
    linear_combination (1/40) * h2

lemma RUm_zero {mu s x : ℝ} (h : x ≤ mu - s) : RUm mu s x = 0 := by
  unfold RUm; rw [if_pos h]

lemma RUm_eq_quad {mu s x : ℝ} (h1 : mu - s ≤ x) (h2 : x ≤ mu + s) :
    RUm mu s x = (x - (mu - s))^2 / (4*s) := by
  unfold RUm
  by_cases h : x ≤ mu - s
  · rw [if_pos h]
    have e : x - (mu - s) = 0 := by linarith
    rw [e]; simp
  · rw [if_neg h, if_pos h2]

lemma RUm_eq_lin {mu s x : ℝ} (hs : 0 < s) (h : mu + s ≤ x) : RUm mu s x = x - mu := by
  unfold RUm
  have h1 : ¬ x ≤ mu - s := by push Not; linarith
  rw [if_neg h1]
  by_cases h2 : x ≤ mu + s
  · rw [if_pos h2]
    have e : x = mu + s := le_antisymm h2 h
    rw [e]
    field_simp
    ring
  · rw [if_neg h2]

lemma RUm_nonneg {mu s : ℝ} (hs : 0 < s) (x : ℝ) : 0 ≤ RUm mu s x := by
  unfold RUm
  split_ifs with h1 h2
  · exact le_refl _
  · positivity
  · push Not at h1 h2; linarith

lemma RUm_ge_line {mu s : ℝ} (hs : 0 < s) (x : ℝ) : x - mu ≤ RUm mu s x := by
  unfold RUm
  split_ifs with h1 h2
  · linarith
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - mu - s)]
  · exact le_refl _

lemma R_below {pL pH mu s : ℝ} (H : Hyp pL pH mu s) {x : ℝ} (hx : x ≤ 3/100) :
    R pL pH mu s x = 0 := by
  have h0 := H.hlo
  have hs := H.hs
  have e1 : max (x - 3/100) 0 = 0 := max_eq_right (by linarith)
  have e2 : max (x - 8/100) 0 = 0 := max_eq_right (by linarith)
  have e3 : RUm mu s x = 0 := RUm_zero (by linarith)
  unfold R
  rw [e1, e2, e3]; ring

lemma R_high {pL pH mu s : ℝ} (H : Hyp pL pH mu s) {x : ℝ} (hx : 8/100 ≤ x) :
    R pL pH mu s x = x - 11/200 := by
  have h1 : max (x - 3/100) 0 = x - 3/100 := max_eq_left (by linarith)
  have h2 : max (x - 8/100) 0 = x - 8/100 := max_eq_left (by linarith)
  have h3 : RUm mu s x = x - mu := RUm_eq_lin H.hs (by linarith [H.hhi])
  unfold R
  rw [h1, h2, h3]
  linear_combination (-1:ℝ) * H.hmu

/-- Clause (1): `R(8/100) = 1/40`. -/
theorem R_eight {pL pH mu s : ℝ} (H : Hyp pL pH mu s) : R pL pH mu s (8/100) = 1/40 := by
  rw [R_high H le_rfl]; norm_num

lemma R_ge_slope {pL pH mu s : ℝ} (H : Hyp pL pH mu s) {x : ℝ} (hx : 3/100 ≤ x) :
    pL * (x - 3/100) ≤ R pL pH mu s x := by
  have h1 : max (x - 3/100) 0 = x - 3/100 := max_eq_left (by linarith)
  have h2 : 0 ≤ max (x - 8/100) 0 := le_max_right _ _
  have h3 := RUm_nonneg (mu := mu) H.hs x
  have a1 := mul_nonneg H.hpH h2
  have a2 := mul_nonneg H.hq.le h3
  unfold R
  rw [h1]
  linarith

lemma pH_le_half {pL pH mu s : ℝ} (H : Hyp pL pH mu s) : pH ≤ 1/2 := by
  have h1 : 0 ≤ mu - 3/100 := by linarith [H.hlo, H.hs]
  nlinarith [mul_nonneg H.hq.le h1, H.hmu]

/-- Supporting line of `R` at `8/100` from the left. -/
lemma R_ge_line {pL pH mu s : ℝ} (H : Hyp pL pH mu s) {x : ℝ} (hx : x ≤ 8/100) :
    1/40 + (1 - pH) * (x - 8/100) ≤ R pL pH mu s x := by
  rcases le_or_gt x (3/100) with h | h
  · rw [R_below H h]
    have hp := pH_le_half H
    nlinarith [mul_nonneg (show 0 ≤ 1 - pH by linarith) (show 0 ≤ -(5/100) - (x - 8/100) by linarith)]
  · have h1 : max (x - 3/100) 0 = x - 3/100 := max_eq_left (by linarith)
    have h2 : max (x - 8/100) 0 = 0 := max_eq_right (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (RUm_ge_line (mu := mu) H.hs x) H.hq.le
    unfold R
    rw [h1, h2]
    nlinarith [h3, H.hmu]

/-- `R` is nonnegative. -/
lemma R_nonneg {pL pH mu s : ℝ} (H : Hyp pL pH mu s) (x : ℝ) : 0 ≤ R pL pH mu s x := by
  unfold R
  have a := mul_nonneg H.hpL (le_max_right (x - 3/100) 0)
  have b := mul_nonneg H.hpH (le_max_right (x - 8/100) 0)
  have c := mul_nonneg H.hq.le (RUm_nonneg (mu := mu) H.hs x)
  linarith

/-! ### Derivatives -/

lemma quad_deriv {a s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y - a)^2 / (4*s)) ((x - a) / (2*s)) x := by
  have hs' : s ≠ 0 := hs.ne'
  have := (((hasDerivAt_id x).sub_const a).pow 2).div_const (4*s)
  exact this.congr_deriv (by
    first
      | (simp; field_simp; ring)
      | (field_simp; ring)
      | (simp; field_simp)
      | simp
      | field_simp)

lemma RUm_deriv_lo {mu s : ℝ} (hs : 0 < s) (hlo : 3/100 ≤ mu - s) :
    HasDerivWithinAt (RUm mu s) 0 (Set.Ici (3/100)) (3/100) := by
  have h0 : RUm mu s (3/100) = 0 := RUm_zero hlo
  rcases lt_or_eq_of_le hlo with hlt | heq
  · have hmem : Set.Ico (3/100 : ℝ) (mu - s) ∈ nhdsWithin (3/100 : ℝ) (Set.Ici (3/100)) :=
      Ico_mem_nhdsGE hlt
    have hev : RUm mu s =ᶠ[nhdsWithin (3/100) (Set.Ici (3/100))] (fun _ : ℝ => (0:ℝ)) := by
      filter_upwards [hmem] with x hx
      show RUm mu s x = 0
      exact RUm_zero hx.2.le
    exact (hasDerivWithinAt_const (3/100 : ℝ) (Set.Ici (3/100 : ℝ)) (0:ℝ)).congr_of_eventuallyEq hev h0
  · have hmem : Set.Ico (3/100 : ℝ) (mu + s) ∈ nhdsWithin (3/100 : ℝ) (Set.Ici (3/100)) :=
      Ico_mem_nhdsGE (by linarith)
    have hq := (quad_deriv (a := mu - s) hs (3/100)).hasDerivWithinAt (s := Set.Ici (3/100))
    have e : (3/100 : ℝ) - (mu - s) = 0 := by linarith
    have hq' : HasDerivWithinAt (fun y : ℝ => (y - (mu - s))^2 / (4*s)) 0 (Set.Ici (3/100)) (3/100) :=
      hq.congr_deriv (by rw [e]; simp)
    have hev : RUm mu s =ᶠ[nhdsWithin (3/100) (Set.Ici (3/100))]
        (fun y : ℝ => (y - (mu - s))^2 / (4*s)) := by
      filter_upwards [hmem] with x hx
      show RUm mu s x = (x - (mu - s))^2 / (4*s)
      exact RUm_eq_quad (by linarith [hx.1]) hx.2.le
    have h0' : RUm mu s (3/100) = ((3/100 : ℝ) - (mu - s))^2 / (4*s) := by
      rw [h0, e]; simp
    exact hq'.congr_of_eventuallyEq hev h0'

/-- Clause (2): `R'_+(3/100) = pL`. -/
theorem R_rightDeriv_lo {pL pH mu s : ℝ} (H : Hyp pL pH mu s) :
    HasDerivWithinAt (R pL pH mu s) pL (Set.Ici (3/100)) (3/100) := by
  have h1 : HasDerivWithinAt (fun x : ℝ => pL * (x - 3/100)) pL (Set.Ici (3/100)) (3/100) := by
    have := (((hasDerivAt_id (3/100 : ℝ)).sub_const (3/100)).const_mul pL).hasDerivWithinAt
      (s := Set.Ici (3/100))
    exact this.congr_deriv (by simp)
  have h2 := (RUm_deriv_lo H.hs H.hlo).const_mul (1 - pL - pH)
  have hf : HasDerivWithinAt (fun x : ℝ => pL * (x - 3/100) + (1 - pL - pH) * RUm mu s x) pL
      (Set.Ici (3/100)) (3/100) := (h1.add h2).congr_deriv (by ring)
  have hmem : Set.Ico (3/100 : ℝ) (8/100) ∈ nhdsWithin (3/100 : ℝ) (Set.Ici (3/100)) :=
    Ico_mem_nhdsGE (by norm_num)
  have hev : R pL pH mu s =ᶠ[nhdsWithin (3/100) (Set.Ici (3/100))]
      (fun x : ℝ => pL * (x - 3/100) + (1 - pL - pH) * RUm mu s x) := by
    filter_upwards [hmem] with x hx
    show R pL pH mu s x = pL * (x - 3/100) + (1 - pL - pH) * RUm mu s x
    have e1 : max (x - 3/100) 0 = x - 3/100 := max_eq_left (by linarith [hx.1])
    have e2 : max (x - 8/100) 0 = 0 := max_eq_right (by linarith [hx.2])
    unfold R
    rw [e1, e2]; ring
  have h0 : R pL pH mu s (3/100) = pL * ((3/100 : ℝ) - 3/100) + (1 - pL - pH) * RUm mu s (3/100) := by
    rw [R_below H le_rfl, RUm_zero H.hlo]; ring
  exact hf.congr_of_eventuallyEq hev h0

/-- Clause (3): `R'_+(8/100) = 1`. -/
theorem R_rightDeriv_hi {pL pH mu s : ℝ} (H : Hyp pL pH mu s) :
    HasDerivWithinAt (R pL pH mu s) 1 (Set.Ici (8/100)) (8/100) := by
  have hf : HasDerivWithinAt (fun x : ℝ => x - 11/200) 1 (Set.Ici (8/100)) (8/100) := by
    have := ((hasDerivAt_id (8/100 : ℝ)).sub_const (11/200)).hasDerivWithinAt (s := Set.Ici (8/100))
    exact this
  have hev : R pL pH mu s =ᶠ[nhdsWithin (8/100) (Set.Ici (8/100))] (fun x : ℝ => x - 11/200) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact R_high H hx
  exact hf.congr_of_eventuallyEq hev (R_high H le_rfl)

/-- Clause (3): `R'_-(8/100) = 1 - pH`. -/
theorem R_leftDeriv_hi {pL pH mu s : ℝ} (H : Hyp pL pH mu s) :
    HasDerivWithinAt (R pL pH mu s) (1 - pH) (Set.Iic (8/100)) (8/100) := by
  have hs := H.hs
  have hlt : mu - s < 8/100 := by linarith [H.hhi]
  have hpl : HasDerivAt (fun x : ℝ => pL * (x - 3/100)) pL (8/100) := by
    have := ((hasDerivAt_id (8/100 : ℝ)).sub_const (3/100)).const_mul pL
    exact this.congr_deriv (by simp)
  have hR8 := R_high H (le_refl (8/100 : ℝ))
  rcases lt_or_eq_of_le H.hhi with hlt2 | heq
  · have hq : HasDerivAt (fun x : ℝ => (1 - pL - pH) * (x - mu)) (1 - pL - pH) (8/100) := by
      have := ((hasDerivAt_id (8/100 : ℝ)).sub_const mu).const_mul (1 - pL - pH)
      exact this.congr_deriv (by simp)
    have hf : HasDerivWithinAt (fun x : ℝ => pL * (x - 3/100) + (1 - pL - pH) * (x - mu)) (1 - pH)
        (Set.Iic (8/100)) (8/100) :=
      ((hpl.add hq).hasDerivWithinAt).congr_deriv (by ring)
    have hmem : Set.Icc (mu + s) (8/100 : ℝ) ∈ nhdsWithin (8/100 : ℝ) (Set.Iic (8/100)) :=
      Icc_mem_nhdsLE hlt2
    have hev : R pL pH mu s =ᶠ[nhdsWithin (8/100) (Set.Iic (8/100))]
        (fun x : ℝ => pL * (x - 3/100) + (1 - pL - pH) * (x - mu)) := by
      filter_upwards [hmem] with x hx
      show R pL pH mu s x = pL * (x - 3/100) + (1 - pL - pH) * (x - mu)
      have e1 : max (x - 3/100) 0 = x - 3/100 := max_eq_left (by linarith [hx.1, H.hlo])
      have e2 : max (x - 8/100) 0 = 0 := max_eq_right (by linarith [hx.2])
      have e3 : RUm mu s x = x - mu := RUm_eq_lin hs hx.1
      unfold R
      rw [e1, e2, e3]; ring
    refine hf.congr_of_eventuallyEq hev ?_
    show R pL pH mu s (8/100) = pL * ((8/100 : ℝ) - 3/100) + (1 - pL - pH) * ((8/100 : ℝ) - mu)
    rw [hR8]; linear_combination H.hmu
  · have e : (8/100 : ℝ) - (mu - s) = 2 * s := by linarith
    have hq0 := (quad_deriv (a := mu - s) hs (8/100)).const_mul (1 - pL - pH)
    have hf : HasDerivWithinAt
        (fun x : ℝ => pL * (x - 3/100) + (1 - pL - pH) * ((x - (mu - s))^2 / (4*s))) (1 - pH)
        (Set.Iic (8/100)) (8/100) := by
      refine ((hpl.add hq0).hasDerivWithinAt).congr_deriv ?_
      have e2 : 2 * s / (2 * s) = 1 := div_self (by positivity)
      rw [e, e2]; ring
    have hmem : Set.Icc (mu - s) (8/100 : ℝ) ∈ nhdsWithin (8/100 : ℝ) (Set.Iic (8/100)) :=
      Icc_mem_nhdsLE hlt
    have hev : R pL pH mu s =ᶠ[nhdsWithin (8/100) (Set.Iic (8/100))]
        (fun x : ℝ => pL * (x - 3/100) + (1 - pL - pH) * ((x - (mu - s))^2 / (4*s))) := by
      filter_upwards [hmem] with x hx
      show R pL pH mu s x = pL * (x - 3/100) + (1 - pL - pH) * ((x - (mu - s))^2 / (4*s))
      have e1 : max (x - 3/100) 0 = x - 3/100 := max_eq_left (by linarith [hx.1, H.hlo])
      have e2 : max (x - 8/100) 0 = 0 := max_eq_right (by linarith [hx.2])
      have e3 : RUm mu s x = (x - (mu - s))^2 / (4*s) := RUm_eq_quad hx.1 (by linarith [hx.2])
      unfold R
      rw [e1, e2, e3]; ring
    refine hf.congr_of_eventuallyEq hev ?_
    show R pL pH mu s (8/100) = pL * ((8/100 : ℝ) - 3/100) + (1 - pL - pH) * (((8/100 : ℝ) - (mu - s))^2 / (4*s))
    have e3 : RUm mu s (8/100) = ((8/100 : ℝ) - (mu - s))^2 / (4*s) :=
      RUm_eq_quad (by linarith) (by linarith)
    have e4 : RUm mu s (8/100) = 8/100 - mu := RUm_eq_lin hs (by linarith)
    have e5 : ((8/100 : ℝ) - (mu - s))^2 / (4*s) = 8/100 - mu := by rw [← e3, e4]
    rw [e5, hR8]; linear_combination H.hmu

/-! ### One-sided derivative tests -/

lemma right_nonpos {f : ℝ → ℝ} {f' a : ℝ} (hd : HasDerivWithinAt f f' (Set.Ici a) a)
    (hmax : ∀ x, a ≤ x → f x ≤ f a) : f' ≤ 0 := by
  have hloc : IsLocalMaxOn f (Set.Ici a) a :=
    IsMaxOn.isLocalMaxOn (by rw [isMaxOn_iff]; intro x hx; exact hmax x hx)
  have hF := hd.hasFDerivWithinAt
  have hy : (1:ℝ) ∈ posTangentConeAt (Set.Ici a) a :=
    mem_posTangentConeAt_of_segment_subset
      ((convex_Ici a).segment_subset (Set.mem_Ici.2 le_rfl) (show a + 1 ∈ Set.Ici a from by
        show a ≤ a + 1; linarith))
  have h2 := hloc.hasFDerivWithinAt_nonpos hF hy
  simp at h2
  linarith

lemma left_nonneg {f : ℝ → ℝ} {f' a : ℝ} (hd : HasDerivWithinAt f f' (Set.Iic a) a) (ha : 0 < a)
    (hmax : ∀ x, 0 ≤ x → x ≤ a → f x ≤ f a) : 0 ≤ f' := by
  have hloc : IsLocalMaxOn f (Set.Icc 0 a) a :=
    IsMaxOn.isLocalMaxOn (by rw [isMaxOn_iff]; intro x hx; exact hmax x hx.1 hx.2)
  have hsub : Set.Icc (0:ℝ) a ⊆ Set.Iic a := Set.Icc_subset_Iic_self
  have hF := (hd.mono hsub).hasFDerivWithinAt
  have hy : (-a) ∈ posTangentConeAt (Set.Icc 0 a) a :=
    mem_posTangentConeAt_of_segment_subset
      ((convex_Icc 0 a).segment_subset (Set.right_mem_Icc.2 ha.le)
        (show a + -a ∈ Set.Icc 0 a from by constructor <;> linarith))
  have h2 := hloc.hasFDerivWithinAt_nonpos hF hy
  simp at h2
  nlinarith

/-! ### Clause (2): pin at `3/100` -/

/-- Clause (2): `x = 3/100` maximises `g - w R` over `x ≥ 0` iff `g'(3/100) ≤ w pL`,
where `g'(3/100) = A/(d+3/100)^2`. -/
theorem pin_iff {pL pH mu s E0 A d w : ℝ} (H : Hyp pL pH mu s) (hA : 0 < A) (hd : 0 < d)
    (hw : 0 < w) :
    (∀ x : ℝ, 0 ≤ x → G E0 A d x - w * R pL pH mu s x ≤ G E0 A d (3/100) - w * R pL pH mu s (3/100))
      ↔ A / (d + 3/100)^2 ≤ w * pL := by
  constructor
  · intro hmax
    have hG := (G_deriv E0 A d (3/100) (by linarith)).hasDerivWithinAt (s := Set.Ici (3/100))
    have hφ := hG.sub ((R_rightDeriv_lo H).const_mul w)
    have := right_nonpos hφ (fun x hx => hmax x (by linarith))
    linarith
  · intro hslope x hx
    rw [R_below H le_rfl (x := 3/100)]
    by_cases h : x ≤ 3/100
    · rw [R_below H h]
      unfold G
      have : A / (d + 3/100) ≤ A / (d + x) :=
        div_le_div_of_nonneg_left hA.le (by linarith) (by linarith)
      linarith
    · push Not at h
      have hRx := R_ge_slope H h.le
      have ht := tangent_inv (y := d + x) (y0 := d + 3/100) (by linarith) (by linarith)
      have hxy : (d + x) - (d + 3/100) = x - 3/100 := by ring
      rw [hxy] at ht
      have h1 : A * (1/(d + 3/100) - 1/(d + x)) ≤ A * ((x - 3/100) / (d + 3/100)^2) :=
        mul_le_mul_of_nonneg_left ht hA.le
      have h2 : A * ((x - 3/100) / (d + 3/100)^2) = (A / (d + 3/100)^2) * (x - 3/100) := by ring
      have h3 : (A / (d + 3/100)^2) * (x - 3/100) ≤ (w * pL) * (x - 3/100) :=
        mul_le_mul_of_nonneg_right hslope (by linarith)
      have h4 : w * (pL * (x - 3/100)) ≤ w * R pL pH mu s x := mul_le_mul_of_nonneg_left hRx hw.le
      unfold G
      have e1 : A / (d + 3/100) = A * (1/(d + 3/100)) := by ring
      have e2 : A / (d + x) = A * (1/(d + x)) := by ring
      rw [e1, e2]
      nlinarith

/-! ### Clause (3): upper kink at `8/100` -/

/-- Clause (3): `x = 8/100` maximises `g - w R` over `x ≥ 0` iff
`w (1 - pH) ≤ g'(8/100) ≤ w`, where `g'(8/100) = A/(d+8/100)^2`. -/
theorem upper_iff {pL pH mu s E0 A d w : ℝ} (H : Hyp pL pH mu s) (hA : 0 < A) (hd : 0 < d)
    (hw : 0 < w) :
    (∀ x : ℝ, 0 ≤ x → G E0 A d x - w * R pL pH mu s x ≤ G E0 A d (8/100) - w * R pL pH mu s (8/100))
      ↔ (w * (1 - pH) ≤ A / (d + 8/100)^2 ∧ A / (d + 8/100)^2 ≤ w) := by
  constructor
  · intro hmax
    have hG := G_deriv E0 A d (8/100) (by linarith)
    have hr := (hG.hasDerivWithinAt (s := Set.Ici (8/100))).sub ((R_rightDeriv_hi H).const_mul w)
    have hl := (hG.hasDerivWithinAt (s := Set.Iic (8/100))).sub ((R_leftDeriv_hi H).const_mul w)
    have h1 := right_nonpos hr (fun x hx => hmax x (by linarith))
    have h2 := left_nonneg hl (by norm_num) (fun x hx _ => hmax x hx)
    constructor <;> nlinarith
  · rintro ⟨hlow, hup⟩ x hx
    have hR8 := R_eight H
    rw [hR8]
    have ht := tangent_inv (y := d + x) (y0 := d + 8/100) (by linarith) (by linarith)
    have hxy : (d + x) - (d + 8/100) = x - 8/100 := by ring
    rw [hxy] at ht
    have h1 : A * (1/(d + 8/100) - 1/(d + x)) ≤ A * ((x - 8/100) / (d + 8/100)^2) :=
      mul_le_mul_of_nonneg_left ht hA.le
    have h2 : A * ((x - 8/100) / (d + 8/100)^2) = (A / (d + 8/100)^2) * (x - 8/100) := by ring
    have hG : G E0 A d x - G E0 A d (8/100) ≤ (A / (d + 8/100)^2) * (x - 8/100) := by
      unfold G
      have e1 : A / (d + 8/100) = A * (1/(d + 8/100)) := by ring
      have e2 : A / (d + x) = A * (1/(d + x)) := by ring
      rw [e1, e2]
      linarith
    rcases le_or_gt (8/100) x with h | h
    · rw [R_high H h]
      have : (A / (d + 8/100)^2) * (x - 8/100) ≤ w * (x - 8/100) :=
        mul_le_mul_of_nonneg_right hup (by linarith)
      nlinarith
    · have hRl := R_ge_line H h.le
      have h3 : (A / (d + 8/100)^2) * (x - 8/100) ≤ (w * (1 - pH)) * (x - 8/100) :=
        mul_le_mul_of_nonpos_right hlow (by linarith)
      have h4 : w * (1/40 + (1 - pH) * (x - 8/100)) ≤ w * R pL pH mu s x :=
        mul_le_mul_of_nonneg_left hRl hw.le
      nlinarith

/-! ### Clause (4): variance, swap invariance -/

theorem var_formula {pL pH mu s : ℝ} (H : Hyp pL pH mu s) :
    M2 pL pH mu s - (11/200)^2 = Vform pL pH s := by
  have hq := H.hq
  have hne : 1600 * (1 - pL - pH) ≠ 0 := (mul_pos (by norm_num) hq).ne'
  have ht : (mu - 11/200) * (1 - pL - pH) = (pL - pH) / 40 := by linear_combination H.hmu
  have key : M2 pL pH mu s - (11/200)^2
      = (pL + pH)/1600 + (1 - pL - pH) * s^2 / 3 + (1 - pL - pH) * (mu - 11/200)^2 := by
    unfold M2; linear_combination (11/100) * ht
  have e : pL - pH = 40 * (1 - pL - pH) * (mu - 11/200) := by linear_combination (-40) * ht
  have h2 : (pL - pH)^2 / (1600 * (1 - pL - pH)) = (1 - pL - pH) * (mu - 11/200)^2 := by
    rw [div_eq_iff hne]
    linear_combination ((pL - pH) + 40 * (1 - pL - pH) * (mu - 11/200)) * e
  unfold Vform
  rw [key, h2]

theorem Vform_swap (pL pH s : ℝ) : Vform pL pH s = Vform pH pL s := by
  unfold Vform
  have e : 1 - pH - pL = 1 - pL - pH := by ring
  rw [e]; ring

theorem swap_hyp {pL pH mu s : ℝ} (H : Hyp pL pH mu s) : Hyp pH pL (11/100 - mu) s where
  hpL := H.hpH
  hpH := H.hpL
  hq := by have := H.hq; linarith
  hs := H.hs
  hlo := by have := H.hhi; linarith
  hhi := by have := H.hlo; linarith
  hmu := by
    have := H.hmu
    linear_combination (-1:ℝ) * this

/-- Clause (4), swap invariance: the swapped law (atoms exchanged, `mu ↦ 11/100 - mu`) has the
same variance. -/
theorem var_swap {pL pH mu s : ℝ} (H : Hyp pL pH mu s) :
    M2 pL pH mu s - (11/200)^2 = M2 pH pL (11/100 - mu) s - (11/200)^2 := by
  rw [var_formula H, var_formula (swap_hyp H), Vform_swap]

/-! ### Clause (5): non-monotone in the atom imbalance at fixed total -/

lemma hypA : Hyp (3/10) (1/10) (19/300) (1/200) where
  hpL := by norm_num
  hpH := by norm_num
  hq := by norm_num
  hs := by norm_num
  hlo := by norm_num
  hhi := by norm_num
  hmu := by norm_num

lemma hypB : Hyp (1/10) (3/10) (7/150) (1/200) where
  hpL := by norm_num
  hpH := by norm_num
  hq := by norm_num
  hs := by norm_num
  hlo := by norm_num
  hhi := by norm_num
  hmu := by norm_num

/-- Clause (5): at fixed total `pL + pH = 2/5`, `s = 1/200`, the two orderings of `R(4/100)` and
`R(7/100)` are opposite for `(pL, pH) = (3/10, 1/10)` versus `(1/10, 3/10)`. -/
theorem R_crossing :
    R (3/10) (1/10) (19/300) (1/200) (4/100) = 3/1000 ∧
    R (1/10) (3/10) (7/150) (1/200) (4/100) = 1/1000 ∧
    R (3/10) (1/10) (19/300) (1/200) (7/100) = 2/125 ∧
    R (1/10) (3/10) (7/150) (1/200) (7/100) = 9/500 ∧
    R (1/10) (3/10) (7/150) (1/200) (4/100) < R (3/10) (1/10) (19/300) (1/200) (4/100) ∧
    R (3/10) (1/10) (19/300) (1/200) (7/100) < R (1/10) (3/10) (7/150) (1/200) (7/100) := by
  have a1 : R (3/10) (1/10) (19/300) (1/200) (4/100) = 3/1000 := by norm_num [R, RUm]
  have a2 : R (1/10) (3/10) (7/150) (1/200) (4/100) = 1/1000 := by norm_num [R, RUm]
  have a3 : R (3/10) (1/10) (19/300) (1/200) (7/100) = 2/125 := by norm_num [R, RUm]
  have a4 : R (1/10) (3/10) (7/150) (1/200) (7/100) = 9/500 := by norm_num [R, RUm]
  refine ⟨a1, a2, a3, a4, ?_, ?_⟩ 
  · rw [a1, a2]; norm_num
  · rw [a3, a4]; norm_num

end AsymCapLaw
