import Mathlib

/-!
# Two-atom + uniform cap law (abstract)

Law of `c`: atoms of mass `p` at `3/100` and `8/100`, remaining mass `1-2p` uniform on
`[11/200 - s, 11/200 + s]`.  We do NOT build a probability measure.  `R` and `clair` are
explicit closed-form definitions (the stop-loss `E[(x-c)+]` and `E[g(c)]`); as bonus
lemmas we prove that the uniform parts are the normalised integrals
`(1/(2s)) ∫ (x-t)+ dt` and `(1/(2s)) ∫ g(t) dt` over the window.
-/

namespace TwoAtomCapLaw

/-- Stop-loss of the uniform part. -/
noncomputable def RU (s x : ℝ) : ℝ :=
  if x ≤ 11/200 - s then 0
  else if x ≤ 11/200 + s then (x - (11/200 - s))^2 / (4*s)
  else x - 11/200

/-- Stop-loss `E[(x-c)+]`, closed form. -/
noncomputable def R (p s x : ℝ) : ℝ :=
  p * max (x - 3/100) 0 + p * max (x - 8/100) 0 + (1 - 2*p) * RU s x

/-- Integral form of the uniform stop-loss. -/
noncomputable def RUint (s x : ℝ) : ℝ :=
  (1/(2*s)) * ∫ t in (11/200 - s)..(11/200 + s), max (x - t) 0

noncomputable def Rint (p s x : ℝ) : ℝ :=
  p * max (x - 3/100) 0 + p * max (x - 8/100) 0 + (1 - 2*p) * RUint s x

/-- The concave test function. -/
noncomputable def G (E0 A d x : ℝ) : ℝ := E0 - A / (d + x)

/-- Mean of the uniform part of `G(c)`, closed form. -/
noncomputable def GU (E0 A d s : ℝ) : ℝ :=
  E0 - A * ((1/(2*s)) * Real.log ((d + 11/200 + s) / (d + 11/200 - s)))

/-- `E[g(c)]`, closed form. -/
noncomputable def clair (E0 A d p s : ℝ) : ℝ :=
  p * G E0 A d (3/100) + p * G E0 A d (8/100) + (1 - 2*p) * GU E0 A d s

/-- Integral form of the uniform mean. -/
noncomputable def GUint (E0 A d s : ℝ) : ℝ :=
  (1/(2*s)) * ∫ t in (11/200 - s)..(11/200 + s), G E0 A d t

/-! ### Basic facts on RU -/

lemma RU_nonneg {s : ℝ} (hs : 0 < s) (x : ℝ) : 0 ≤ RU s x := by
  unfold RU
  split_ifs with h1 h2
  · exact le_refl _
  · positivity
  · push Not at h1 h2; linarith

lemma R_nonneg {p s : ℝ} (hp0 : 0 ≤ p) (hp : p < 1/2) (hs : 0 < s) (x : ℝ) : 0 ≤ R p s x := by
  unfold R
  have := RU_nonneg hs x
  have h1 : 0 ≤ max (x - 3/100) 0 := le_max_right _ _
  have h2 : 0 ≤ max (x - 8/100) 0 := le_max_right _ _
  have : 0 ≤ (1 - 2*p) * RU s x := mul_nonneg (by linarith) this
  have := mul_nonneg hp0 h1
  have := mul_nonneg hp0 h2
  linarith

/-- Key inequality: two atoms dominate twice the uniform stop-loss (convex order). -/
lemma atoms_ge_RU {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1/40) (x : ℝ) :
    2 * RU s x ≤ max (x - 3/100) 0 + max (x - 8/100) 0 := by
  have h1 : 0 ≤ max (x - 3/100) 0 := le_max_right _ _
  have h2 : 0 ≤ max (x - 8/100) 0 := le_max_right _ _
  have h1' : x - 3/100 ≤ max (x - 3/100) 0 := le_max_left _ _
  have h2' : x - 8/100 ≤ max (x - 8/100) 0 := le_max_left _ _
  unfold RU
  split_ifs with ha hb
  · linarith
  · push Not at ha
    have hx3 : max (x - 3/100) 0 = x - 3/100 := max_eq_left (by linarith)
    have hx8 : max (x - 8/100) 0 = 0 := max_eq_right (by linarith)
    rw [hx3, hx8]
    have hu : 0 < x - (11/200 - s) := by linarith
    have : 2 * ((x - (11/200 - s))^2 / (4*s)) = (x - (11/200 - s))^2 / (2*s) := by
      field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  · push Not at hb
    linarith

lemma R_mono_p {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1/40) (x : ℝ) {p q : ℝ} (hpq : p ≤ q) :
    R p s x ≤ R q s x := by
  have h := atoms_ge_RU hs hs1 x
  unfold R
  nlinarith

lemma RU_mono_s {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (x : ℝ) : RU s x ≤ RU t x := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have above : x - 11/200 ≤ (x - (11/200 - t))^2 / (4*t) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - 11/200 - t)]
  have hnn := RU_nonneg ht x
  unfold RU at hnn ⊢
  by_cases h1 : x ≤ 11/200 - s
  · rw [if_pos h1]; exact hnn
  · rw [if_neg h1]
    by_cases h2 : x ≤ 11/200 + s
    · rw [if_pos h2]
      have h3 : ¬ x ≤ 11/200 - t := by push Not at h1 ⊢; linarith
      have h4 : x ≤ 11/200 + t := by linarith
      rw [if_neg h3, if_pos h4]
      push Not at h1
      -- u = x - (11/200 - s) in (0, 2s], v = u + (t - s)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hu : x - (11/200 - s) ≤ 2*s := by linarith
      have hd : 0 ≤ t - s := by linarith
      have hu0 : 0 < x - (11/200 - s) := by linarith
      nlinarith [mul_nonneg hd (mul_nonneg hu0.le (sub_nonneg.2 hu)), mul_nonneg hs.le (mul_nonneg hd hd),
        mul_nonneg hd (mul_nonneg hs.le hd)]
    · rw [if_neg h2]
      push Not at h2
      by_cases h3 : x ≤ 11/200 - t
      · linarith
      · rw [if_neg h3]
        by_cases h4 : x ≤ 11/200 + t
        · rw [if_pos h4]; exact above
        · rw [if_neg h4]

lemma R_mono_s {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1/2) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (x : ℝ) :
    R p s x ≤ R p t x := by
  have := RU_mono_s hs hst x
  unfold R
  nlinarith

/-! ### Clause (1): integral form agrees with closed form -/

lemma integral_sub_id (a b x : ℝ) :
    ∫ t in a..b, (x - t) = (b - a) * x - (b^2 - a^2) / 2 := by
  rw [intervalIntegral.integral_sub (by simp) (by simp)]
  simp

lemma RUint_eq {s : ℝ} (hs : 0 < s) (x : ℝ) : RUint s x = RU s x := by
  unfold RUint RU
  have hlh : (11/200 - s) ≤ 11/200 + s := by linarith
  by_cases h1 : x ≤ 11/200 - s
  · rw [if_pos h1]
    have : ∫ t in (11/200 - s)..(11/200 + s), max (x - t) 0 = ∫ t in (11/200 - s)..(11/200 + s), (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hlh] at ht
      simp only
      exact max_eq_right (by linarith [ht.1])
    rw [this]; simp
  · rw [if_neg h1]
    push Not at h1
    by_cases h2 : x ≤ 11/200 + s
    · rw [if_pos h2]
      have hi1 : IntervalIntegrable (fun t : ℝ => max (x - t) 0) MeasureTheory.volume (11/200 - s) x :=
        (by fun_prop : Continuous fun t : ℝ => max (x - t) 0).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t : ℝ => max (x - t) 0) MeasureTheory.volume x (11/200 + s) :=
        (by fun_prop : Continuous fun t : ℝ => max (x - t) 0).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have e1 : ∫ t in (11/200 - s)..x, max (x - t) 0 = ∫ t in (11/200 - s)..x, (x - t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le h1.le] at ht
        simp only
        exact max_eq_left (by linarith [ht.2])
      have e2 : ∫ t in x..(11/200 + s), max (x - t) 0 = ∫ t in x..(11/200 + s), (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le h2] at ht
        simp only
        exact max_eq_right (by linarith [ht.1])
      rw [e1, e2, integral_sub_id]
      simp
      field_simp
      ring
    · rw [if_neg h2]
      push Not at h2
      have : ∫ t in (11/200 - s)..(11/200 + s), max (x - t) 0 = ∫ t in (11/200 - s)..(11/200 + s), (x - t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hlh] at ht
        simp only
        exact max_eq_left (by linarith [ht.2])
      rw [this, integral_sub_id]
      field_simp
      ring

/-- Clause (1): the integral form (expectation over the window) equals the closed form. -/
theorem Rint_eq_R {p s : ℝ} (hs : 0 < s) (x : ℝ) : Rint p s x = R p s x := by
  unfold Rint R
  rw [RUint_eq hs]

/-! ### Clause (3): concave g -/

/-- `H s = (1/2s) log((a+s)/(a-s))` is the average of `1/t` over `[a-s, a+s]`. -/
noncomputable def H (a s : ℝ) : ℝ := (1/(2*s)) * Real.log ((a + s) / (a - s))

lemma H_hasSum {a s : ℝ} (hs : 0 < s) (hsa : s < a) :
    HasSum (fun k : ℕ => (1 / (2*(k:ℝ)+1)) * (s^(2*k) / a^(2*k+1))) (H a s) := by
  have ha : 0 < a := by linarith
  have hx : |s / a| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one ha]; exact hsa
  have h := Real.hasSum_log_sub_log_of_abs_lt_one hx
  have hlog : Real.log (1 + s/a) - Real.log (1 - s/a) = Real.log ((a + s) / (a - s)) := by
    have e1 : 1 + s/a = (a+s)/a := by field_simp
    have e2 : 1 - s/a = (a-s)/a := by field_simp
    have h1 : 0 < a + s := by linarith
    have h2 : 0 < a - s := by linarith
    rw [e1, e2, ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hlog] at h
  have h' := h.mul_left (1/(2*s))
  unfold H
  convert h' using 1
  funext k
  have : s ≠ 0 := hs.ne'
  have : a ≠ 0 := ha.ne'
  have : (2*(k:ℝ)+1) ≠ 0 := by positivity
  rw [pow_succ, pow_mul, pow_mul, div_pow]
  field_simp
  ring

lemma H_le_geom {a s : ℝ} (hs : 0 < s) (hsa : s < a) : H a s ≤ a / (a^2 - s^2) := by
  have ha : 0 < a := by linarith
  have hr : (s/a)^2 < 1 := by
    have : s / a < 1 := (div_lt_one ha).2 hsa
    have h0 : 0 ≤ s / a := by positivity
    nlinarith
  have hg := (hasSum_geometric_of_lt_one (by positivity) hr).mul_left (1/a)
  have hsum := H_hasSum hs hsa
  have hle : H a s ≤ (1/a) * (1 - (s/a)^2)⁻¹ := by
    refine hasSum_le (fun k => ?_) hsum hg
    have hk : (1:ℝ) ≤ 2*(k:ℝ)+1 := by
      have : (0:ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    have e : s^(2*k) / a^(2*k+1) = (1/a) * (s/a)^(2*k) := by
      rw [div_pow, pow_succ]; field_simp
    rw [e, pow_mul]
    have hp : 0 ≤ (1/a) * ((s/a)^2)^k := by positivity
    calc (1 / (2*(k:ℝ)+1)) * ((1/a) * ((s/a)^2)^k) ≤ 1 * ((1/a) * ((s/a)^2)^k) := by
          apply mul_le_mul_of_nonneg_right _ hp
          rw [div_le_one (by linarith)]; exact hk
      _ = _ := one_mul _
  refine hle.trans (le_of_eq ?_)
  have h1 : (1 - (s/a)^2) = (a^2 - s^2) / a^2 := by field_simp
  rw [h1, inv_div]
  field_simp

lemma H_mono {a s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hta : t < a) : H a s ≤ H a t := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have ha : 0 < a := by linarith
  refine hasSum_le (fun k => ?_) (H_hasSum hs (lt_of_le_of_lt hst hta)) (H_hasSum ht hta)
  have hk : (0:ℝ) < 2*(k:ℝ)+1 := by positivity
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ hs.le hst _

lemma GU_eq {E0 A d s : ℝ} : GU E0 A d s = E0 - A * H (d + 11/200) s := by
  unfold GU H
  rfl

lemma clair_eq {E0 A d p s : ℝ} :
    clair E0 A d p s = E0 - A * (p * (1/(d + 3/100) + 1/(d + 8/100)) + (1 - 2*p) * H (d + 11/200) s) := by
  unfold clair G
  rw [GU_eq]
  ring

/-- Clause (3), in `p`: `clair` is nonincreasing in `p`. -/
theorem clair_anti_p {E0 A d s : ℝ} (hA : 0 < A) (hd : 0 < d + 3/100)
    (hs : 0 < s) (hs1 : s ≤ 1/40) {p q : ℝ} (hpq : p ≤ q) :
    clair E0 A d q s ≤ clair E0 A d p s := by
  rw [clair_eq, clair_eq]
  set a := d + 11/200 with ha
  have hsa : s < a := by rw [ha]; linarith
  have hH := H_le_geom hs hsa
  have hge : a / (a^2 - s^2) ≤ a / (a^2 - (1/40)^2) := by
    have h1 : 0 < a^2 - (1/40)^2 := by nlinarith
    apply div_le_div_of_nonneg_left (by linarith) h1
    nlinarith
  have hK : a / (a^2 - (1/40)^2) = (1/(d + 3/100) + 1/(d + 8/100)) / 2 := by
    have e1 : a - 1/40 ≠ 0 := by rw [ha]; intro h; linarith
    have e2 : a + 1/40 ≠ 0 := by rw [ha]; intro h; linarith
    have e3 : d + 3/100 = a - 1/40 := by rw [ha]; ring
    have e4 : d + 8/100 = a + 1/40 := by rw [ha]; ring
    rw [e3, e4]
    have : a^2 - (1/40)^2 = (a - 1/40) * (a + 1/40) := by ring
    rw [this]
    have key : ∀ b c : ℝ, b ≠ 0 → c ≠ 0 → ((b + c)/2) / (b*c) = (1/b + 1/c) / 2 := by
      intro b c hb hc
      field_simp
      ring
    have k := key (a - 1/40) (a + 1/40) e1 e2
    rw [show ((a - 1/40) + (a + 1/40))/2 = a by ring] at k
    exact k
  have hK2 : 2 * H a s ≤ 1/(d + 3/100) + 1/(d + 8/100) := by
    linarith
  have : A * (q * (1/(d + 3/100) + 1/(d + 8/100)) + (1 - 2*q) * H a s)
      - A * (p * (1/(d + 3/100) + 1/(d + 8/100)) + (1 - 2*p) * H a s)
      = A * ((q - p) * ((1/(d + 3/100) + 1/(d + 8/100)) - 2 * H a s)) := by ring
  nlinarith [mul_nonneg hA.le (mul_nonneg (sub_nonneg.2 hpq) (sub_nonneg.2 hK2))]

/-- Clause (3), in `s`: `clair` is nonincreasing in `s`. -/
theorem clair_anti_s {E0 A d p : ℝ} (hA : 0 < A) (hd : 0 < d + 3/100)
    (hp0 : 0 ≤ p) (hp : p < 1/2) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht1 : t ≤ 1/40) :
    clair E0 A d p t ≤ clair E0 A d p s := by
  rw [clair_eq, clair_eq]
  have hta : t < d + 11/200 := by linarith
  have := H_mono (a := d + 11/200) hs hst hta
  have h2 : 0 ≤ 1 - 2*p := by linarith
  nlinarith [mul_nonneg hA.le (mul_nonneg h2 (sub_nonneg.2 this))]

/-- Bonus: the closed form `GU` is the normalised integral of `G` over the window. -/
theorem GUint_eq {E0 A d s : ℝ} (hs : 0 < s) (hd : 0 < d + 11/200 - s) :
    GUint E0 A d s = GU E0 A d s := by
  unfold GUint GU G
  have hlh : (11/200 - s) ≤ 11/200 + s := by linarith
  have hpos : ∀ t ∈ Set.uIcc (11/200 - s) (11/200 + s), 0 < d + t := by
    intro t ht
    rw [Set.uIcc_of_le hlh] at ht
    linarith [ht.1]
  have hint : IntervalIntegrable (fun t : ℝ => A / (d + t)) MeasureTheory.volume (11/200 - s) (11/200 + s) := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have := hpos t ht
    exact (continuousAt_const.div (continuousAt_const.add continuousAt_id) this.ne').continuousWithinAt
  rw [intervalIntegral.integral_sub (by simp) hint]
  have e : ∫ t in (11/200 - s)..(11/200 + s), A / (d + t) = A * Real.log ((d + 11/200 + s) / (d + 11/200 - s)) := by
    have : (fun t : ℝ => A / (d + t)) = fun t => A * (1 / (d + t)) := by funext t; ring
    rw [this, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_add_left (fun t : ℝ => 1 / t) d]
    rw [integral_one_div_of_pos (by linarith) (by linarith)]
    congr 2 <;> ring
  rw [e]
  simp
  field_simp
  ring

/-! ### Clause (4): pin at 3/100 -/

lemma RU_zero_of_le {s : ℝ} (hs1 : s ≤ 1/40) {x : ℝ} (hx : x ≤ 3/100) : RU s x = 0 := by
  unfold RU
  rw [if_pos (by linarith)]

lemma R_zero_of_le {p s : ℝ} (hs1 : s ≤ 1/40) {x : ℝ} (hx : x ≤ 3/100) : R p s x = 0 := by
  unfold R
  rw [RU_zero_of_le hs1 hx, max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

lemma R_ge_slope {p s : ℝ} (hp0 : 0 ≤ p) (hp : p < 1/2) (hs : 0 < s) {x : ℝ} (hx : 3/100 ≤ x) :
    p * (x - 3/100) ≤ R p s x := by
  unfold R
  have h1 : max (x - 3/100) 0 = x - 3/100 := max_eq_left (by linarith)
  have h2 : 0 ≤ max (x - 8/100) 0 := le_max_right _ _
  have h3 := RU_nonneg hs x
  rw [h1]
  have := mul_nonneg hp0 h2
  have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 2*p) h3
  linarith

lemma G_deriv (E0 A d x : ℝ) (hx : d + x ≠ 0) :
    HasDerivAt (G E0 A d) (A / (d + x)^2) x := by
  have h1 : HasDerivAt (fun y : ℝ => d + y) 1 x := by simpa using (hasDerivAt_id x).const_add d
  have h2 := h1.inv hx
  have h3 := (h2.const_mul A).const_sub E0
  have h4 : HasDerivAt (fun y : ℝ => E0 - A * (d + y)⁻¹) (A / (d + x)^2) x :=
    h3.congr_deriv (by first | (field_simp; ring) | field_simp)
  have hfun : G E0 A d = fun y : ℝ => E0 - A * (d + y)⁻¹ := by
    funext y; simp [G, div_eq_mul_inv]
  rw [hfun]; exact h4

/-- Right derivative of `R` at `3/100` equals `p`, independent of `s`. -/
theorem R_rightDeriv {p s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1/40) :
    HasDerivWithinAt (R p s) p (Set.Ici (3/100)) (3/100) := by
  have hbase : HasDerivAt (fun x : ℝ => p * (x - 3/100)) p (3/100) := by
    have := ((hasDerivAt_id (3/100 : ℝ)).sub_const (3/100)).const_mul p
    exact this.congr_deriv (by simp)
  have hR0 : R p s (3/100) = p * ((3/100 : ℝ) - 3/100) := by
    rw [R_zero_of_le hs1 le_rfl]; ring
  rcases lt_or_eq_of_le hs1 with hlt | heq
  · have hev : (fun x : ℝ => p * (x - 3/100)) =ᶠ[nhdsWithin (3/100) (Set.Ici (3/100))] R p s := by
      have hmem : Set.Ico (3/100 : ℝ) (11/200 - s) ∈ nhdsWithin (3/100 : ℝ) (Set.Ici (3/100)) :=
        Ico_mem_nhdsGE (by linarith)
      filter_upwards [hmem] with x hx
      have hx1 := hx.1
      have hx2 := hx.2
      show p * (x - 3/100) = R p s x
      unfold R RU
      rw [if_pos hx2.le, max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    exact (hbase.hasDerivWithinAt (s := Set.Ici (3/100))).congr_of_eventuallyEq hev.symm hR0
  · have hlo : (11/200 : ℝ) - s = 3/100 := by rw [heq]; norm_num
    have hhi : (11/200 : ℝ) + s = 8/100 := by rw [heq]; norm_num
    have hq : HasDerivAt (fun x : ℝ => (x - 3/100)^2 / (4*s)) 0 (3/100) := by
      have := (((hasDerivAt_id (3/100 : ℝ)).sub_const (3/100)).pow 2).div_const (4*s)
      exact this.congr_deriv (by simp)
    have hF : HasDerivAt (fun x : ℝ => p * (x - 3/100) + (1 - 2*p) * ((x - 3/100)^2 / (4*s))) p (3/100) :=
      (hbase.add (hq.const_mul (1 - 2*p))).congr_deriv (by ring)
    have hev : (fun x : ℝ => p * (x - 3/100) + (1 - 2*p) * ((x - 3/100)^2 / (4*s)))
        =ᶠ[nhdsWithin (3/100) (Set.Ici (3/100))] R p s := by
      have hmem : Set.Ico (3/100 : ℝ) (8/100) ∈ nhdsWithin (3/100 : ℝ) (Set.Ici (3/100)) :=
        Ico_mem_nhdsGE (by norm_num)
      filter_upwards [hmem] with x hx
      have hx1 := hx.1
      have hx2 := hx.2
      show p * (x - 3/100) + (1 - 2*p) * ((x - 3/100)^2 / (4*s)) = R p s x
      unfold R RU
      rw [hlo, hhi, max_eq_left (by linarith), max_eq_right (by linarith)]
      by_cases hx3 : x ≤ 3/100
      · have : x = 3/100 := le_antisymm hx3 hx1
        subst this
        simp
      · rw [if_neg hx3, if_pos hx2.le]
        ring
    have hR0' : R p s (3/100) = p * ((3/100 : ℝ) - 3/100) + (1 - 2*p) * (((3/100 : ℝ) - 3/100)^2 / (4*s)) := by
      rw [R_zero_of_le hs1 le_rfl]; ring
    exact (hF.hasDerivWithinAt (s := Set.Ici (3/100))).congr_of_eventuallyEq hev.symm hR0'

lemma tangent_inv {y y0 : ℝ} (hy : 0 < y) (hy0 : 0 < y0) : 1/y0 - 1/y ≤ (y - y0) / y0^2 := by
  have : (y - y0) / y0^2 - (1/y0 - 1/y) = (y - y0)^2 / (y * y0^2) := by
    field_simp
    first | ring | skip
  have h : 0 ≤ (y - y0)^2 / (y * y0^2) := by positivity
  linarith

/-- Clause (4): if `g'(3/100) ≤ w p` then `x = 3/100` maximises `g x - w R x` over `x ≥ 0`.
Here `g'(3/100) = A/(d+3/100)^2`, and `d > 0` makes `d + x > 0` on the domain `x ≥ 0`. -/
theorem pin_maximizer {E0 A d p s w : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hp0 : 0 ≤ p) (hp : p < 1/2) (hs : 0 < s) (hs1 : s ≤ 1/40) (hw : 0 < w)
    (hslope : A / (d + 3/100)^2 ≤ w * p) {x : ℝ} (hx : 0 ≤ x) :
    G E0 A d x - w * R p s x ≤ G E0 A d (3/100) - w * R p s (3/100) := by
  rw [R_zero_of_le hs1 le_rfl (p := p)]
  by_cases h : x ≤ 3/100
  · rw [R_zero_of_le hs1 h (p := p)]
    unfold G
    have : A / (d + 3/100) ≤ A / (d + x) :=
      div_le_div_of_nonneg_left hA.le (by linarith) (by linarith)
    linarith
  · push Not at h
    have hRx := R_ge_slope hp0 hp hs h.le
    have ht := tangent_inv (y := d + x) (y0 := d + 3/100) (by linarith) (by linarith)
    have hxy : (d + x) - (d + 3/100) = x - 3/100 := by ring
    rw [hxy] at ht
    have h1 : A * (1/(d + 3/100) - 1/(d + x)) ≤ A * ((x - 3/100) / (d + 3/100)^2) :=
      mul_le_mul_of_nonneg_left ht hA.le
    have h2 : A * ((x - 3/100) / (d + 3/100)^2) = (A / (d + 3/100)^2) * (x - 3/100) := by ring
    have h3 : (A / (d + 3/100)^2) * (x - 3/100) ≤ (w * p) * (x - 3/100) :=
      mul_le_mul_of_nonneg_right hslope (by linarith)
    have h4 : w * (p * (x - 3/100)) ≤ w * R p s x := mul_le_mul_of_nonneg_left hRx hw.le
    unfold G
    have e1 : A / (d + 3/100) = A * (1/(d + 3/100)) := by ring
    have e2 : A / (d + x) = A * (1/(d + x)) := by ring
    rw [e1, e2]
    nlinarith

end TwoAtomCapLaw
