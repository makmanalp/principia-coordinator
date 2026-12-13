import Collatz.Ledger.ShortcutStationaryDirichlet

/-! # A finite outward-flux criterion for the stationary Dirichlet contrast -/

namespace CollatzConjecture

open Filter Finset
open scoped Topology

/-- The signed residue reward at a single label. -/
noncomputable def shortcutDualReward (s : ℝ) (n : ℕ) : ℝ :=
  ((if n % 3 = 2 then 1 else 0) - 1 / 3) / (n : ℝ)^s

/-- The even parent is always present. An odd parent exists exactly in residue two. -/
noncomputable def shortcutDualAdjoint (φ : ℕ → ℝ) (y : ℕ) : ℝ :=
  φ (2 * y) + if y % 3 = 2 then
    shortcutSurvival 1 ((2 * y - 1) / 3) * φ ((2 * y - 1) / 3) else 0

/-- The weighted sources of edges that leave the height cutoff. -/
noncomputable def shortcutDualOutwardFlux (p φ : ℕ → ℝ) (R : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 R).filter (fun n => R < shortcutStep n), p n * φ n

/-- The weighted parents above the cutoff whose edge enters it. -/
noncomputable def shortcutDualInwardFlux (p φ : ℕ → ℝ) (R : ℕ) : ℝ :=
  ∑ n ∈ (Ioc R (2 * R)).filter (fun n => shortcutStep n ≤ R), p n * φ n

theorem shortcutStep_eq_iff_dual_parents {n y : ℕ} :
    shortcutStep n = y ↔ n = 2 * y ∨ (y % 3 = 2 ∧ n = (2 * y - 1) / 3) := by
  constructor
  · intro h
    by_cases he : Even n
    · have hn := Nat.even_iff.mp he
      rw [shortcutStep, ite_eq_left he] at h
      exact Or.inl (by omega)
    · have hn := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he)
      rw [shortcutStep, ite_eq_right he] at h
      exact Or.inr ⟨by omega, by omega⟩
  · rintro (rfl | ⟨hy, rfl⟩)
    · have he : Even (2 * y) := Nat.even_iff.mpr (by omega)
      rw [shortcutStep, ite_eq_left he]
      omega
    · have ho : Odd ((2 * y - 1) / 3) := Nat.odd_iff.mpr (by omega)
      rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
      omega

private theorem shortcutDualAdjoint_eq_fiber (φ : ℕ → ℝ) {R y : ℕ} (hy : y ∈ Icc 1 R) :
    shortcutDualAdjoint φ y =
      ∑ n ∈ (Icc 1 (2 * R)).filter (fun n => shortcutStep n = y), shortcutSurvival 1 n * φ n := by
  obtain ⟨hy1, hyR⟩ := mem_Icc.mp hy
  have he : Even (2 * y) := Nat.even_iff.mpr (by omega)
  have hsurv : shortcutSurvival 1 (2 * y) = 1 := by
    simp [shortcutSurvival, shortcutPrefixCorrection, shortcutLogCorrection, he]
  by_cases hmod : y % 3 = 2
  · let u := (2 * y - 1) / 3
    have hune : 2 * y ≠ u := by dsimp [u]; omega
    have heq : (Icc 1 (2 * R)).filter (fun n => shortcutStep n = y) = {2 * y, u} := by
      ext n
      simp only [mem_filter, mem_Icc, mem_insert, mem_singleton, shortcutStep_eq_iff_dual_parents, hmod,
        true_and]
      dsimp [u]
      omega
    rw [heq, sum_insert (by simpa using hune), sum_singleton, hsurv, one_mul]
    simp only [shortcutDualAdjoint, hmod, ite_true, u]
  · have heq : (Icc 1 (2 * R)).filter (fun n => shortcutStep n = y) = {2 * y} := by
      ext n
      simp only [mem_filter, mem_Icc, mem_singleton, shortcutStep_eq_iff_dual_parents, hmod, false_and,
        or_false]
      omega
    rw [heq, sum_singleton, hsurv, one_mul]
    simp only [shortcutDualAdjoint, hmod, ite_false, add_zero]

/-- Reindex the adjoint pairing exactly on the physical parents of targets
through `R`. All positive parents of these targets are at most `2*R`. -/
theorem shortcutDualAdjoint_pairing_Icc (p φ : ℕ → ℝ) (R : ℕ) :
    (∑ y ∈ Icc 1 R, p y * shortcutDualAdjoint φ y) =
      ∑ n ∈ (Icc 1 (2 * R)).filter (fun n => shortcutStep n ≤ R),
        p (shortcutStep n) * (shortcutSurvival 1 n * φ n) := by
  have hmap (n : ℕ) (hn : n ∈ (Icc 1 (2 * R)).filter (fun n => shortcutStep n ≤ R)) :
      shortcutStep n ∈ Icc 1 R := by
    obtain ⟨hnI, htop⟩ := mem_filter.mp hn
    have hn1 := (mem_Icc.mp hnI).1
    have hpos : 1 ≤ shortcutStep n := by
      by_cases he : Even n
      · have hn := Nat.even_iff.mp he
        rw [shortcutStep, ite_eq_left he]
        omega
      · rw [shortcutStep, ite_eq_right he]
        omega
    exact mem_Icc.mpr ⟨hpos, htop⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro y hy
  rw [shortcutDualAdjoint_eq_fiber φ hy, mul_sum]
  have hfiber : ((Icc 1 (2 * R)).filter (fun n => shortcutStep n ≤ R)).filter
      (fun n => shortcutStep n = y) = (Icc 1 (2 * R)).filter (fun n => shortcutStep n = y) := by
    ext n
    simp only [mem_filter]
    have hyR := (mem_Icc.mp hy).2
    constructor
    · rintro ⟨⟨hn, _⟩, he⟩
      exact ⟨hn, he⟩
    · rintro ⟨hn, he⟩
      exact ⟨⟨hn, by simpa only [he] using hyR⟩, he⟩
  rw [hfiber]
  apply sum_congr rfl
  intro n hn
  rw [(mem_filter.mp hn).2]

/-- Under stationarity, the interior edges cancel and the finite pairing
equals the signed net boundary. -/
theorem shortcutDualAdjoint_boundary {p φ : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) (R : ℕ) :
    (∑ n ∈ Icc 1 R, p n * (φ n - shortcutDualAdjoint φ n)) =
      shortcutDualOutwardFlux p φ R - shortcutDualInwardFlux p φ R := by
  have hpartition := sum_filter_add_sum_filter_not (Icc 1 R) (fun n => shortcutStep n ≤ R)
    (fun n => p n * φ n)
  simp only [not_le] at hpartition
  change (∑ n ∈ (Icc 1 R).filter (fun n => shortcutStep n ≤ R), p n * φ n) +
    shortcutDualOutwardFlux p φ R = ∑ n ∈ Icc 1 R, p n * φ n at hpartition
  have hreindex : (∑ n ∈ Icc 1 R, p n * shortcutDualAdjoint φ n) =
      ∑ n ∈ (Icc 1 (2 * R)).filter (fun n => shortcutStep n ≤ R), p n * φ n := by
    rw [shortcutDualAdjoint_pairing_Icc]
    apply sum_congr rfl
    intro n _
    rw [hp n]
    ring
  have hunion : Icc 1 (2 * R) = Icc 1 R ∪ Ioc R (2 * R) := by
    ext n
    simp only [mem_Icc, mem_Ioc, mem_union]
    omega
  have hd : Disjoint (Icc 1 R) (Ioc R (2 * R)) := by
    refine disjoint_left.mpr ?_
    simp only [mem_Icc, mem_Ioc]
    omega
  have hparents : (∑ n ∈ (Icc 1 (2 * R)).filter (fun n => shortcutStep n ≤ R), p n * φ n) =
      (∑ n ∈ (Icc 1 R).filter (fun n => shortcutStep n ≤ R), p n * φ n) +
        shortcutDualInwardFlux p φ R := by
    unfold shortcutDualInwardFlux
    rw [sum_filter, hunion, sum_union hd, ← sum_filter, ← sum_filter]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, hreindex, hparents, ← hpartition]
  ring

/-- The dual inequality is needed only at labels with positive stationary weight. -/
theorem shortcutDualReward_sum_le_netFlux {p φ : ℕ → ℝ} {s : ℝ}
    (hnonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hdual : ∀ n, 0 < n → 0 < p n → shortcutDualReward s n ≤ φ n - shortcutDualAdjoint φ n)
    (R : ℕ) :
    (∑ n ∈ Icc 1 R, p n * shortcutDualReward s n) ≤
      shortcutDualOutwardFlux p φ R - shortcutDualInwardFlux p φ R := by
  rw [← shortcutDualAdjoint_boundary hp]
  apply sum_le_sum
  intro n hn
  by_cases hz : p n = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left
      (hdual n (mem_Icc.mp hn).1 (lt_of_le_of_ne (hnonneg n) (Ne.symm hz))) (hnonneg n)

theorem shortcutDualReward_sum_le_outwardFlux {p φ : ℕ → ℝ} {s : ℝ}
    (hnonneg : ∀ n, 0 ≤ p n) (hφ : ∀ n, 0 ≤ φ n)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hdual : ∀ n, 0 < n → 0 < p n → shortcutDualReward s n ≤ φ n - shortcutDualAdjoint φ n)
    (R : ℕ) :
    (∑ n ∈ Icc 1 R, p n * shortcutDualReward s n) ≤ shortcutDualOutwardFlux p φ R :=
  (shortcutDualReward_sum_le_netFlux hnonneg hp hdual R).trans
    (sub_le_self _ (sum_nonneg fun n _ => mul_nonneg (hnonneg n) (hφ n)))

/-- Every inward edge is the halving of a doubled label in the final half of the cutoff. -/
theorem shortcutDualInwardFlux_eq_even_shell (p φ : ℕ → ℝ) (R : ℕ) :
    shortcutDualInwardFlux p φ R = ∑ y ∈ Ioc (R / 2) R, p (2 * y) * φ (2 * y) := by
  unfold shortcutDualInwardFlux
  symm
  apply sum_bij (fun y _ => 2 * y)
  · intro y hy
    have ht : shortcutStep (2 * y) = y := shortcutStep_eq_iff_dual_parents.mpr (Or.inl rfl)
    simp only [mem_Ioc, mem_filter, ht] at hy ⊢
    omega
  · intro y _ z _ he
    omega
  · intro n hn
    obtain ⟨hnI, ht⟩ := mem_filter.mp hn
    obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hnI
    have he : Even n := by
      by_contra h
      rw [shortcutStep, ite_eq_right h] at ht
      omega
    have hj := Nat.even_iff.mp he
    exact ⟨n / 2, mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

/-- Outward edges originate at odd labels in the final half of the cutoff. -/
theorem shortcutDualOutwardFlux_eq_odd_shell (p φ : ℕ → ℝ) {R : ℕ} (hR : 2 ≤ R) :
    shortcutDualOutwardFlux p φ R =
      ∑ n ∈ (Ioc (R / 2) R).filter (fun n => Odd n ∧ R < shortcutStep n), p n * φ n := by
  unfold shortcutDualOutwardFlux
  apply sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [mem_filter, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨hn1, hnR⟩, hout⟩
    have he : ¬ Even n := by
      intro he
      rw [shortcutStep, ite_eq_left he] at hout
      omega
    have hh : R / 2 < n := by
      rw [shortcutStep, ite_eq_right he] at hout
      omega
    exact ⟨⟨hh, hnR⟩, Nat.not_even_iff_odd.mp he, hout⟩
  · rintro ⟨⟨hnlow, hnR⟩, _, hout⟩
    exact ⟨⟨by omega, hnR⟩, hout⟩

private theorem sum_residue_two_eq_range (f : ℕ → ℝ) (R : ℕ) :
    (∑ n ∈ (Icc 1 R).filter (fun n => n % 3 = 2), f n) =
      ∑ k ∈ range ((R + 1) / 3), f (3 * k + 2) := by
  symm
  apply sum_bij (fun k _ => 3 * k + 2)
  · intro k hk
    simp only [mem_range, mem_filter, mem_Icc] at hk ⊢
    omega
  · intro k _ l _ heq
    omega
  · intro y hy
    simp only [mem_range, mem_filter, mem_Icc] at hy ⊢
    exact ⟨y / 3, by omega, by omega⟩
  · intro _ _
    rfl

/-- The finite signed rewards converge to the stationary Dirichlet contrast. -/
theorem tendsto_shortcutDualReward_sum {p : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s) :
    Tendsto (fun R : ℕ => ∑ n ∈ Icc 1 R, p n * shortcutDualReward s n)
      atTop (𝓝 (stationaryDirichletContrast p s)) := by
  let f := stationaryDirichletTerm p s
  have hf : Summable f := by
    apply Summable.of_nonneg_of_le _ _ (Real.summable_one_div_nat_rpow.mpr hs)
    · intro n
      exact div_nonneg (hbound n).1 (by positivity)
    · intro n
      exact div_le_div_of_nonneg_right (hbound n).2 (by positivity)
  have hprog : Summable (fun k : ℕ => f (3 * k + 2)) := hf.comp_injective (by
    intro k l he
    change 3 * k + 2 = 3 * l + 2 at he
    omega)
  have hzero : f 0 = 0 := by
    simp [f, stationaryDirichletTerm, Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hs))]
  have hwhole (R : ℕ) : (∑ n ∈ Icc 1 R, f n) = ∑ n ∈ range (R + 1), f n := by
    have hsets : range (R + 1) = insert 0 (Icc 1 R) := by
      ext n
      simp only [mem_range, mem_insert, mem_Icc]
      omega
    rw [hsets, sum_insert (by simp), hzero, zero_add]
  have hterm (n : ℕ) : p n * shortcutDualReward s n =
      (if n % 3 = 2 then f n else 0) - (1 / 3 : ℝ) * f n := by
    by_cases h : n % 3 = 2 <;> simp [shortcutDualReward, f, stationaryDirichletTerm, h] <;> ring
  have hfinite (R : ℕ) : (∑ n ∈ Icc 1 R, p n * shortcutDualReward s n) =
      (∑ k ∈ range ((R + 1) / 3), f (3 * k + 2)) -
        (1 / 3 : ℝ) * ∑ n ∈ range (R + 1), f n := by
    simp_rw [hterm]
    rw [sum_sub_distrib, ← sum_filter, sum_residue_two_eq_range, ← mul_sum, hwhole]
  have h3 : Tendsto (fun R : ℕ => (R + 1) / 3) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop (3 * N)] with R hR
    omega
  simp_rw [hfinite]
  exact (hprog.hasSum.tendsto_sum_nat.comp h3).sub
    (tendsto_const_nhds.mul (hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)))

/-- Cofinal control of the signed net flux suffices for the contrast bound. -/
theorem stationaryDirichletContrast_nonpos_of_netFlux {p φ : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hdual : ∀ n, 0 < n → 0 < p n → shortcutDualReward s n ≤ φ n - shortcutDualAdjoint φ n)
    (hflux : ∀ ε : ℝ, 0 < ε → ∃ᶠ R in atTop,
      shortcutDualOutwardFlux p φ R - shortcutDualInwardFlux p φ R ≤ ε) :
    stationaryDirichletContrast p s ≤ 0 := by
  by_contra! hpos
  have hε : 0 < stationaryDirichletContrast p s / 2 := by positivity
  have hle := le_of_tendsto_of_frequently (tendsto_shortcutDualReward_sum hbound hs)
    ((hflux _ hε).mono (fun R hR => (shortcutDualReward_sum_le_netFlux
      (fun n => (hbound n).1) hp hdual R).trans hR))
  linarith

/-- A nonnegative dual potential with cofinally small outward flux forces the
stationary Dirichlet contrast to be nonpositive. -/
theorem stationaryDirichletContrast_nonpos_of_outwardFlux {p φ : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s) (hφ : ∀ n, 0 ≤ φ n)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hdual : ∀ n, 0 < n → 0 < p n → shortcutDualReward s n ≤ φ n - shortcutDualAdjoint φ n)
    (hflux : ∀ ε : ℝ, 0 < ε → ∃ᶠ R in atTop, shortcutDualOutwardFlux p φ R ≤ ε) :
    stationaryDirichletContrast p s ≤ 0 := by
  apply stationaryDirichletContrast_nonpos_of_netFlux hbound hs hp hdual
  intro ε hε
  apply (hflux ε hε).mono
  intro R hR
  have hIn : 0 ≤ shortcutDualInwardFlux p φ R := by
    apply sum_nonneg
    exact fun n _ => mul_nonneg (hbound n).1 (hφ n)
  exact (sub_le_self _ hIn).trans hR

/-- Signed dual potentials are sufficient when both cutoff directions are controlled. -/
theorem noDivergentOrbit_of_shortcut_dual_net_flux
    (hcert : ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      (∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) →
      ∃ φ : ℕ → ℝ,
        (∀ n, 0 < n → 0 < p n → shortcutDualReward (3 / 2) n ≤ φ n - shortcutDualAdjoint φ n) ∧
        (∀ ε : ℝ, 0 < ε → ∃ᶠ R in atTop,
          shortcutDualOutwardFlux p φ R - shortcutDualInwardFlux p φ R ≤ ε)) : NoDivergentOrbit := by
  apply noDivergentOrbit_iff_stationaryDirichletContrast_threeHalves_nonpos.mpr
  intro p hbound hp
  obtain ⟨φ, hdual, hflux⟩ := hcert p hbound hp
  exact stationaryDirichletContrast_nonpos_of_netFlux hbound (by norm_num) hp hdual hflux

/-- Supplying such a potential and its cofinal flux bound for stationary
profiles at exponent three halves excludes divergent Collatz orbits. -/
theorem noDivergentOrbit_of_shortcut_dual_outward_flux
    (hcert : ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      (∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) →
      ∃ φ : ℕ → ℝ, (∀ n, 0 ≤ φ n) ∧
        (∀ n, 0 < n → 0 < p n → shortcutDualReward (3 / 2) n ≤ φ n - shortcutDualAdjoint φ n) ∧
        (∀ ε : ℝ, 0 < ε → ∃ᶠ R in atTop, shortcutDualOutwardFlux p φ R ≤ ε)) : NoDivergentOrbit := by
  apply noDivergentOrbit_iff_stationaryDirichletContrast_threeHalves_nonpos.mpr
  intro p hbound hp
  obtain ⟨φ, hφ, hdual, hflux⟩ := hcert p hbound hp
  exact stationaryDirichletContrast_nonpos_of_outwardFlux hbound (by norm_num) hφ hp hdual hflux

#print axioms shortcutStep_eq_iff_dual_parents
#print axioms shortcutDualAdjoint_pairing_Icc
#print axioms shortcutDualAdjoint_boundary
#print axioms shortcutDualReward_sum_le_netFlux
#print axioms shortcutDualReward_sum_le_outwardFlux
#print axioms shortcutDualInwardFlux_eq_even_shell
#print axioms shortcutDualOutwardFlux_eq_odd_shell
#print axioms tendsto_shortcutDualReward_sum
#print axioms stationaryDirichletContrast_nonpos_of_netFlux
#print axioms stationaryDirichletContrast_nonpos_of_outwardFlux
#print axioms noDivergentOrbit_of_shortcut_dual_net_flux
#print axioms noDivergentOrbit_of_shortcut_dual_outward_flux

end CollatzConjecture
