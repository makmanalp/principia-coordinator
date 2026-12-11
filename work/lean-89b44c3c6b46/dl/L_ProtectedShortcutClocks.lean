import Collatz.Ledger.OddMergerObstruction

/-!
# Unbounded merger clocks in one residual class

Simultaneous dyadic and ternary congruences give all-odd target prefixes
and rule out smaller visitors with insufficient odd-count excess.
-/

namespace CollatzConjecture

open Function

theorem allOddShortcutPrefix_of_dvd_add_one {F n : ℕ} (h : 2 ^ F ∣ n + 1) :
    AllOddShortcutPrefix F n := by
  induction F generalizing n with
  | zero => intro f hf; omega
  | succ F ih =>
    obtain ⟨a, ha⟩ := h
    have hpair : n + 1 = 2 * (2 ^ F * a) := by rw [ha, pow_succ]; ring
    have hodd : ¬Even n := by rw [Nat.even_iff]; omega
    have hstep : 2 * (shortcutStep n + 1) = 3 * (n + 1) := by
      rw [shortcutStep, ite_eq_right hodd]
      rw [Nat.even_iff] at hodd
      omega
    have hshift : shortcutStep n + 1 = 3 * (2 ^ F * a) := by omega
    have hnext : 2 ^ F ∣ shortcutStep n + 1 := ⟨3 * a, by rw [hshift]; ring⟩
    intro f hf
    cases f with
    | zero => simpa using hodd
    | succ f =>
      rw [iterate_succ_apply]
      exact ih hnext f (by omega)

theorem le_shortcutIterate_of_allOdd {f n : ℕ} (h : AllOddShortcutPrefix f n) :
    n ≤ shortcutStep^[f] n := by
  have hp : (2 : ℕ) ^ f ≤ 3 ^ f := Nat.pow_le_pow_left (by decide) _
  have hm := Nat.mul_le_mul_right (n + 1) hp
  rw [← shortcutIterate_add_one_of_allOdd h] at hm
  have hle := Nat.le_of_mul_le_mul_left hm (by positivity : 0 < (2 : ℕ) ^ f)
  omega

/-- At every allowed target clock, a smaller visitor needs more than the specified odd excess. -/
def ShortcutClockProtected (F J n : ℕ) : Prop :=
  ∀ f ≤ F, ∀ i z : ℕ, z < n → shortcutStep^[i] z = shortcutStep^[f] n →
    f + J < shortcutOddCount i z

theorem shortcutClockProtected_of_dvd {F J n : ℕ} (hn : 0 < n)
    (h₂ : 2 ^ F ∣ n + 1) (h₃ : 3 ^ J ∣ n) : ShortcutClockProtected F J n := by
  intro f hf i z hz hmeet
  have hodd : AllOddShortcutPrefix f n :=
    allOddShortcutPrefix_of_dvd_add_one ((pow_dvd_pow 2 hf).trans h₂)
  have hlev : J ≤ multiplicity 3 n :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide : (3 : ℕ) ≠ 1) (Nat.ne_of_gt hn)).mp h₃
  exact lt_of_le_of_lt (Nat.add_le_add_left hlev _)
    (oddCount_gt_of_smaller_shortcutMerger_allOdd hn hz hodd hmeet)

theorem shortcutClockProtected_ne_of_le {F J n f i z : ℕ} (h : ShortcutClockProtected F J n)
    (hf : f ≤ F) (hi : i ≤ f + J) (hz : z < n) :
    shortcutStep^[i] z ≠ shortcutStep^[f] n := by
  intro hmeet
  have hodd := h f hf i z hz hmeet
  exact (Nat.not_lt_of_ge (le_trans (shortcutOddCount_le i z) hi)) hodd

/-- The simultaneous classes have a positive representative below their product modulus. -/
theorem exists_dyadic_ternary_class (F J : ℕ) (hF : 0 < F) :
    ∃ r : ℕ, 0 < r ∧ r < 2 ^ F * 3 ^ J ∧ 2 ^ F ∣ r + 1 ∧ 3 ^ J ∣ r := by
  have hc : Nat.Coprime ((2 : ℕ) ^ F) ((3 : ℕ) ^ J) :=
    ((by decide : Nat.Coprime 2 3).pow_left F).pow_right J
  let r := Nat.chineseRemainder hc (2 ^ F - 1) 0
  have hlt : (r : ℕ) < 2 ^ F * 3 ^ J :=
    Nat.chineseRemainder_lt_mul hc _ _ (by positivity) (by positivity)
  have h₃ : 3 ^ J ∣ (r : ℕ) := Nat.modEq_zero_iff_dvd.mp r.property.2
  have hmod := r.property.1.add_right 1
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ) ^ F))] at hmod
  have h₂ : 2 ^ F ∣ (r : ℕ) + 1 :=
    Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have hr : 0 < (r : ℕ) := by
    by_contra h
    have hr0 : (r : ℕ) = 0 := by omega
    rw [hr0] at h₂
    have hsmall : 2 ^ F ≤ 1 := Nat.le_of_dvd (by decide) h₂
    have hbig : 2 ≤ (2 : ℕ) ^ F := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ F by omega))
    omega
  exact ⟨r, hr, hlt, h₂, h₃⟩

private theorem blocks_additionalShortcutMergers {n : ℕ} (h₆₄ : n % 64 = 63)
    (h₃ : 2187 ∣ n) : ∀ c ∈ additionalShortcutMergers, n % c.modulus ≠ c.residue := by
  let check : ShortcutMergerCertificate → Bool := fun c =>
    decide ((64 ∣ c.modulus ∧ c.residue % 64 ≠ 63) ∨
      (c.targetFactor ∣ 2187 ∧ c.targetFactor ∣ c.modulus ∧ c.residue % c.targetFactor ≠ 0))
  have hall : additionalShortcutMergers.all check = true := by decide
  intro c hc hn
  have hcheck := List.all_eq_true.mp hall c hc
  simp only [check] at hcheck
  rcases of_decide_eq_true hcheck with ⟨hd, hne⟩ | ⟨hd₃, hd, hne⟩
  · have hm := Nat.mod_mod_of_dvd n hd
    rw [hn, h₆₄] at hm
    exact hne hm
  · have hm := Nat.mod_mod_of_dvd n hd
    rw [hn, Nat.mod_eq_zero_of_dvd (hd₃.trans h₃)] at hm
    exact hne hm

/-- This entire CRT class survives the current mixed-descent residue filter. -/
theorem mixedShortcutCandidate_of_dvd {n : ℕ} (h₂ : 4096 ∣ n + 1) (h₃ : 2187 ∣ n) :
    MixedShortcutCandidate n := by
  have h₄₀₉₆ : n % 4096 = 4095 := by obtain ⟨a, ha⟩ := h₂; omega
  have h₆₄ : n % 64 = 63 := by
    obtain ⟨a, ha⟩ := dvd_trans (by decide : 64 ∣ 4096) h₂
    omega
  have h₁₆ : n % 16 = 15 := by
    obtain ⟨a, ha⟩ := dvd_trans (by decide : 16 ∣ 4096) h₂
    omega
  have h₉ : n % 9 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 9 ∣ 2187) h₃)
  have h₈₁ : n % 81 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 81 ∣ 2187) h₃)
  have h₇₂₉ : n % 729 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 729 ∣ 2187) h₃)
  have h₂₁₈₇ : n % 2187 = 0 := Nat.mod_eq_zero_of_dvd h₃
  refine ⟨⟨Or.inr (Or.inr h₁₆), Or.inl h₉, by omega, by omega, by omega, by omega⟩,
    ?_, blocks_additionalShortcutMergers h₆₄ h₃⟩
  rw [h₄₀₉₆]
  rintro ⟨j, _, hdesc, _⟩
  have hj : j.val ≤ 12 := Nat.le_of_lt_succ j.isLt
  have hdiv : 2 ^ j.val ∣ (4095 : ℕ) + 1 := (pow_dvd_pow 2 hj).trans
    (by decide : (2 : ℕ) ^ 12 ∣ 4095 + 1)
  exact (Nat.not_lt_of_ge (le_shortcutIterate_of_allOdd (allOddShortcutPrefix_of_dvd_add_one hdiv))) hdesc

/-- One fixed residual class contains whole progressions for every pair of clock bounds. -/
theorem exists_protected_mixedShortcut_progression (F J : ℕ) :
    ∃ r : ℕ, 0 < r ∧ r < 2 ^ max F 12 * 3 ^ max J 7 ∧
      ∀ t : ℕ,
        let n := r + (2 ^ max F 12 * 3 ^ max J 7) * t
        1 < n ∧ 4096 ∣ n + 1 ∧ 2187 ∣ n ∧ MixedShortcutCandidate n ∧
          ShortcutClockProtected F J n := by
  let A := max F 12
  let B := max J 7
  have hA : 12 ≤ A := Nat.le_max_right F 12
  have hB : 7 ≤ B := Nat.le_max_right J 7
  obtain ⟨r, hr, hlt, hr₂, hr₃⟩ := exists_dyadic_ternary_class A B (by omega)
  refine ⟨r, hr, hlt, fun t => ?_⟩
  let n := r + (2 ^ A * 3 ^ B) * t
  have hn : 0 < n := lt_of_lt_of_le hr (Nat.le_add_right _ _)
  have hn₂ : 2 ^ A ∣ n + 1 := by
    change 2 ^ A ∣ r + (2 ^ A * 3 ^ B) * t + 1
    rw [show r + (2 ^ A * 3 ^ B) * t + 1 = (r + 1) + 2 ^ A * (3 ^ B * t) by ring]
    exact dvd_add hr₂ ⟨_, rfl⟩
  have hn₃ : 3 ^ B ∣ n := by
    change 3 ^ B ∣ r + (2 ^ A * 3 ^ B) * t
    exact dvd_add hr₃ ⟨2 ^ A * t, by ring⟩
  have h₂ : 4096 ∣ n + 1 := (pow_dvd_pow (2 : ℕ) hA).trans hn₂
  have h₃ : 2187 ∣ n := (pow_dvd_pow (3 : ℕ) hB).trans hn₃
  have hlarge : 2187 ≤ n := Nat.le_of_dvd hn h₃
  exact ⟨lt_of_lt_of_le (by decide : 1 < 2187) hlarge, h₂, h₃, mixedShortcutCandidate_of_dvd h₂ h₃,
    shortcutClockProtected_of_dvd hn
      ((pow_dvd_pow 2 (Nat.le_max_left F 12)).trans hn₂)
      ((pow_dvd_pow 3 (Nat.le_max_left J 7)).trans hn₃)⟩

theorem exists_mixedShortcut_no_bounded_merger (F I : ℕ) :
    ∃ n, 1 < n ∧ MixedShortcutCandidate n ∧
      ∀ f ≤ F, ∀ i ≤ I, ∀ z < n, shortcutStep^[i] z ≠ shortcutStep^[f] n := by
  obtain ⟨r, _, _, h⟩ := exists_protected_mixedShortcut_progression F I
  obtain ⟨hr, _, _, hc, hp⟩ := h 0
  exact ⟨_, hr, hc, fun f hf i hi z hz =>
    shortcutClockProtected_ne_of_le hp hf (by omega) hz⟩

theorem exists_small_protected_mixedShortcut (L : ℕ) (hL : 12 ≤ L) :
    ∃ n, 3 ^ L ≤ n ∧ n < 6 ^ L ∧ MixedShortcutCandidate n ∧
      ShortcutClockProtected L L n := by
  obtain ⟨n, hn, hlt, h₂, h₃⟩ := exists_dyadic_ternary_class L L (by omega)
  have hMod : (2 : ℕ) ^ L * 3 ^ L = 6 ^ L := by rw [← mul_pow]; rfl
  have hd₂ : 4096 ∣ n + 1 := (pow_dvd_pow (2 : ℕ) hL).trans h₂
  have hd₃ : 2187 ∣ n := (pow_dvd_pow (3 : ℕ) (by omega : 7 ≤ L)).trans h₃
  exact ⟨n, Nat.le_of_dvd hn h₃, hMod ▸ hlt,
    mixedShortcutCandidate_of_dvd hd₂ hd₃, shortcutClockProtected_of_dvd hn h₂ h₃⟩

theorem shortcutStep_dvd_three_iff (n : ℕ) :
    3 ∣ shortcutStep n ↔ Even n ∧ 3 ∣ n := by
  by_cases he : Even n
  · rw [shortcutStep, ite_eq_left he]
    simp only [he, true_and, Nat.dvd_iff_mod_eq_zero]
    rw [Nat.even_iff] at he
    omega
  · rw [shortcutStep, ite_eq_right he]
    simp only [he, false_and, iff_false, Nat.dvd_iff_mod_eq_zero]
    rw [Nat.even_iff] at he
    omega

/-- Once a shortcut orbit has an odd input, its later states all have ternary valuation zero. -/
theorem three_not_dvd_shortcutIterate_of_odd_input {k n j : ℕ}
    (hj : j < k) (hodd : ¬Even (shortcutStep^[j] n)) : ¬3 ∣ shortcutStep^[k] n := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    intro hdiv
    rw [iterate_succ_apply'] at hdiv
    obtain ⟨he, hp⟩ := (shortcutStep_dvd_three_iff _).mp hdiv
    by_cases hlt : j < k
    · exact ih hlt hodd hp
    · have heq : j = k := by omega
      subst j
      exact hodd he

end CollatzConjecture
