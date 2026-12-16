import Mathlib
import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.FiniteWordChernoff

/-!
# Fair low bits: odd-count concentration for `T^n` on residues mod `2^n`

For the shortcut map `T = shortcutStep` and
`oddCount n r = #{i < n : T^[i] r odd}`:

* `terras`: `T^[n] (2^n * m + r) = 3^(oddCount n r) * m + T^[n] r` (Terras 1976; the same
  identity appears with `shortcutSlope` in `MixedResiduesMore` and as
  `AffineContactClockReduction.iterate_add_pow_mul`).
* `parityVec_bijOn`: `r ↦ (i ↦ T^[i] r odd)` is a bijection from `range (2^n)` onto
  `Fin n → Bool` (Terras / Everett); `image_parityVec` states it as an image equality.
* `concentration`: for `t > 0`,
  `#{r < 2^n : t ≤ |oddCount n r − n/2|} ≤ 2 · 2^n · exp (−2 t² / n)`
  (Hoeffding, via `FiniteWordChernoff.azuma_count` with increments `±1/2`).

Step (a) of the analytic core behind `collatz_of_adjChanges_sqrt_saving`
(part m-d609fdcf20e2): the power of 3 picked up by `T^n` on a residue class mod `2^n`
concentrates at `3^(n/2 ± O(√n))`. This alone proves neither `noNontrivialCycle` nor
`noDivergentOrbit`.
-/

namespace CollatzConjecture.FairLowBits

open Finset Function

/-- Number of odd entries among the first `n` shortcut iterates of `r`. -/
def oddCount (n r : ℕ) : ℕ :=
  ((range n).filter (fun i => shortcutStep^[i] r % 2 = 1)).card

/-- The length-`n` parity vector of `r`. -/
def parityVec (n r : ℕ) : Fin n → Bool :=
  fun i => decide (shortcutStep^[(i : ℕ)] r % 2 = 1)

theorem step_add_two_mul (r k : ℕ) :
    shortcutStep (r + 2 * k) = shortcutStep r + (if r % 2 = 1 then 3 * k else k) := by
  have he : Even (r + 2 * k) ↔ Even r := by simp only [Nat.even_iff]; omega
  have hr : Even r ↔ ¬ r % 2 = 1 := by rw [Nat.even_iff]; omega
  unfold shortcutStep
  rw [if_congr he rfl rfl]
  by_cases h : r % 2 = 1
  · have h' : ¬ Even r := by rw [hr]; exact not_not.mpr h
    rw [if_neg h', if_neg h', if_pos h]; omega
  · have h' : Even r := hr.mpr h
    rw [if_pos h', if_pos h', if_neg h]; omega

theorem step_two_mul (a : ℕ) : shortcutStep (2 * a) = a := by
  unfold shortcutStep; rw [if_pos (even_two_mul a)]; omega

theorem step_two_mul_add_one (a : ℕ) : shortcutStep (2 * a + 1) = 3 * a + 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one a)]; omega

theorem oddCount_succ (n r : ℕ) :
    oddCount (n + 1) r = (if r % 2 = 1 then 1 else 0) + oddCount n (shortcutStep r) := by
  unfold oddCount
  rw [card_filter, card_filter, sum_range_succ']
  simp only [iterate_succ_apply, iterate_zero, id]
  exact add_comm _ _

/-- (i) Terras: translating by `2^n * m` multiplies the translation by `3^(oddCount n r)`. -/
theorem terras (n : ℕ) : ∀ m r : ℕ,
    shortcutStep^[n] (2 ^ n * m + r) = 3 ^ oddCount n r * m + shortcutStep^[n] r := by
  induction n with
  | zero => intro m r; simp [oddCount]
  | succ n ih =>
    intro m r
    have h1 : shortcutStep (2 ^ (n + 1) * m + r)
        = 2 ^ n * (if r % 2 = 1 then 3 * m else m) + shortcutStep r := by
      have e : 2 ^ (n + 1) * m + r = r + 2 * (2 ^ n * m) := by ring
      rw [e, step_add_two_mul]
      split_ifs <;> ring
    rw [iterate_succ_apply, iterate_succ_apply, h1, ih, oddCount_succ]
    split_ifs <;> ring

/-- Equal length-`n` parity words force congruence mod `2^n`. -/
theorem modEq_of_parity (n : ℕ) : ∀ r r' : ℕ,
    (∀ i < n, shortcutStep^[i] r % 2 = shortcutStep^[i] r' % 2) → r ≡ r' [MOD 2 ^ n] := by
  induction n with
  | zero => intro r r' _; simp [Nat.ModEq, Nat.mod_one]
  | succ n ih =>
    intro r r' h
    have h0 : r % 2 = r' % 2 := h 0 (by omega)
    have hT : shortcutStep r ≡ shortcutStep r' [MOD 2 ^ n] :=
      ih _ _ (fun i hi => by
        have := h (i + 1) (by omega)
        simpa only [iterate_succ_apply] using this)
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [hpow]
    have hcop : Nat.Coprime (2 ^ n) 3 := Nat.Coprime.pow_left n (by norm_num)
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr
    · have er : r = 2 * (r / 2) := by omega
      have er' : r' = 2 * (r' / 2) := by omega
      rw [er, er', step_two_mul, step_two_mul] at hT
      rw [er, er']
      exact hT.mul_left' 2
    · have er : r = 2 * (r / 2) + 1 := by omega
      have er' : r' = 2 * (r' / 2) + 1 := by omega
      rw [er, er', step_two_mul_add_one, step_two_mul_add_one] at hT
      have h3 : 3 * (r / 2) ≡ 3 * (r' / 2) [MOD 2 ^ n] := Nat.ModEq.add_right_cancel' 2 hT
      have h4 : r / 2 ≡ r' / 2 [MOD 2 ^ n] := Nat.ModEq.cancel_left_of_coprime hcop h3
      rw [er, er']
      exact (h4.mul_left' 2).add_right 1

theorem parityVec_injOn (n : ℕ) : Set.InjOn (parityVec n) (range (2 ^ n) : Set ℕ) := by
  intro r hr r' hr' h
  have hpar : ∀ i < n, shortcutStep^[i] r % 2 = shortcutStep^[i] r' % 2 := by
    intro i hi
    have := congrFun h ⟨i, hi⟩
    simp only [parityVec, decide_eq_decide] at this
    omega
  have hm := modEq_of_parity n r r' hpar
  have hr2 : r < 2 ^ n := by simpa using hr
  have hr2' : r' < 2 ^ n := by simpa using hr'
  unfold Nat.ModEq at hm
  rwa [Nat.mod_eq_of_lt hr2, Nat.mod_eq_of_lt hr2'] at hm

theorem image_parityVec (n : ℕ) : (range (2 ^ n)).image (parityVec n) = univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn (parityVec_injOn n), card_range, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- (ii) The parity vector is a bijection from `range (2^n)` onto `Fin n → Bool`. -/
theorem parityVec_bijOn (n : ℕ) :
    Set.BijOn (parityVec n) (range (2 ^ n) : Set ℕ) Set.univ := by
  refine ⟨fun _ _ => Set.mem_univ _, parityVec_injOn n, ?_⟩
  intro w _
  have hw : w ∈ (range (2 ^ n)).image (parityVec n) := by
    rw [image_parityVec]; exact mem_univ w
  obtain ⟨r, hr, e⟩ := mem_image.mp hw
  exact ⟨r, by simpa using hr, e⟩

/-- Centered letter increments `±1/2`. -/
noncomputable def X (n : ℕ) : Fin n → (Fin n → Bool) → ℝ := fun j w => if w j then 1 / 2 else -1 / 2

theorem sum_X_parityVec (n r : ℕ) :
    ∑ j, X n j (parityVec n r) = (oddCount n r : ℝ) - n / 2 := by
  have h1 : ∀ j : Fin n, X n j (parityVec n r)
      = (if shortcutStep^[(j : ℕ)] r % 2 = 1 then (1 : ℝ) else 0) - 1 / 2 := by
    intro j
    by_cases h : shortcutStep^[(j : ℕ)] r % 2 = 1 <;> norm_num [X, parityVec, h]
  have h2 : (oddCount n r : ℝ)
      = ∑ i ∈ range n, (if shortcutStep^[i] r % 2 = 1 then (1 : ℝ) else 0) := by
    unfold oddCount
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl (fun i _ => by split_ifs <;> simp)
  rw [sum_congr rfl (fun j _ => h1 j), sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => if shortcutStep^[i] r % 2 = 1 then (1 : ℝ) else 0) n,
    h2, nsmul_eq_mul]
  ring

theorem exponent_eq (n : ℕ) (t : ℝ) :
    -t ^ 2 / (2 * ∑ _j : Fin n, (1 / 2 : ℝ) ^ 2) = -2 * t ^ 2 / n := by
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases eq_or_ne (n : ℝ) 0 with h | h
  · simp [h]
  · field_simp
    try ring

/-- (iii) Hoeffding concentration of the odd count over residues mod `2^n`. -/
theorem concentration (n : ℕ) (t : ℝ) (ht : 0 < t) :
    (((range (2 ^ n)).filter (fun r => t ≤ |(oddCount n r : ℝ) - n / 2|)).card : ℝ)
      ≤ 2 * 2 ^ n * Real.exp (-2 * t ^ 2 / n) := by
  set A := univ.filter (fun w : Fin n → Bool => t ≤ ∑ j, X n j w) with hA
  set B := univ.filter (fun w : Fin n → Bool => t ≤ ∑ j, -X n j w) with hB
  have hsub : ((range (2 ^ n)).filter (fun r => t ≤ |(oddCount n r : ℝ) - n / 2|)).image
      (parityVec n) ⊆ A ∪ B := by
    intro w hw
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hw
    rw [mem_filter, ← sum_X_parityVec] at hr
    rw [mem_union, hA, hB, mem_filter, mem_filter, sum_neg_distrib]
    rcases le_abs'.mp hr.2 with h | h
    · right; exact ⟨mem_univ _, by linarith⟩
    · left; exact ⟨mem_univ _, h⟩
  have hinj : Set.InjOn (parityVec n)
      (((range (2 ^ n)).filter (fun r => t ≤ |(oddCount n r : ℝ) - n / 2|)) : Set ℕ) :=
    (parityVec_injOn n).mono (fun r hr => by
      simp only [coe_filter, Set.mem_setOf_eq] at hr
      simpa using hr.1)
  have hcardN : ((range (2 ^ n)).filter (fun r => t ≤ |(oddCount n r : ℝ) - n / 2|)).card
      ≤ A.card + B.card := by
    rw [← card_image_of_injOn hinj]
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hcard : (((range (2 ^ n)).filter (fun r => t ≤ |(oddCount n r : ℝ) - n / 2|)).card : ℝ)
      ≤ (A.card : ℝ) + B.card := by exact_mod_cast hcardN
  have hadapt : ∀ (j : Fin n) (w w' : Fin n → Bool), (∀ i, i ≤ j → w i = w' i) →
      X n j w = X n j w' := fun j w w' h => by simp only [X, h j le_rfl]
  have hbound : ∀ j w, |X n j w| ≤ 1 / 2 := by
    intro j w
    unfold X
    split_ifs <;> rw [abs_le] <;> constructor <;> norm_num
  have hcA := FiniteWordChernoff.azuma_count n (X n) (fun _ => 1 / 2) hadapt hbound
    (fun j w => by norm_num [X]) t ht.le
  have hcB := FiniteWordChernoff.azuma_count n (fun j w => -X n j w) (fun _ => 1 / 2)
    (fun j w w' h => by simp only [hadapt j w w' h])
    (fun j w => by rw [abs_neg]; exact hbound j w)
    (fun j w => by norm_num [X]) t ht.le
  rw [exponent_eq] at hcA hcB
  rw [← hA] at hcA
  rw [← hB] at hcB
  linarith

#print axioms terras
#print axioms parityVec_bijOn
#print axioms concentration

end CollatzConjecture.FairLowBits
