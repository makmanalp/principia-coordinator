import Collatz.Basic

/-!
# Asynchronous descent for the Collatz map

A positive start can be reduced to a smaller one if their forward orbits meet,
even if they reach that meeting point at different times.
-/

namespace CollatzConjecture

open Function

/-- The orbit of `n` meets the orbit of a smaller positive start. -/
def MeetsSmaller (n : ℕ) : Prop :=
  ∃ a i j : ℕ, 0 < a ∧ a < n ∧ collatzStep^[i] n = collatzStep^[j] a

theorem reaches_one_of_meeting {n a i j : ℕ}
    (hmeet : collatzStep^[i] n = collatzStep^[j] a)
    (ha : ∃ m, collatzStep^[m] a = 1) :
    ∃ m, collatzStep^[m] n = 1 := by
  obtain ⟨m, hm⟩ := ha
  have hperiod : IsPeriodicPt collatzStep 3 1 := by decide
  have hloop : collatzStep^[3 * j] 1 = 1 := (hperiod.mul_const j).eq
  refine ⟨3 * j + m - j + i, ?_⟩
  rw [iterate_add_apply, hmeet, ← iterate_add_apply,
    Nat.sub_add_cancel (by omega : j ≤ 3 * j + m), iterate_add_apply, hm, hloop]

theorem collatz_of_mixed_descent (h : ∀ n : ℕ, 1 < n → MeetsSmaller n)
    (n : ℕ) (hn : 0 < n) : ∃ m, collatzStep^[m] n = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases heq : n = 1
    · subst n
      exact ⟨0, rfl⟩
    · obtain ⟨a, i, j, ha, han, hmeet⟩ := h n (by omega)
      exact reaches_one_of_meeting hmeet (ih a han ha)

theorem mixed_descent_of_collatz
    (h : ∀ n : ℕ, 0 < n → ∃ m, collatzStep^[m] n = 1)
    (n : ℕ) (hn : 1 < n) : MeetsSmaller n := by
  obtain ⟨m, hm⟩ := h n (by omega)
  exact ⟨1, m, 0, by omega, hn, hm⟩

theorem iterate_collatzStep_two_pow_mul (a k : ℕ) :
    collatzStep^[k] (2 ^ k * a) = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 ^ (k + 1) * a = (2 ^ k * a) + (2 ^ k * a) := by
      rw [pow_succ]
      ring
    have hstep : collatzStep (2 ^ (k + 1) * a) = 2 ^ k * a := by
      rw [hmul, collatzStep, ite_eq_left ⟨2 ^ k * a, rfl⟩]
      omega
    rw [iterate_succ_apply, hstep, ih]

/-- An exact affine identity certifies one odd step followed by `k` halvings. -/
theorem iterate_collatzStep_of_odd_affine {x y k : ℕ}
    (hodd : ¬Even x) (h : 3 * x + 1 = 2 ^ k * y) :
    collatzStep^[k + 1] x = y := by
  have hstep : collatzStep x = 3 * x + 1 := ite_eq_right hodd
  rw [iterate_succ_apply, hstep, h, iterate_collatzStep_two_pow_mul]

theorem meetsSmaller_of_even {n : ℕ} (hn : 1 < n) (heven : Even n) :
    MeetsSmaller n := by
  have hstep : collatzStep n = n / 2 := ite_eq_left heven
  exact ⟨n / 2, 1, 0, by omega, by omega, by simpa using hstep⟩

/-- The smaller start `1024 * t + 927` meets `1458 * t + 1321` at times 16 and 1. -/
theorem affine_mixed_merger (t : ℕ) :
    collatzStep^[16] (1024 * t + 927) = collatzStep (1458 * t + 1321) := by
  have h₁ : collatzStep^[2] (1024 * t + 927) = 1536 * t + 1391 :=
    iterate_collatzStep_of_odd_affine (k := 1) (by rw [Nat.even_iff]; omega)
      (by norm_num; omega)
  have h₂ : collatzStep^[2] (1536 * t + 1391) = 2304 * t + 2087 :=
    iterate_collatzStep_of_odd_affine (k := 1) (by rw [Nat.even_iff]; omega)
      (by norm_num; omega)
  have h₃ : collatzStep^[2] (2304 * t + 2087) = 3456 * t + 3131 :=
    iterate_collatzStep_of_odd_affine (k := 1) (by rw [Nat.even_iff]; omega)
      (by norm_num; omega)
  have h₄ : collatzStep^[2] (3456 * t + 3131) = 5184 * t + 4697 :=
    iterate_collatzStep_of_odd_affine (k := 1) (by rw [Nat.even_iff]; omega)
      (by norm_num; omega)
  have h₅ : collatzStep^[3] (5184 * t + 4697) = 3888 * t + 3523 :=
    iterate_collatzStep_of_odd_affine (k := 2) (by rw [Nat.even_iff]; omega)
      (by norm_num; omega)
  have h₆ : collatzStep^[2] (3888 * t + 3523) = 5832 * t + 5285 :=
    iterate_collatzStep_of_odd_affine (k := 1) (by rw [Nat.even_iff]; omega)
      (by norm_num; omega)
  have h₇ : collatzStep^[3] (5832 * t + 5285) = 3 * (1458 * t + 1321) + 1 :=
    iterate_collatzStep_of_odd_affine (k := 2) (by rw [Nat.even_iff]; omega)
      (by norm_num; omega)
  have hn : collatzStep (1458 * t + 1321) = 3 * (1458 * t + 1321) + 1 := by
    apply ite_eq_right
    rw [Nat.even_iff]
    omega
  calc
    collatzStep^[16] (1024 * t + 927) =
        collatzStep^[3] (collatzStep^[2] (collatzStep^[3]
          (collatzStep^[2] (collatzStep^[2] (collatzStep^[2]
            (collatzStep^[2] (1024 * t + 927))))))) := by
      simp only [← iterate_add_apply]
    _ = collatzStep (1458 * t + 1321) := by rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, hn]

theorem meetsSmaller_of_mod729 {n : ℕ} (hodd : ¬Even n) (hmod : n % 729 = 592) :
    MeetsSmaller n := by
  let q := n / 729
  have hnq : n = 729 * q + 592 := by
    dsimp [q]
    omega
  have hq : q % 2 = 1 := by
    rw [Nat.even_iff] at hodd
    omega
  have hrep : n = 1458 * (q / 2) + 1321 := by omega
  rw [hrep]
  refine ⟨1024 * (q / 2) + 927, 1, 16, by omega, by omega, ?_⟩
  simpa using (affine_mixed_merger (q / 2)).symm

/-- The only cases required by this route are odd starts outside the certified progression. -/
theorem collatz_of_remaining_mixed_descent
    (h : ∀ n : ℕ, 1 < n → ¬Even n → n % 729 ≠ 592 → MeetsSmaller n)
    (n : ℕ) (hn : 0 < n) : ∃ m, collatzStep^[m] n = 1 := by
  apply collatz_of_mixed_descent _ n hn
  intro a ha
  by_cases heven : Even a
  · exact meetsSmaller_of_even ha heven
  · by_cases hmod : a % 729 = 592
    · exact meetsSmaller_of_mod729 heven hmod
    · exact h a ha heven hmod

end CollatzConjecture
