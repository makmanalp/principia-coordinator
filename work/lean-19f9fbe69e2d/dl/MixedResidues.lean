import Collatz.Ledger.MixedDescent

/-!
# Residue classes with smaller-orbit mergers

Short forward paths and explicit odd predecessors dispose of several residue classes.
One mixed class admits a merger even after two strictly growing odd steps.
-/

namespace CollatzConjecture

open Function

private theorem meetsSmaller_of_forward {n a i : ℕ} (ha : 0 < a) (han : a < n)
    (h : collatzStep^[i] n = a) : MeetsSmaller n :=
  ⟨a, i, 0, ha, han, h⟩

private theorem meetsSmaller_of_predecessor {n a i : ℕ} (ha : 0 < a) (han : a < n)
    (h : collatzStep^[i] a = n) : MeetsSmaller n :=
  ⟨a, 0, i, ha, han, h.symm⟩

/-- A prefix of `l` odd steps with exactly one halving after each triple. -/
theorem iterate_collatzStep_valuationOneBlock (l q : ℕ) (hq : 0 < q) :
    collatzStep^[2 * l] (2 ^ l * (2 * q) - 1) = 3 ^ l * (2 * q) - 1 := by
  induction l generalizing q with
  | zero => simp
  | succ l ih =>
    have htwo : 2 ^ (l + 1) * (2 * q) = 2 * (2 ^ l * (2 * q)) := by
      rw [pow_succ]
      ring
    have hnext : 2 ^ l * (2 * (3 * q)) = 3 * (2 ^ l * (2 * q)) := by ring
    have hpos : 0 < 2 ^ l * (2 * q) := Nat.mul_pos (by positivity) (by omega)
    have hstep : collatzStep^[2] (2 ^ (l + 1) * (2 * q) - 1) =
        2 ^ l * (2 * (3 * q)) - 1 :=
      iterate_collatzStep_of_odd_affine (k := 1)
        (by rw [Nat.even_iff, htwo]; omega)
        (by rw [htwo, hnext]; norm_num; omega)
    calc
      _ = collatzStep^[2 * l] (collatzStep^[2] (2 ^ (l + 1) * (2 * q) - 1)) := by
        rw [← iterate_add_apply, show 2 * l + 2 = 2 * (l + 1) by omega]
      _ = 3 ^ l * (2 * (3 * q)) - 1 := by rw [hstep, ih (3 * q) (by omega)]
      _ = _ := by
        rw [show 3 ^ l * (2 * (3 * q)) = 3 ^ (l + 1) * (2 * q) by rw [pow_succ]; ring]

theorem meetsSmaller_of_mod4_one {n : ℕ} (hn : 1 < n) (hm : n % 4 = 1) :
    MeetsSmaller n := by
  let t := n / 4
  have hnt : n = 4 * t + 1 := by dsimp [t]; omega
  rw [hnt]
  apply meetsSmaller_of_forward (a := 3 * t + 1) (i := 3) (by omega) (by omega)
  exact iterate_collatzStep_of_odd_affine (k := 2)
    (by rw [Nat.even_iff]; omega) (by norm_num; omega)

theorem meetsSmaller_of_mod16_three {n : ℕ} (hm : n % 16 = 3) :
    MeetsSmaller n := by
  let t := n / 16
  have hnt : n = 16 * t + 3 := by dsimp [t]; omega
  rw [hnt]
  apply meetsSmaller_of_forward (a := 9 * t + 2) (i := 6) (by omega) (by omega)
  have hfirst : collatzStep^[2] (16 * t + 3) = 24 * t + 5 :=
    iterate_collatzStep_of_odd_affine (k := 1)
      (by rw [Nat.even_iff]; omega) (by norm_num; omega)
  have hlast : collatzStep^[4] (24 * t + 5) = 9 * t + 2 :=
    iterate_collatzStep_of_odd_affine (k := 3)
      (by rw [Nat.even_iff]; omega) (by norm_num; omega)
  rw [show 6 = 4 + 2 by decide, iterate_add_apply, hfirst, hlast]

theorem meetsSmaller_of_mod3_two {n : ℕ} (hodd : ¬Even n) (hm : n % 3 = 2) :
    MeetsSmaller n := by
  let q := n / 3
  have hnq : n = 3 * q + 2 := by dsimp [q]; omega
  have hq : q % 2 = 1 := by rw [Nat.even_iff] at hodd; omega
  let t := q / 2
  have hnt : n = 6 * t + 5 := by dsimp [t]; omega
  rw [hnt]
  apply meetsSmaller_of_predecessor (a := 4 * t + 3) (i := 2) (by omega) (by omega)
  exact iterate_collatzStep_of_odd_affine (k := 1)
    (by rw [Nat.even_iff]; omega) (by norm_num; omega)

theorem meetsSmaller_of_mod9_four {n : ℕ} (hodd : ¬Even n) (hm : n % 9 = 4) :
    MeetsSmaller n := by
  let q := n / 9
  have hnq : n = 9 * q + 4 := by dsimp [q]; omega
  have hq : q % 2 = 1 := by rw [Nat.even_iff] at hodd; omega
  let t := q / 2
  have hnt : n = 18 * t + 13 := by dsimp [t]; omega
  rw [hnt]
  apply meetsSmaller_of_predecessor (a := 16 * t + 11) (i := 5) (by omega) (by omega)
  have hfirst : collatzStep^[2] (16 * t + 11) = 24 * t + 17 :=
    iterate_collatzStep_of_odd_affine (k := 1)
      (by rw [Nat.even_iff]; omega) (by norm_num; omega)
  have hlast : collatzStep^[3] (24 * t + 17) = 18 * t + 13 :=
    iterate_collatzStep_of_odd_affine (k := 2)
      (by rw [Nat.even_iff]; omega) (by norm_num; omega)
  rw [show 5 = 3 + 2 by decide, iterate_add_apply, hfirst, hlast]

theorem meetsSmaller_of_mod81_ten {n : ℕ} (hodd : ¬Even n) (hm : n % 81 = 10) :
    MeetsSmaller n := by
  let q := n / 81
  have hnq : n = 81 * q + 10 := by dsimp [q]; omega
  have hq : q % 2 = 1 := by rw [Nat.even_iff] at hodd; omega
  let t := q / 2
  have hnt : n = 162 * t + 91 := by dsimp [t]; omega
  rw [hnt]
  apply meetsSmaller_of_predecessor (a := 128 * t + 71) (i := 10) (by omega) (by omega)
  have hfirst : collatzStep^[4] (128 * t + 71) = 288 * t + 161 := by
    calc
      _ = collatzStep^[4] (2 ^ 2 * (2 * (16 * t + 9)) - 1) :=
        congrArg (collatzStep^[4]) (by norm_num; omega)
      _ = 3 ^ 2 * (2 * (16 * t + 9)) - 1 :=
        iterate_collatzStep_valuationOneBlock 2 (16 * t + 9) (by omega)
      _ = _ := by norm_num; omega
  have hmid : collatzStep^[3] (288 * t + 161) = 216 * t + 121 :=
    iterate_collatzStep_of_odd_affine (k := 2)
      (by rw [Nat.even_iff]; omega) (by norm_num; omega)
  have hlast : collatzStep^[3] (216 * t + 121) = 162 * t + 91 :=
    iterate_collatzStep_of_odd_affine (k := 2)
      (by rw [Nat.even_iff]; omega) (by norm_num; omega)
  rw [show 10 = 3 + (3 + 4) by decide, iterate_add_apply, iterate_add_apply, hfirst, hmid, hlast]

theorem meetsSmaller_of_mod2187_205 {n : ℕ} (hodd : ¬Even n) (hm : n % 2187 = 205) :
    MeetsSmaller n := by
  let q := n / 2187
  have hnq : n = 2187 * q + 205 := by dsimp [q]; omega
  have hq : q % 2 = 0 := by rw [Nat.even_iff] at hodd; omega
  let t := q / 2
  have hnt : n = 4374 * t + 205 := by dsimp [t]; omega
  rw [hnt]
  apply meetsSmaller_of_predecessor (a := 4096 * t + 191) (i := 18) (by omega) (by omega)
  have hfirst : collatzStep^[10] (4096 * t + 191) = 31104 * t + 1457 := by
    calc
      _ = collatzStep^[10] (2 ^ 5 * (2 * (64 * t + 3)) - 1) :=
        congrArg (collatzStep^[10]) (by norm_num; omega)
      _ = 3 ^ 5 * (2 * (64 * t + 3)) - 1 :=
        iterate_collatzStep_valuationOneBlock 5 (64 * t + 3) (by omega)
      _ = _ := by norm_num; omega
  have hmid : collatzStep^[3] (31104 * t + 1457) = 23328 * t + 1093 :=
    iterate_collatzStep_of_odd_affine (k := 2)
      (by rw [Nat.even_iff]; omega) (by norm_num; omega)
  have hlast : collatzStep^[5] (23328 * t + 1093) = 4374 * t + 205 :=
    iterate_collatzStep_of_odd_affine (k := 4)
      (by rw [Nat.even_iff]; omega) (by norm_num; omega)
  rw [show 18 = 5 + (3 + 10) by decide, iterate_add_apply, iterate_add_apply, hfirst, hmid, hlast]

/-- A positive multiple of three can have a smaller visitor after a forward step. -/
theorem affine_mixed_merger_mod2187_273 (t : ℕ) :
    collatzStep^[19] (4096 * t + 255) = collatzStep (4374 * t + 273) := by
  have hfirst : collatzStep^[14] (4096 * t + 255) = 69984 * t + 4373 := by
    calc
      _ = collatzStep^[14] (2 ^ 7 * (2 * (16 * t + 1)) - 1) :=
        congrArg (collatzStep^[14]) (by norm_num; omega)
      _ = 3 ^ 7 * (2 * (16 * t + 1)) - 1 :=
        iterate_collatzStep_valuationOneBlock 7 (16 * t + 1) (by omega)
      _ = _ := by norm_num; omega
  have hlast : collatzStep^[5] (69984 * t + 4373) = 3 * (4374 * t + 273) + 1 :=
    iterate_collatzStep_of_odd_affine (k := 4)
      (by rw [Nat.even_iff]; omega) (by norm_num; omega)
  have hodd : ¬Even (4374 * t + 273) := by rw [Nat.even_iff]; omega
  have hstep : collatzStep (4374 * t + 273) = 3 * (4374 * t + 273) + 1 :=
    ite_eq_right hodd
  calc
    _ = collatzStep^[5] (collatzStep^[14] (4096 * t + 255)) := by rw [← iterate_add_apply]
    _ = _ := by rw [hfirst, hlast, hstep]

theorem meetsSmaller_of_mod2187_273 {n : ℕ} (hodd : ¬Even n) (hm : n % 2187 = 273) :
    MeetsSmaller n := by
  let q := n / 2187
  have hnq : n = 2187 * q + 273 := by dsimp [q]; omega
  have hq : q % 2 = 0 := by rw [Nat.even_iff] at hodd; omega
  let t := q / 2
  have hnt : n = 4374 * t + 273 := by dsimp [t]; omega
  rw [hnt]
  refine ⟨4096 * t + 255, 1, 19, by omega, by omega, ?_⟩
  simpa using (affine_mixed_merger_mod2187_273 t).symm

/-- On this progression the first two odd iterates are strictly above the start. -/
theorem growing_prefix_with_mixed_merger (t : ℕ) :
    let n := 34992 * t + 30891
    let a := collatzStep^[2] n
    let b := collatzStep^[5] n
    MeetsSmaller n ∧ n < a ∧ n < b ∧ ¬Even a ∧ ¬Even b := by
  dsimp only
  have hfirst : collatzStep^[2] (34992 * t + 30891) = 52488 * t + 46337 :=
    iterate_collatzStep_of_odd_affine (k := 1)
      (by rw [Nat.even_iff]; omega) (by norm_num; omega)
  have hnext : collatzStep^[3] (52488 * t + 46337) = 39366 * t + 34753 :=
    iterate_collatzStep_of_odd_affine (k := 2)
      (by rw [Nat.even_iff]; omega) (by norm_num; omega)
  rw [show 5 = 3 + 2 by decide, iterate_add_apply, hfirst, hnext]
  exact ⟨meetsSmaller_of_mod2187_273 (by rw [Nat.even_iff]; omega) (by omega),
    by omega, by omega, by rw [Nat.even_iff]; omega, by rw [Nat.even_iff]; omega⟩

/-- The residues that remain after applying the certified mergers. -/
def MixedResidueCandidate (n : ℕ) : Prop :=
  (n % 16 = 7 ∨ n % 16 = 11 ∨ n % 16 = 15) ∧
  (n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 7) ∧
  n % 81 ≠ 10 ∧ n % 729 ≠ 592 ∧ n % 2187 ≠ 205 ∧ n % 2187 ≠ 273

theorem meetsSmaller_of_not_mixedResidueCandidate {n : ℕ} (hn : 1 < n)
    (hc : ¬MixedResidueCandidate n) : MeetsSmaller n := by
  by_contra h
  have hodd : ¬Even n := fun he => h (meetsSmaller_of_even hn he)
  have h₄ : n % 4 ≠ 1 := fun hm => h (meetsSmaller_of_mod4_one hn hm)
  have h₁₆ : n % 16 ≠ 3 := fun hm => h (meetsSmaller_of_mod16_three hm)
  have h₃ : n % 3 ≠ 2 := fun hm => h (meetsSmaller_of_mod3_two hodd hm)
  have h₉ : n % 9 ≠ 4 := fun hm => h (meetsSmaller_of_mod9_four hodd hm)
  have hm₈₁ : n % 81 ≠ 10 := fun hm => h (meetsSmaller_of_mod81_ten hodd hm)
  have hm₇₂₉ : n % 729 ≠ 592 := fun hm => h (meetsSmaller_of_mod729 hodd hm)
  have hm₂₀₅ : n % 2187 ≠ 205 := fun hm => h (meetsSmaller_of_mod2187_205 hodd hm)
  have hm₂₇₃ : n % 2187 ≠ 273 := fun hm => h (meetsSmaller_of_mod2187_273 hodd hm)
  have hmod₂ : n % 16 % 2 = n % 2 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 16)
  have hmod₄ : n % 16 % 4 = n % 4 := Nat.mod_mod_of_dvd n (by decide : 4 ∣ 16)
  have hmod₃ : n % 9 % 3 = n % 3 := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)
  rw [Nat.even_iff] at hodd
  exact hc ⟨by omega, by omega, hm₈₁, hm₇₂₉, hm₂₀₅, hm₂₇₃⟩

theorem collatz_of_mixedResidueCandidates
    (h : ∀ n : ℕ, 1 < n → MixedResidueCandidate n → MeetsSmaller n)
    (n : ℕ) (hn : 0 < n) : ∃ m, collatzStep^[m] n = 1 := by
  apply collatz_of_mixed_descent _ n hn
  intro a ha
  by_cases hc : MixedResidueCandidate a
  · exact h a ha hc
  · exact meetsSmaller_of_not_mixedResidueCandidate ha hc

end CollatzConjecture
