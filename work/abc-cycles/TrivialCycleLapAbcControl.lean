import Mathlib
import Collatz.Community.Ledger.AbcDepthBound
import Collatz.Community.Ledger.HV18EvertseDischarge

/-!
# A control for many-term abc on whole cycle identities: the laps of the trivial cycle

**Source.** n-9ee44e45c1 §3.4 (Dingus119), backlog #252.

`r` laps of the trivial cycle `1 → 2 → 1` give the `(r+2)`-term identity
`4^r - 3^r - ∑_{i<r} 4^i 3^(r-1-i) = 0`. The tuple `lap r` below

* sums to `0` (`lap_sum`),
* has no vanishing nonempty proper subsum (`lap_nonvanishing`; every term but the first is negative),
* has `gcd = 1` (`lap_gcd`),
* has radical of the product of its absolute values equal to `6` for `r ≥ 1` (`lap_rad`),
* has maximum absolute value `4^r` (`lap_max`).

Consequences proved here:

1. `lap_mem_evertse_set`: for every `c ≥ 1`, `0 ≤ d`, `lap r` meets every condition of the set whose
   finiteness is Evertse's Corollary 1 over `ℚ` (`Rat.finite_setOf_sum_eq_zero_of_gcd_eq_one`,
   `HV18EvertseDischarge.lean`) with `ι = Fin (r+2)` and `S₀ = {2, 3}`: each term is a `{2,3}`-unit,
   so its local product is `1`. So `lap r` lies in the finite exceptional set of that theorem, for every
   `r` (`lap_mem_exceptional`). Evertse's theorem is not contradicted (one tuple per length), but a cycle
   argument that applies it to a full cycle identity must say why its tuple is not of this kind.
2. `not_uniformManyTermAbc`: no many-term abc inequality with exponent and constant independent of the
   number of terms holds, `max |x_k| ≤ C · rad(∏ |x_k|)^K` for all lengths. The laps violate it.
   (Browkin–Brzeziński's exponent `2n-5` grows with `n`; the laps do not contradict that conjecture.)

The radical is the ledger's `Released.AbcStatement.naturalRadical` (`AbcDepthBound.lean`).
-/

set_option autoImplicit false

namespace Collatz.AbcChain
namespace LapControl

open Released.AbcStatement

/-- The `r`-lap tuple of the trivial cycle: `(4^r, -3^r, -(4^i 3^(r-1-i)))_{i<r}`. -/
def lap (r : ℕ) : Fin (r + 2) → ℤ :=
  Matrix.vecCons ((4 : ℤ) ^ r)
    (Matrix.vecCons (-((3 : ℤ) ^ r)) fun i : Fin r => -((4 : ℤ) ^ (i : ℕ) * 3 ^ (r - 1 - (i : ℕ))))

theorem lap_sum (r : ℕ) : ∑ i, lap r i = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [lap, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hs : ∑ i : Fin r, -((4 : ℤ) ^ (i : ℕ) * 3 ^ (r - 1 - (i : ℕ))) =
      ∑ i ∈ Finset.range r, -((4 : ℤ) ^ i * 3 ^ (r - 1 - i)) :=
    Fin.sum_univ_eq_sum_range (fun i => -((4 : ℤ) ^ i * 3 ^ (r - 1 - i))) r
  rw [hs, Finset.sum_neg_distrib]
  have h : (∑ i ∈ Finset.range r, (4 : ℤ) ^ i * 3 ^ (r - 1 - i)) * ((4 : ℤ) - 3) =
      (4 : ℤ) ^ r - 3 ^ r := geom_sum₂_mul 4 3 r
  rw [show (4 : ℤ) - 3 = 1 by norm_num, mul_one] at h
  linarith

theorem lap_neg (r : ℕ) (k : Fin (r + 2)) (hk : k ≠ 0) : lap r k < 0 := by
  rcases Fin.eq_zero_or_eq_succ k with h0 | ⟨j, rfl⟩
  · exact absurd h0 hk
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · simp only [lap, Matrix.cons_val_succ, Matrix.cons_val_zero]
      have : (0 : ℤ) < 3 ^ r := by positivity
      linarith
    · simp only [lap, Matrix.cons_val_succ]
      have : (0 : ℤ) < 4 ^ (i : ℕ) * 3 ^ (r - 1 - (i : ℕ)) := by positivity
      linarith

theorem lap_nonvanishing (r : ℕ) :
    ∀ I : Finset (Fin (r + 2)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, lap r i ≠ 0 := by
  intro I hI hIu
  by_cases h0 : (0 : Fin (r + 2)) ∈ I
  · have hc : Iᶜ.Nonempty := by
      have hex : ∃ i, i ∉ I := by
        by_contra hne
        exact hIu (Finset.eq_univ_of_forall fun i => by
          by_contra hi
          exact hne ⟨i, hi⟩)
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_compl.mpr hi⟩
    have hpt : ∀ i ∈ Iᶜ, 0 < -lap r i := by
      intro i hi
      have hi0 : i ≠ 0 := by
        rintro rfl
        exact (Finset.mem_compl.mp hi) h0
      have := lap_neg r i hi0
      linarith
    have hpos := Finset.sum_pos hpt hc
    rw [Finset.sum_neg_distrib] at hpos
    have htot := Finset.sum_add_sum_compl I (lap r)
    rw [lap_sum] at htot
    intro hI0
    linarith
  · have hpt : ∀ i ∈ I, 0 < -lap r i := by
      intro i hi
      have hi0 : i ≠ 0 := by
        rintro rfl
        exact h0 hi
      have := lap_neg r i hi0
      linarith
    have hpos := Finset.sum_pos hpt hI
    rw [Finset.sum_neg_distrib] at hpos
    intro hI0
    linarith

theorem lap_gcd (r : ℕ) : Finset.univ.gcd (lap r) = 1 := by
  have h0 : Finset.univ.gcd (lap r) ∣ (4 : ℤ) ^ r := by
    have := Finset.gcd_dvd (s := Finset.univ) (f := lap r) (Finset.mem_univ 0)
    simpa only [lap, Matrix.cons_val_zero] using this
  have h1 : Finset.univ.gcd (lap r) ∣ (3 : ℤ) ^ r := by
    have := Finset.gcd_dvd (s := Finset.univ) (f := lap r) (Finset.mem_univ (Fin.succ 0))
    simp only [lap, Matrix.cons_val_succ, Matrix.cons_val_zero] at this
    exact dvd_neg.mp this
  have hc : IsCoprime ((4 : ℤ) ^ r) ((3 : ℤ) ^ r) := IsCoprime.pow ⟨1, -1, by norm_num⟩
  have hu := hc.isUnit_of_dvd' h0 h1
  rw [← Finset.normalize_gcd]
  exact normalize_eq_one.mpr hu

theorem nat_bound (r i : ℕ) (hi : i < r) : 4 ^ i * 3 ^ (r - 1 - i) ≤ 4 ^ r :=
  calc 4 ^ i * 3 ^ (r - 1 - i) ≤ 4 ^ i * 4 ^ (r - 1 - i) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
    _ = 4 ^ (i + (r - 1 - i)) := (pow_add _ _ _).symm
    _ ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem lap_abs_le (r : ℕ) (k : Fin (r + 2)) : |lap r k| ≤ 4 ^ r := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · simp only [lap, Matrix.cons_val_zero]
    rw [abs_of_nonneg (by positivity)]
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · simp only [lap, Matrix.cons_val_succ, Matrix.cons_val_zero]
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) r
    · simp only [lap, Matrix.cons_val_succ]
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast nat_bound r i i.isLt

/-- The maximum absolute value is `4^r` (in the form used by Evertse's corollary). -/
theorem lap_max (r : ℕ) : (⨆ k, |lap r k| : ℤ) = 4 ^ r := by
  apply le_antisymm
  · exact ciSup_le (lap_abs_le r)
  · calc (4 : ℤ) ^ r = |lap r 0| := by
          simp only [lap, Matrix.cons_val_zero]
          rw [abs_of_nonneg (by positivity)]
      _ ≤ ⨆ k, |lap r k| :=
          le_ciSup (f := fun k => |lap r k|)
            (Finite.bddAbove_range (fun k : Fin (r + 2) => |lap r k|)) 0

/-- Every term is `±2^a 3^b` with `a ≤ 2r`, `b ≤ r`. -/
theorem lap_natAbs_form (r : ℕ) (k : Fin (r + 2)) :
    ∃ a b : ℕ, (lap r k).natAbs = 2 ^ a * 3 ^ b ∧ a ≤ 2 * r ∧ b ≤ r := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · refine ⟨2 * r, 0, ?_, le_rfl, Nat.zero_le _⟩
    simp only [lap, Matrix.cons_val_zero]
    rw [Int.natAbs_pow, pow_mul]
    norm_num
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · refine ⟨0, r, ?_, Nat.zero_le _, le_rfl⟩
      simp only [lap, Matrix.cons_val_succ, Matrix.cons_val_zero]
      rw [Int.natAbs_neg, Int.natAbs_pow]
      norm_num
    · have hi := i.isLt
      refine ⟨2 * (i : ℕ), r - 1 - (i : ℕ), ?_, by omega, by omega⟩
      simp only [lap, Matrix.cons_val_succ]
      rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, pow_mul]
      norm_num

theorem lap_natAbs_zero (r : ℕ) : (lap r 0).natAbs = 4 ^ r := by
  simp only [lap, Matrix.cons_val_zero]
  rw [Int.natAbs_pow]
  norm_num

theorem lap_natAbs_one (r : ℕ) : (lap r (Fin.succ 0)).natAbs = 3 ^ r := by
  simp only [lap, Matrix.cons_val_succ, Matrix.cons_val_zero]
  rw [Int.natAbs_neg, Int.natAbs_pow]
  norm_num

/-- The radical of the product of the absolute values is `6` (for `r ≥ 1`). -/
theorem lap_rad (r : ℕ) (hr : 1 ≤ r) : naturalRadical (∏ k, (lap r k).natAbs) = 6 := by
  have hP0 : (∏ k, (lap r k).natAbs) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    obtain ⟨a, b, h, -, -⟩ := lap_natAbs_form r k
    rw [h]
    positivity
  have h12 : (12 : ℕ) ^ r = 2 ^ (2 * r) * 3 ^ r := by
    rw [pow_mul, ← mul_pow]
    norm_num
  have hdvd : (∏ k, (lap r k).natAbs) ∣ (12 ^ r) ^ (r + 2) := by
    have : (∏ k, (lap r k).natAbs) ∣ ∏ _k : Fin (r + 2), (12 : ℕ) ^ r := by
      apply Finset.prod_dvd_prod_of_dvd
      intro k _
      obtain ⟨a, b, h, ha, hb⟩ := lap_natAbs_form r k
      rw [h, h12]
      exact mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 3 hb)
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  have h4 : 4 ^ r ∣ ∏ k, (lap r k).natAbs := by
    have := Finset.dvd_prod_of_mem (fun k => (lap r k).natAbs) (Finset.mem_univ (0 : Fin (r + 2)))
    rwa [lap_natAbs_zero] at this
  have h3 : 3 ^ r ∣ ∏ k, (lap r k).natAbs := by
    have := Finset.dvd_prod_of_mem (fun k => (lap r k).natAbs)
      (Finset.mem_univ (Fin.succ (0 : Fin (r + 1))))
    rwa [lap_natAbs_one] at this
  have h12pf : (12 : ℕ).primeFactors = {2, 3} := by
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two, Nat.prime_three.primeFactors]
    decide
  have hpf : (∏ k, (lap r k).natAbs).primeFactors = {2, 3} := by
    apply Finset.Subset.antisymm
    · calc (∏ k, (lap r k).natAbs).primeFactors ⊆ ((12 ^ r) ^ (r + 2)).primeFactors :=
            Nat.primeFactors_mono hdvd (by positivity)
        _ = (12 : ℕ).primeFactors := by
            rw [← pow_mul, Nat.primeFactors_pow _ (Nat.mul_pos (by omega) (by omega)).ne']
        _ = {2, 3} := h12pf
    · intro p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Nat.mem_primeFactors.mpr
          ⟨Nat.prime_two, dvd_trans (dvd_pow (by norm_num : 2 ∣ 4) (by omega)) h4, hP0⟩
      · exact Nat.mem_primeFactors.mpr
          ⟨Nat.prime_three, dvd_trans (dvd_pow_self 3 (by omega)) h3, hP0⟩
  unfold naturalRadical
  rw [hpf, Finset.prod_pair (by norm_num)]
  norm_num

/-- Removing the 3-part and the 2-part of `2^a 3^b` leaves `1`. -/
theorem ordCompl_two_three (a b : ℕ) : ordCompl[2] (ordCompl[3] (2 ^ a * 3 ^ b)) = 1 := by
  have f3 : (2 ^ a * 3 ^ b).factorization 3 = b := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Nat.prime_two.factorization_pow,
      Nat.prime_three.factorization_pow]
    simp
  rw [f3, Nat.mul_div_cancel _ (by positivity)]
  have f2 : (2 ^ a).factorization 2 = a := by
    rw [Nat.prime_two.factorization_pow]
    simp
  rw [f2, Nat.div_self (by positivity)]

/-- Each term is a `{2,3}`-unit: its local product at `∞, 2, 3` is `1`. -/
theorem lap_local_one (r : ℕ) (k : Fin (r + 2)) :
    (|lap r k| : ℝ) * ∏ p ∈ ({⟨2, Nat.prime_two⟩, ⟨3, by decide⟩} : Finset Nat.Primes),
      (padicNorm (p : ℕ) (lap r k) : ℝ) = 1 := by
  rw [← CollatzConjecture.HV18RunCarry.two_three_ordCompl_natAbs_prime_prod]
  obtain ⟨a, b, h, -, -⟩ := lap_natAbs_form r k
  rw [h, ordCompl_two_three a b]
  norm_num

/-- **The laps meet every condition of Evertse's set** (`Rat.finite_setOf_sum_eq_zero_of_gcd_eq_one`
with `ι = Fin (r+2)`, `S₀ = {2,3}`), for every `c ≥ 1` and `d ≥ 0`. -/
theorem lap_mem_evertse_set (r : ℕ) {c d : ℝ} (hc : 1 ≤ c) (hd : 0 ≤ d) :
    lap r ∈ {x : Fin (r + 2) → ℤ | ∑ i, x i = 0 ∧
      (∀ I : Finset (Fin (r + 2)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) ∧
      Finset.univ.gcd x = 1 ∧
      ∏ k, ((|x k| : ℝ) * ∏ p ∈ ({⟨2, Nat.prime_two⟩, ⟨3, by decide⟩} : Finset Nat.Primes),
        (padicNorm (p : ℕ) (x k) : ℝ)) ≤
        c * ((⨆ k, |x k| : ℤ) : ℝ) ^ d} := by
  rw [Set.mem_setOf_eq]
  refine ⟨lap_sum r, lap_nonvanishing r, lap_gcd r, ?_⟩
  have hprod : ∏ k, ((|lap r k| : ℝ) * ∏ p ∈
      ({⟨2, Nat.prime_two⟩, ⟨3, by decide⟩} : Finset Nat.Primes),
        (padicNorm (p : ℕ) (lap r k) : ℝ)) = 1 :=
    Finset.prod_eq_one (fun k _ => lap_local_one r k)
  rw [hprod, lap_max]
  have hX : (1 : ℝ) ≤ (((4 : ℤ) ^ r : ℤ) : ℝ) := by
    push_cast
    exact one_le_pow₀ (by norm_num)
  have hXd : (1 : ℝ) ≤ (((4 : ℤ) ^ r : ℤ) : ℝ) ^ d := Real.one_le_rpow hX hd
  calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
    _ ≤ c * (((4 : ℤ) ^ r : ℤ) : ℝ) ^ d := mul_le_mul hc hXd zero_le_one (by linarith)

/-- **The laps lie in the finite exceptional set of Evertse's Corollary 1**, for every `r`. -/
theorem lap_mem_exceptional (r : ℕ) {c d : ℝ} (hc : 1 ≤ c) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    lap r ∈ (Rat.finite_setOf_sum_eq_zero_of_gcd_eq_one (Fin (r + 2))
      ({⟨2, Nat.prime_two⟩, ⟨3, by decide⟩} : Finset Nat.Primes) (c := c) hd0 hd1).toFinset :=
  (Set.Finite.mem_toFinset _).mpr (lap_mem_evertse_set r hc hd0)

/-- A many-term abc inequality whose exponent `K` and constant `C` do not depend on the number of
terms: `max |x_k| ≤ C · rad(∏ |x_k|)^K` for every coprime zero sum with no vanishing proper subsum. -/
def UniformManyTermAbc (K C : ℕ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℤ), ∑ i, x i = 0 →
    (∀ I : Finset (Fin n), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0) →
    Finset.univ.gcd x = 1 → ∀ k, (x k).natAbs ≤ C * naturalRadical (∏ i, (x i).natAbs) ^ K

theorem lt_four_pow (n : ℕ) : n < 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

/-- **No uniform many-term abc**: the laps of the trivial cycle refute every
`UniformManyTermAbc K C`. -/
theorem not_uniformManyTermAbc (K C : ℕ) : ¬ UniformManyTermAbc K C := by
  intro h
  have h1 := h (C * 6 ^ K + 1 + 2) (lap (C * 6 ^ K + 1)) (lap_sum _) (lap_nonvanishing _)
    (lap_gcd _) 0
  rw [lap_rad _ (by omega), lap_natAbs_zero] at h1
  have h2 := lt_four_pow (C * 6 ^ K + 1)
  generalize C * 6 ^ K = M at h1 h2
  generalize (4 : ℕ) ^ (M + 1) = Q at h1 h2
  omega

end LapControl
end Collatz.AbcChain
