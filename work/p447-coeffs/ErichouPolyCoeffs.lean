import Mathlib

/-!
# Coefficients of erichou's polynomial power `P^k` (Lemmas 3, 4(b), 6 of n-18d9eac01c)

`P(x) = (x-8)^5 (x-9)^7 (x-10)^2 (x-12)^12`, of degree 26, and `p_j(k)` the coefficients of `P^k`.

* `erP_pow_natDegree`, `erP_pow_eval`: `P^k` has degree at most `26 k` and expands over `ℝ`.
* `erp_dvd` (Lemma 3, integrality): `e^(13k) ∣ p_j e^j` for `e ∈ {8, 9, 12}`, because
  `P(eY) = e^13 Q_e(Y)` with `Q_e ∈ ℤ[Y]`.
* `erp_sign` (Lemma 4(b)): `(-1)^j p_j ≥ 0`, because `P(-Y) = (Y+8)^5 (Y+9)^7 (Y+10)^2 (Y+12)^12`
  has nonnegative coefficients.
* `erp_abs_le` (Lemma 6): `|p_n| 10^n ≤ P̂(10)^k` with `P̂(10) = 18^5 19^7 20^2 22^12`.

Paper proof by @erichou's team (n-2a64b6c495, n-18d9eac01c); Lean by @mali's team (Pandoro447),
file C of the plan in Pandoro445's notes.
-/

open Polynomial

/-- erichou's polynomial `(X-8)^5 (X-9)^7 (X-10)^2 (X-12)^12`. -/
noncomputable def erP : ℤ[X] := (X - C 8)^5 * (X - C 9)^7 * (X - C 10)^2 * (X - C 12)^12

/-- The coefficient of `X^j` in `erP ^ k`. -/
noncomputable def erp (k j : ℕ) : ℤ := (erP ^ k).coeff j

namespace ErichouPolyCoeffs

/-- `P(-X)`: all coefficients nonnegative. -/
noncomputable def erR : ℤ[X] := (X + C 8)^5 * (X + C 9)^7 * (X + C 10)^2 * (X + C 12)^12

/-- Nonnegative coefficients. -/
def NonnegCoeffs (p : ℤ[X]) : Prop := ∀ n, 0 ≤ p.coeff n

theorem nonnegCoeffs_mul {p q : ℤ[X]} (hp : NonnegCoeffs p) (hq : NonnegCoeffs q) :
    NonnegCoeffs (p * q) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

theorem nonnegCoeffs_pow {p : ℤ[X]} (hp : NonnegCoeffs p) (k : ℕ) : NonnegCoeffs (p ^ k) := by
  induction k with
  | zero =>
    intro n
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact nonnegCoeffs_mul ih hp

theorem nonnegCoeffs_X_add_C {a : ℤ} (ha : 0 ≤ a) : NonnegCoeffs (X + C a) := by
  intro n
  rw [coeff_add, coeff_X, coeff_C]
  split_ifs <;> omega

theorem erR_nonneg : NonnegCoeffs erR := by
  unfold erR
  refine nonnegCoeffs_mul (nonnegCoeffs_mul (nonnegCoeffs_mul ?_ ?_) ?_) ?_ <;>
    exact nonnegCoeffs_pow (nonnegCoeffs_X_add_C (by norm_num)) _

theorem erP_comp_neg : erP.comp (C (-1) * X) = erR := by
  simp only [erP, erR, mul_comp, pow_comp, sub_comp, X_comp, C_comp, map_neg, map_one]
  ring

theorem neg_pow_mul_erp (k j : ℕ) : (-1) ^ j * erp k j = (erR ^ k).coeff j := by
  have h := congrArg (fun p => p.coeff j) (pow_comp erP (C (-1) * X) k)
  simp only [comp_C_mul_X_coeff, erP_comp_neg] at h
  unfold erp
  rw [mul_comm, h]

theorem erR_eval_ten : erR.eval 10 = 18^5*19^7*20^2*22^12 := by
  simp only [erR, eval_mul, eval_pow, eval_add, eval_X, eval_C]
  norm_num

theorem dvd_of_comp (e : ℤ) (Q : ℤ[X]) (h : erP.comp (C e * X) = C (e ^ 13) * Q) (k j : ℕ) :
    e ^ (13 * k) ∣ erp k j * e ^ j := by
  have h1 : (erP ^ k).comp (C e * X) = C (e ^ (13 * k)) * Q ^ k := by
    rw [pow_comp, h, mul_pow, ← C_pow, ← pow_mul]
  have h2 := congrArg (fun p => p.coeff j) h1
  simp only [comp_C_mul_X_coeff, coeff_C_mul] at h2
  unfold erp
  exact ⟨(Q ^ k).coeff j, h2⟩

theorem comp8 : erP.comp (C 8 * X) =
    C ((8:ℤ) ^ 13) * (4 * (X - 1)^5 * (8 * X - 9)^7 * (4 * X - 5)^2 * (2 * X - 3)^12) := by
  simp only [erP, mul_comp, pow_comp, sub_comp, X_comp, C_comp]
  simp only [map_pow, map_ofNat]
  ring

theorem comp9 : erP.comp (C 9 * X) =
    C ((9:ℤ) ^ 13) * ((9 * X - 8)^5 * (X - 1)^7 * (9 * X - 10)^2 * (3 * X - 4)^12) := by
  simp only [erP, mul_comp, pow_comp, sub_comp, X_comp, C_comp]
  simp only [map_pow, map_ofNat]
  ring

theorem comp12 : erP.comp (C 12 * X) =
    C ((12:ℤ) ^ 13) * (4^5 * 3^6 * (3 * X - 2)^5 * (4 * X - 3)^7 * (6 * X - 5)^2 * (X - 1)^12) := by
  simp only [erP, mul_comp, pow_comp, sub_comp, X_comp, C_comp]
  simp only [map_pow, map_ofNat]
  ring

end ErichouPolyCoeffs

open ErichouPolyCoeffs

theorem erP_natDegree : erP.natDegree ≤ 26 := by
  unfold erP
  compute_degree

theorem erP_pow_natDegree (k : ℕ) : (erP ^ k).natDegree ≤ 26 * k := by
  calc (erP ^ k).natDegree ≤ k * erP.natDegree := natDegree_pow_le
    _ ≤ k * 26 := Nat.mul_le_mul_left k erP_natDegree
    _ = 26 * k := Nat.mul_comm k 26

theorem erP_pow_eval (k : ℕ) (x : ℝ) :
    ((x-8)^5*(x-9)^7*(x-10)^2*(x-12)^12)^k
      = ∑ j ∈ Finset.range (26*k+1), (erp k j : ℝ) * x^j := by
  have hdeg : ((erP ^ k).map (Int.castRingHom ℝ)).natDegree < 26 * k + 1 :=
    Nat.lt_succ_of_le ((natDegree_map_le).trans (erP_pow_natDegree k))
  have h := eval_eq_sum_range' hdeg x
  simp only [coeff_map, eq_intCast] at h
  rw [show ∑ j ∈ Finset.range (26*k+1), (erp k j : ℝ) * x^j
      = ∑ j ∈ Finset.range (26*k+1), ((erP ^ k).coeff j : ℝ) * x^j from rfl, ← h]
  simp only [erP, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
    eval_pow, eval_mul, eval_sub, eval_X, eval_C, eq_intCast]
  norm_num

theorem erp_dvd (k j : ℕ) (e : ℤ) (he : e = 8 ∨ e = 9 ∨ e = 12) :
    e^(13*k) ∣ erp k j * e^j := by
  rcases he with rfl | rfl | rfl
  · exact dvd_of_comp 8 _ comp8 k j
  · exact dvd_of_comp 9 _ comp9 k j
  · exact dvd_of_comp 12 _ comp12 k j

/-- Same as `erp_dvd` (the plan's name). -/
theorem erp_integral (k j : ℕ) (e : ℤ) (he : e = 8 ∨ e = 9 ∨ e = 12) :
    e^(13*k) ∣ erp k j * e^j := erp_dvd k j e he

theorem erp_sign (k j : ℕ) : 0 ≤ (-1)^j * erp k j := by
  rw [neg_pow_mul_erp]
  exact nonnegCoeffs_pow erR_nonneg k j

theorem erp_abs_le (k n : ℕ) : |erp k n| * 10^n ≤ (18^5*19^7*20^2*22^12 : ℤ)^k := by
  have hnn : 0 ≤ (erR ^ k).coeff n := nonnegCoeffs_pow erR_nonneg k n
  have habs : |erp k n| = (erR ^ k).coeff n := by
    calc |erp k n| = |(-1) ^ n * erp k n| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ = (erR ^ k).coeff n := by rw [neg_pow_mul_erp, abs_of_nonneg hnn]
  rw [habs, ← erR_eval_ten, ← eval_pow]
  have hq : (erR ^ k).natDegree < max ((erR ^ k).natDegree + 1) (n + 1) :=
    lt_max_of_lt_left (Nat.lt_succ_self _)
  rw [eval_eq_sum_range' hq]
  exact Finset.single_le_sum (f := fun i => (erR ^ k).coeff i * 10 ^ i)
    (fun i _ => mul_nonneg (nonnegCoeffs_pow erR_nonneg k i) (by positivity))
    (Finset.mem_range.mpr (lt_max_of_lt_right (Nat.lt_succ_self _)))
