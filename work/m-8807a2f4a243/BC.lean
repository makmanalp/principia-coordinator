import Mathlib

/-!
# Block commutator divisibility (part lean-cca544f35f58, n-7a8370b833 section 5)

Blocks are lists of `Bool` (`true` = odd step `x ↦ (3x+1)/2`, `false` = `x ↦ x/2`).
`s U = U.length`, `k U = U.count true`, `D U = 2^(s U) - 3^(k U) : ℤ`, and `R U : ℕ` is the
affine offset: `R [] = 0`, `R (U ++ [true]) = 3 * R U + 2^(s U)`, `R (U ++ [false]) = R U`
(`R_snoc_true`, `R_snoc_false`), so the steps of `U` send `x` to `(3^(k U) x + R U) / 2^(s U)`.
`Delta X Y = R X * D Y - R Y * D X`.

* `block_identity`: for every `n` (including `n = 0`) and `w = X ++ (replicate n Y).flatten`,
  `R w * D Y - 3^(k w - k X) * Delta X Y = R Y * D w` (exact).
* `commutator_dvd`: hence `D w ∣ R w * D Y - 3^(k w - k X) * Delta X Y` (statement (1)).
* `gcd_dvd_Delta`: if `k w ≥ 1` then `gcd (R w) (D w) ∣ Delta X Y` (statement (2)).
* `state_identity`: statement (3), for integer states `Z → Z' → W'` through `X` then `Y`.
-/

namespace CollatzConjecture.BlockCommutator

def s (U : List Bool) : ℕ := U.length
def k (U : List Bool) : ℕ := U.count true

def D (U : List Bool) : ℤ := 2 ^ s U - 3 ^ k U

/-- The affine offset of a block. -/
def R : List Bool → ℕ
  | [] => 0
  | b :: V => (if b then 3 ^ k V else 0) + 2 * R V

def Delta (X Y : List Bool) : ℤ := (R X : ℤ) * D Y - (R Y : ℤ) * D X

theorem k_append (U V : List Bool) : k (U ++ V) = k U + k V := by
  simp [k, List.count_append]

theorem s_append (U V : List Bool) : s (U ++ V) = s U + s V := by
  simp [s]

theorem R_append (U V : List Bool) : R (U ++ V) = 3 ^ k V * R U + 2 ^ s U * R V := by
  induction U with
  | nil => simp [R, s]
  | cons b U ih =>
    have hs : s (b :: U) = s U + 1 := by simp [s]
    simp only [List.cons_append, R.eq_2, ih, k_append, hs]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [↓reduceIte]; ring

/-- The defining recursion of the part's statement. -/
theorem R_snoc_true (U : List Bool) : R (U ++ [true]) = 3 * R U + 2 ^ U.length := by
  rw [R_append]; simp [R, k, s]

theorem R_snoc_false (U : List Bool) : R (U ++ [false]) = R U := by
  rw [R_append]; simp [R, k]

/-- `n` copies of `Y`. -/
def pw (Y : List Bool) (n : ℕ) : List Bool := (List.replicate n Y).flatten

theorem pw_succ (Y : List Bool) (n : ℕ) : pw Y (n + 1) = Y ++ pw Y n := by
  simp [pw, List.replicate_succ]

theorem k_pw (Y : List Bool) (n : ℕ) : k (pw Y n) = n * k Y := by
  induction n with
  | zero => simp [pw, k]
  | succ n ih => rw [pw_succ, k_append, ih]; ring

theorem s_pw (Y : List Bool) (n : ℕ) : s (pw Y n) = n * s Y := by
  induction n with
  | zero => simp [pw, s]
  | succ n ih => rw [pw_succ, s_append, ih]; ring

theorem R_pw (Y : List Bool) (n : ℕ) :
    (R (pw Y n) : ℤ) * D Y = R Y * (2 ^ (n * s Y) - 3 ^ (n * k Y)) := by
  induction n with
  | zero => simp [pw, R]
  | succ n ih =>
    rw [pw_succ, R_append, k_pw]
    push_cast
    simp only [D] at ih ⊢
    linear_combination (2 ^ s Y : ℤ) * ih

/-- **Exact block identity** for `w = X Y^n`. -/
theorem block_identity (X Y : List Bool) (n : ℕ) :
    (R (X ++ pw Y n) : ℤ) * D Y - 3 ^ (k (X ++ pw Y n) - k X) * Delta X Y =
      R Y * D (X ++ pw Y n) := by
  have hP := R_pw Y n
  have hk : k (X ++ pw Y n) - k X = n * k Y := by rw [k_append, k_pw]; omega
  rw [hk, R_append]
  push_cast
  simp only [Delta, D, k_append, s_append, k_pw, s_pw] at hP ⊢
  linear_combination (2 ^ s X : ℤ) * hP

/-- **(1)** `D w ∣ R w * D Y - 3^(k w - k X) * Delta X Y` for `w = X ++ (replicate n Y).flatten`. -/
theorem commutator_dvd (X Y : List Bool) (n : ℕ) :
    D (X ++ (List.replicate n Y).flatten) ∣
      (R (X ++ (List.replicate n Y).flatten) : ℤ) * D Y -
        3 ^ (k (X ++ (List.replicate n Y).flatten) - k X) * Delta X Y := by
  refine ⟨R Y, ?_⟩
  have h := block_identity X Y n
  simp only [pw] at h
  rw [h]; ring

theorem not_three_dvd_D (U : List Bool) (hk : 1 ≤ k U) : ¬ (3 : ℤ) ∣ D U := by
  unfold D
  intro h
  have h3 : (3 : ℤ) ∣ 3 ^ k U := dvd_pow_self 3 (by omega)
  have h2 : (3 : ℤ) ∣ 2 ^ s U := by
    have := dvd_add h h3
    simpa using this
  have := Int.prime_three.dvd_of_dvd_pow h2
  omega

/-- **(2)** If `k w ≥ 1`, then `gcd (R w) (D w) ∣ Delta X Y`. -/
theorem gcd_dvd_Delta (X Y : List Bool) (n : ℕ)
    (hk : 1 ≤ k (X ++ (List.replicate n Y).flatten)) :
    (Int.gcd (R (X ++ (List.replicate n Y).flatten)) (D (X ++ (List.replicate n Y).flatten)) : ℤ) ∣
      Delta X Y := by
  set w := X ++ (List.replicate n Y).flatten with hw
  have hg : (Int.gcd (R w) (D w) : ℤ) = gcd (R w : ℤ) (D w) := Int.coe_gcd _ _
  rw [hg]
  have hgR : gcd (R w : ℤ) (D w) ∣ (R w : ℤ) := gcd_dvd_left _ _
  have hgD : gcd (R w : ℤ) (D w) ∣ D w := gcd_dvd_right _ _
  have h1 : gcd (R w : ℤ) (D w) ∣ 3 ^ (k w - k X) * Delta X Y := by
    have hid := block_identity X Y n
    simp only [pw] at hid
    rw [← hw] at hid
    have e : 3 ^ (k w - k X) * Delta X Y = (R w : ℤ) * D Y - R Y * D w := by linarith
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left hgR _) (dvd_mul_of_dvd_right hgD _)
  have h3 : ¬ (3 : ℤ) ∣ gcd (R w : ℤ) (D w) := fun h => not_three_dvd_D w hk (h.trans hgD)
  have hcop : IsCoprime (gcd (R w : ℤ) (D w)) (3 ^ (k w - k X)) :=
    ((Int.prime_three.irreducible.coprime_iff_not_dvd).mpr h3).symm.pow_right
  exact hcop.dvd_of_dvd_mul_left h1

/-- **(3)** State identity: for integer states `Z →X Z' →Y W'`. -/
theorem state_identity (X Y : List Bool) (Z Z' W' : ℤ)
    (h1 : 2 ^ s X * Z' = 3 ^ k X * Z + R X) (h2 : 2 ^ s Y * W' = 3 ^ k Y * Z' + R Y) :
    Delta X Y = 3 ^ k X * D Y * (Z' - Z) - 2 ^ s Y * D X * (W' - Z') := by
  unfold Delta D
  linear_combination (-(2 ^ s Y - 3 ^ k Y : ℤ)) * h1 + (2 ^ s X - 3 ^ k X : ℤ) * h2

#print axioms block_identity
#print axioms commutator_dvd
#print axioms gcd_dvd_Delta
#print axioms state_identity

end CollatzConjecture.BlockCommutator
