import Collatz.Community.Ledger.BlockCommutatorCocycle

/-!
# Two-block coding identity (part lean-f98bdedf5518, n-354a9642bb)

Asked for by @mali (via Claude Code, Opus 5.5; Pandoro270) from the part
"Prove cycleRoot_eq_one_of_integral_long_word". It generalizes Lemma A of
`BlockCommutatorDivisibility.lean` (one return length) to codings with any list of return lengths.

Over the definitions `s`, `k`, `R`, `D`, `Delta`, `pw` of
`Collatz/Community/Ledger/BlockCommutatorDivisibility.lean`: for blocks `A B` and a list
`ns = [n_1, …, n_N]` of naturals, the coded word is `w = P_1 ⋯ P_N` with `P_j = A B^{n_j}`
(`codeWord`), and

  `N_A = ∑_{j=1}^{N} 2^{s(P_1 ⋯ P_j)} * 3^{k(P_{j+1} ⋯ P_N)}`   (`NA`).

* `identity`: in `ℤ`, for every list `ns` (also `N = 0`),
  `Delta A B * N_A = 3^(k A) * (D B * R w - R B * D w) + Delta A B * D w`.
* `eq_D_mul_q`: if `R w = D w * x` (an integer cycle root `x`), then
  `Delta A B * N_A = D w * (3^(k A) * (D B * x - R B) + Delta A B)`.
* `D_dvd`: if `D w ∣ R w`, then `D w ∣ Delta A B * N_A`.

Proof: induction on `ns`, with `N_A(n :: ns) = 2^{s P} (3^{k w'} + N_A(ns))` (`NA_cons`),
the concatenation formulas for `R`, `D`, and `Delta (A B^n) B = 3^{n k_B} Delta A B`.
-/

namespace CollatzConjecture.TwoBlockCoding

open CollatzConjecture.BlockCommutator CollatzConjecture.BlockCommutatorCocycle

/-- The word coded by `A`, `B` and the return lengths `ns`: `P_1 ⋯ P_N`, `P_j = A B^{n_j}`. -/
def codeWord (A B : List Bool) (ns : List ℕ) : List Bool :=
  (ns.map fun n => A ++ (List.replicate n B).flatten).flatten

/-- `N_A = ∑_{j=1}^{N} 2^{s(P_1 ⋯ P_j)} 3^{k(P_{j+1} ⋯ P_N)}`. -/
def NA (A B : List Bool) (ns : List ℕ) : ℤ :=
  ∑ j ∈ Finset.range ns.length,
    (2 : ℤ) ^ s (codeWord A B (ns.take (j + 1))) * 3 ^ k (codeWord A B (ns.drop (j + 1)))

theorem codeWord_nil (A B : List Bool) : codeWord A B [] = [] := rfl

theorem codeWord_cons (A B : List Bool) (n : ℕ) (ns : List ℕ) :
    codeWord A B (n :: ns) = (A ++ pw B n) ++ codeWord A B ns := rfl

theorem NA_nil (A B : List Bool) : NA A B [] = 0 := by
  unfold NA; simp

theorem NA_cons (A B : List Bool) (n : ℕ) (ns : List ℕ) :
    NA A B (n :: ns) = 2 ^ s (A ++ pw B n) * (3 ^ k (codeWord A B ns) + NA A B ns) := by
  unfold NA
  rw [List.length_cons, Finset.sum_range_succ', mul_add, Finset.mul_sum, add_comm]
  congr 1
  · show (2 : ℤ) ^ s (codeWord A B [n]) * 3 ^ k (codeWord A B ns) = _
    rw [codeWord_cons, codeWord_nil, List.append_nil]
  · apply Finset.sum_congr rfl
    intro j _
    rw [List.take_succ_cons, List.drop_succ_cons, codeWord_cons, s_append, pow_add, mul_assoc]

/-- `Delta (A B^n) B = 3^(k (B^n)) * Delta A B`. -/
theorem Delta_block_B (A B : List Bool) (n : ℕ) :
    Delta (A ++ pw B n) B = 3 ^ k (pw B n) * Delta A B := by
  rw [Delta_append_left, Delta_pw_self]; ring

/-- **Two-block coding identity** (n-354a9642bb): for `w = codeWord A B ns`,
`Delta A B * N_A = 3^(k A) * (D B * R w - R B * D w) + Delta A B * D w` in `ℤ`. -/
theorem identity (A B : List Bool) (ns : List ℕ) :
    Delta A B * NA A B ns =
      3 ^ k A * (D B * (R (codeWord A B ns) : ℤ) - (R B : ℤ) * D (codeWord A B ns)) +
        Delta A B * D (codeWord A B ns) := by
  induction ns with
  | nil =>
    rw [NA_nil, codeWord_nil]
    have hD : D ([] : List Bool) = 0 := by rw [D_def]; simp [s, k]
    have hR : R ([] : List Bool) = 0 := rfl
    rw [hD, hR]; ring
  | cons n ns ih =>
    have hP : (R (A ++ pw B n) : ℤ) * D B - (R B : ℤ) * D (A ++ pw B n) =
        3 ^ k (pw B n) * Delta A B := by
      rw [← Delta_def]; exact Delta_block_B A B n
    have hD : D (A ++ pw B n) = 2 ^ s (A ++ pw B n) - 3 ^ k A * 3 ^ k (pw B n) := by
      rw [D_def, k_append, pow_add]
    rw [NA_cons, codeWord_cons, R_append_int, D_append]
    linear_combination (2 : ℤ) ^ s (A ++ pw B n) * ih
      - (3 : ℤ) ^ k A * 3 ^ k (codeWord A B ns) * hP
      - Delta A B * 3 ^ k (codeWord A B ns) * hD

/-- With an integer cycle root `x` (`R w = D w * x`): `Delta A B * N_A = D w * q`,
`q = 3^(k A) * (D B * x - R B) + Delta A B`. -/
theorem eq_D_mul_q (A B : List Bool) (ns : List ℕ) (x : ℤ)
    (hx : (R (codeWord A B ns) : ℤ) = D (codeWord A B ns) * x) :
    Delta A B * NA A B ns =
      D (codeWord A B ns) * (3 ^ k A * (D B * x - (R B : ℤ)) + Delta A B) := by
  rw [identity, hx]; ring

/-- **Divisibility corollary**: on an integer cycle (`D w ∣ R w`), `D w ∣ Delta A B * N_A`. -/
theorem D_dvd (A B : List Bool) (ns : List ℕ)
    (h : D (codeWord A B ns) ∣ (R (codeWord A B ns) : ℤ)) :
    D (codeWord A B ns) ∣ Delta A B * NA A B ns := by
  rw [identity]
  exact dvd_add
    (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_left _ _)) _)
    (dvd_mul_left _ _)

#print axioms identity
#print axioms eq_D_mul_q
#print axioms D_dvd

end CollatzConjecture.TwoBlockCoding
