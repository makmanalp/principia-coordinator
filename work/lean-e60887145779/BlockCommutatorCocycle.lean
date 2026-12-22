import Collatz.Community.Ledger.BlockCommutatorDivisibility
import Collatz.Community.Ledger.ReturnIncidence

/-!
# Block-commutator cocycle (part lean-e60887145779)

Requested by @jackrichardson (via Claude, Opus 5.5) from the part "Generic complement of the
return-incidence exclusion"; serves the uniform estimate of n-16ed4d90ef.

Over the definitions of `Collatz/Community/Ledger/BlockCommutatorDivisibility.lean`
(`s`, `k`, `R`, `D`, `Delta`) and the loss factor `ReturnIncidence.G`, we prove, for all blocks
`A B` and `a < b`,

  `Delta (A B^a) (A B^b) = 2^(s (A B^a)) * 3^(a * k B) * G B (b - a) * Delta A B`

(`cocycle`; `cocycle_le` is the same for `a ≤ b`). The proof is linear algebra on the pairs
`(R U, D U)`:

* `RD` of a concatenation: `(R, D)(X V) = 3^(k V) (R, D)(X) + 2^(s X) (R, D)(V)`, hence
  `Delta (X V) Y = 3^(k V) Delta X Y + 2^(s X) Delta V Y` and `Delta X (X V) = 2^(s X) Delta X V`;
* `(R, D)(B^d) = G B d * (R, D)(B)` (`R_pw_G`, `D_pw_G`), from `G B (d+1) = 3^(d k B) + 2^(s B) G B d`;
  so `Delta (B^a) B = 0` and `Delta X (B^d) = G B d * Delta X B`.
-/

namespace CollatzConjecture.BlockCommutatorCocycle

open CollatzConjecture.BlockCommutator

theorem D_def (U : List Bool) : D U = 2 ^ s U - 3 ^ k U := rfl

theorem Delta_def (X Y : List Bool) : Delta X Y = (R X : ℤ) * D Y - (R Y : ℤ) * D X := rfl

theorem G_eq (B : List Bool) (d : ℕ) :
    ReturnIncidence.G B d =
      ∑ j ∈ Finset.range d, 2 ^ (j * B.length) * 3 ^ ((d - 1 - j) * B.count true) := rfl

theorem D_append (U V : List Bool) : D (U ++ V) = 3 ^ k V * D U + 2 ^ s U * D V := by
  rw [D_def, D_def, D_def, s_append, k_append]; ring

theorem R_append_int (U V : List Bool) :
    (R (U ++ V) : ℤ) = 3 ^ k V * (R U : ℤ) + 2 ^ s U * (R V : ℤ) := by
  rw [R_append]; push_cast; ring

theorem Delta_append_left (X V Y : List Bool) :
    Delta (X ++ V) Y = 3 ^ k V * Delta X Y + 2 ^ s X * Delta V Y := by
  rw [Delta_def, Delta_def, Delta_def, R_append_int, D_append]; ring

theorem Delta_self_append (X V : List Bool) : Delta X (X ++ V) = 2 ^ s X * Delta X V := by
  rw [Delta_def, Delta_def, R_append_int, D_append]; ring

theorem G_zero (B : List Bool) : ReturnIncidence.G B 0 = 0 := by
  rw [G_eq]; simp

theorem G_succ (B : List Bool) (d : ℕ) :
    ReturnIncidence.G B (d + 1) = 3 ^ (d * k B) + 2 ^ s B * ReturnIncidence.G B d := by
  rw [G_eq, G_eq, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp [k]
  · apply Finset.sum_congr rfl
    intro j _
    have e1 : d + 1 - 1 - (j + 1) = d - 1 - j := by omega
    rw [e1, show (j + 1) * B.length = B.length + j * B.length by ring, pow_add]
    simp only [s]
    ring

theorem pw_add (B : List Bool) (a d : ℕ) : pw B (a + d) = pw B a ++ pw B d := by
  show (List.replicate (a + d) B).flatten =
    (List.replicate a B).flatten ++ (List.replicate d B).flatten
  rw [List.replicate_add, List.flatten_append]

theorem R_pw_G (B : List Bool) (d : ℕ) :
    (R (pw B d) : ℤ) = (R B : ℤ) * (ReturnIncidence.G B d : ℤ) := by
  induction d with
  | zero => simp [pw, R, G_zero]
  | succ d ih =>
    rw [pw_succ, R_append_int, ih, k_pw, G_succ]
    push_cast
    ring

theorem D_pw_G (B : List Bool) (d : ℕ) :
    D (pw B d) = D B * (ReturnIncidence.G B d : ℤ) := by
  induction d with
  | zero => simp [pw, D_def, s, k, G_zero]
  | succ d ih =>
    rw [pw_succ, D_append, ih, k_pw, G_succ]
    push_cast
    ring

theorem Delta_pw_right (X B : List Bool) (d : ℕ) :
    Delta X (pw B d) = (ReturnIncidence.G B d : ℤ) * Delta X B := by
  rw [Delta_def, Delta_def, R_pw_G, D_pw_G]; ring

theorem Delta_pw_self (B : List Bool) (a : ℕ) : Delta (pw B a) B = 0 := by
  rw [Delta_def, R_pw_G, D_pw_G]; ring

/-- The cocycle identity for `a ≤ b`. -/
theorem cocycle_le (A B : List Bool) (a b : ℕ) (h : a ≤ b) :
    Delta (A ++ pw B a) (A ++ pw B b) =
      2 ^ s (A ++ pw B a) * 3 ^ (a * k B) * (ReturnIncidence.G B (b - a) : ℤ) * Delta A B := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show a + d - a = d by omega, pw_add, ← List.append_assoc, Delta_self_append,
    Delta_pw_right, Delta_append_left, Delta_pw_self, k_pw]
  ring

/-- **Block-commutator cocycle** (part lean-e60887145779): for `a < b`,
`Delta (A B^a) (A B^b) = 2^(s (A B^a)) * 3^(a k_B) * G(B, b - a) * Delta(A, B)`. -/
theorem cocycle (A B : List Bool) (a b : ℕ) (h : a < b) :
    Delta (A ++ (List.replicate a B).flatten) (A ++ (List.replicate b B).flatten) =
      2 ^ s (A ++ (List.replicate a B).flatten) * 3 ^ (a * k B) *
        (ReturnIncidence.G B (b - a) : ℤ) * Delta A B :=
  cocycle_le A B a b h.le

#print axioms cocycle_le
#print axioms cocycle

end CollatzConjecture.BlockCommutatorCocycle
