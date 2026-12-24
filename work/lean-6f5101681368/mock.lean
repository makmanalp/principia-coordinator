import Mathlib

namespace CollatzConjecture
def shortcutStep (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2
def shortcutOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => shortcutOddCount k (shortcutStep n) + if Even n then 0 else 1
theorem shortcutStep_two_mul (n : ℕ) : shortcutStep (2 * n) = n := by
  unfold shortcutStep; simp
theorem shortcutStep_two_mul_add_one (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  unfold shortcutStep
  rw [if_neg (by simp [Nat.even_add_one])]; omega
end CollatzConjecture

namespace CollatzConjecture.FirstTieTriangularInjection
def pref {J : ℕ} (A : Finset (Fin J)) (i : ℕ) : Finset (Fin J) := A.filter fun k => k.val < i
def wt {J : ℕ} (A : Finset (Fin J)) (i : ℕ) : ℕ := (pref A i).card
structure TriangularPair (J : ℕ) where
  toFun : Finset (Fin J) → Finset (Fin J)
  invFun : Finset (Fin J) → Finset (Fin J)
  left_inv : ∀ A, invFun (toFun A) = A
  right_inv : ∀ A, toFun (invFun A) = A
  pref_toFun : ∀ A B i, pref A i = pref B i → pref (toFun A) i = pref (toFun B) i
  pref_invFun : ∀ A B i, pref A i = pref B i → pref (invFun A) i = pref (invFun B) i
@[reducible]
def tie {J : ℕ} (T : TriangularPair J) (d : ℕ) (A : Finset (Fin J)) (i : ℕ) : Prop :=
  d + wt A i = wt (T.toFun A) i
theorem tying_card_le_choose {J s d : ℕ} (T : TriangularPair J)
    (𝒜 : Finset (Finset (Fin J)))
    (h𝒜 : ∀ A ∈ 𝒜, A.card = s ∧ ∃ i, i ≤ J ∧ tie T d A i) :
    𝒜.card ≤ Nat.choose J (s + d) := sorry
end CollatzConjecture.FirstTieTriangularInjection
