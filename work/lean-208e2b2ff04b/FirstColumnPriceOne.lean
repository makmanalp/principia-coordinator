import Collatz.Ledger.PowerPairedLogFirst
import Collatz.Community.Ledger.TriplingSparseWitness

/-!
# FirstColumn: price one is the Mersenne case (card S52 split)

Formalizes n-202dc779a4 §1 (B) (Pandoro193, on @anton's card S52): at the first
column of `strict_pair`, the toll is one exactly when some Mersenne value `2^j - 1`
is rejected; at price one the column has `4t+1 = 3^k`, `k` even, `2^(k+1) - 1` is the
least rejected Mersenne value, and every `3^b - 1` with `1 ≤ b ≤ k` is accepted.
-/

namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U)
open PowerLeftRay (iterate)

variable {s : Data} {t k : ℕ}

theorem FirstColumn.price_one_iff (f : FirstColumn s t k) (d : U s) :
    toll t = 1 ↔ ∃ j, 0 < j ∧ ¬ s.P (2^j - 1) := by
  constructor
  · intro h
    refine ⟨k+1, by omega, ?_⟩
    have := (FirstColumn.physical f).2.1
    rw [h, mul_one] at this
    exact this
  · rintro ⟨j, hj, hb⟩
    have hp : 0 < 2^j - 1 := by
      have : 2 ≤ 2^j := by
        calc 2 = 2^1 := by norm_num
          _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj
      omega
    have e : 2^j - 1 + 1 = 2^j * 1 := by
      have : 1 ≤ 2^j := Nat.one_le_two_pow
      omega
    have le := f.toLowest.twos d hp hb e
    have := toll_pos t
    omega

theorem FirstColumn.price_one_shape (f : FirstColumn s t k) (h : toll t = 1) :
    4*t+1 = 3^k ∧ k % 2 = 0 ∧ ¬ s.P (2^(k+1) - 1) ∧
      ∀ j, 0 < j → j ≤ k → s.P (2^j - 1) := by
  have sc : 4*t+1 = 3^k := by
    have := f.scale
    rw [h, mul_one] at this
    exact this
  refine ⟨sc, ?_, ?_, ?_⟩
  · by_contra hk
    obtain ⟨m, rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2, by omega⟩
    have h9 : (3:ℕ)^(2*m+1) % 4 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    omega
  · have := (FirstColumn.physical f).2.1
    rw [h, mul_one] at this
    exact this
  · intro j hj hjk
    by_contra hb
    have hp : 0 < 2^j - 1 := by
      have : 2 ≤ 2^j := by
        calc 2 = 2^1 := by norm_num
          _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj
      omega
    have e : 2^j - 1 + 1 = 2^j * toll t := by
      have : 1 ≤ 2^j := Nat.one_le_two_pow
      rw [h]
      omega
    have := f.first _ _ hp hb e
    omega

theorem FirstColumn.price_one_three (f : FirstColumn s t k) (d : U s) (h : toll t = 1) :
    ∀ b, 0 < b → b ≤ k → s.P (3^b - 1) := by
  intro b hb hbk
  have hm := (FirstColumn.price_one_shape f h).2.2.2 b hb hbk
  have tw := TriplingSparseWitness.tower b 1 (by norm_num)
  rw [mul_one, mul_one] at tw
  rw [← tw]
  exact (iterate d.frame.inv b (2^b - 1)).mp hm

#print axioms FirstColumn.price_one_iff
#print axioms FirstColumn.price_one_shape
#print axioms FirstColumn.price_one_three
end CollatzConjecture.PowerPairedPropagation
