import Mathlib

/-!
# Two-level block rotation: no adjacent 7-blocks and the pair counts

Pure arithmetic on naturals. For `K S : ℕ` with `19 * K < 12 * S` and `5 * S < 8 * K` put
`M := 2 * S - 3 * K` and `ρ := 8 * K - 5 * S`. A block end `j < M` is *long* (a `1212122`
block in Lemma R, `TwoLevelBlockRotation`) when `M - ρ ≤ j`, and the previous block end is
`prev j = (j + ρ) % M`. No two consecutive blocks are long, and the pair counts are
`M - 2ρ` (short, short), `ρ` (long), `ρ` (short, then long previous).

Pair-frequency input of Theorem A' in n-bc4f34192c (by Dingus198).
-/

namespace CollatzConjecture.TwoLevelBlockPairs

/-- Block end `j` is long: `M - ρ ≤ j`. -/
def long (K S j : ℕ) : Prop := 2 * S - 3 * K - (8 * K - 5 * S) ≤ j

instance (K S j : ℕ) : Decidable (long K S j) := inferInstanceAs (Decidable (_ ≤ _))

/-- The previous block end `prev j = (j + ρ) % M`. -/
def prev (K S j : ℕ) : ℕ := (j + (8 * K - 5 * S)) % (2 * S - 3 * K)

private theorem prev_cases {K S j : ℕ} (hK : 19 * K < 12 * S) (hS : 5 * S < 8 * K)
    (hj : j < 2 * S - 3 * K) :
    (j + (8 * K - 5 * S) < 2 * S - 3 * K ∧ prev K S j = j + (8 * K - 5 * S)) ∨
    (2 * S - 3 * K ≤ j + (8 * K - 5 * S) ∧
      prev K S j = j + (8 * K - 5 * S) - (2 * S - 3 * K)) := by
  unfold prev
  by_cases h : j + (8 * K - 5 * S) < 2 * S - 3 * K
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- (a) `0 < ρ` and `2 ρ < M`. -/
theorem rho_pos_two_rho_lt {K S : ℕ} (hK : 19 * K < 12 * S) (hS : 5 * S < 8 * K) :
    0 < 8 * K - 5 * S ∧ 2 * (8 * K - 5 * S) < 2 * S - 3 * K := by
  omega

/-- (b) No two consecutive long blocks. -/
theorem not_long_and_long_prev {K S : ℕ} (hK : 19 * K < 12 * S) (hS : 5 * S < 8 * K)
    (j : ℕ) (hj : j < 2 * S - 3 * K) : ¬ (long K S j ∧ long K S (prev K S j)) := by
  unfold long
  rcases prev_cases hK hS hj with ⟨_, e⟩ | ⟨_, e⟩ <;> omega

/-- (c) The number of `j < M` with `j` and `prev j` both short is `M - 2 ρ`. -/
theorem card_short_short {K S : ℕ} (hK : 19 * K < 12 * S) (hS : 5 * S < 8 * K) :
    ((Finset.range (2 * S - 3 * K)).filter
        (fun j => ¬ long K S j ∧ ¬ long K S (prev K S j))).card =
      (2 * S - 3 * K) - 2 * (8 * K - 5 * S) := by
  have : (Finset.range (2 * S - 3 * K)).filter
        (fun j => ¬ long K S j ∧ ¬ long K S (prev K S j)) =
      Finset.Ico 0 ((2 * S - 3 * K) - 2 * (8 * K - 5 * S)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    unfold long
    by_cases hj : j < 2 * S - 3 * K
    · rcases prev_cases hK hS hj with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
    · omega
  rw [this, Nat.card_Ico]
  omega

/-- (d) The number of long `j < M` is `ρ`, and the block before a long block is short. -/
theorem card_long {K S : ℕ} (hK : 19 * K < 12 * S) (hS : 5 * S < 8 * K) :
    ((Finset.range (2 * S - 3 * K)).filter (fun j => long K S j)).card = 8 * K - 5 * S ∧
      ∀ j < 2 * S - 3 * K, long K S j → ¬ long K S (prev K S j) := by
  refine ⟨?_, fun j hj hl hp => not_long_and_long_prev hK hS j hj ⟨hl, hp⟩⟩
  have : (Finset.range (2 * S - 3 * K)).filter (fun j => long K S j) =
      Finset.Ico (2 * S - 3 * K - (8 * K - 5 * S)) (2 * S - 3 * K) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    unfold long
    omega
  rw [this, Nat.card_Ico]
  omega

/-- (e) The number of short `j < M` whose previous block is long is `ρ`. -/
theorem card_short_long {K S : ℕ} (hK : 19 * K < 12 * S) (hS : 5 * S < 8 * K) :
    ((Finset.range (2 * S - 3 * K)).filter
        (fun j => ¬ long K S j ∧ long K S (prev K S j))).card = 8 * K - 5 * S := by
  have : (Finset.range (2 * S - 3 * K)).filter
        (fun j => ¬ long K S j ∧ long K S (prev K S j)) =
      Finset.Ico ((2 * S - 3 * K) - 2 * (8 * K - 5 * S)) (2 * S - 3 * K - (8 * K - 5 * S)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    unfold long
    by_cases hj : j < 2 * S - 3 * K
    · rcases prev_cases hK hS hj with ⟨_, e⟩ | ⟨_, e⟩ <;> omega
    · omega
  rw [this, Nat.card_Ico]
  omega

end CollatzConjecture.TwoLevelBlockPairs
