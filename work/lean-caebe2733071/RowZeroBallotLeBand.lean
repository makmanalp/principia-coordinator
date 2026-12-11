import Collatz.Community.Ledger.RowZeroBallotConvolution
import Collatz.Community.Ledger.RegistryRowZeroWordCount

/-! The ballot count `M L` of `RowZeroBallotConvolution` is at most the number of
row-zero parents `#rowZeroBand L` (part lean-caebe2733071, item (c) of
lean-b7855460a1d6). The map `x ↦ bits (L-2) x` is injective on the dyadic shell and
sends each counted word to a `Denominator (L-2)` word; then
`RegistryRowZeroWordCount.denominator_count` applies. -/
namespace CollatzConjecture.RowZeroBallotLeBand

open Finset FullHorizonOccupancy RegistryPhysicalWords ParityCylinder
  RegistryRowZeroWordCount RowZeroBallotConvolution

theorem bits_inj_shell {m x y : ℕ} (hx : x ∈ Ico (2^m) (2^(m+1)))
    (hy : y ∈ Ico (2^m) (2^(m+1))) (e : bits m x = bits m y) : x = y := by
  have c := code_of_bits e
  have r := (parityCode_eq_iff_mod_eq m (parityCode m y)
    ⟨y % 2^m, Nat.mod_lt _ (by positivity)⟩ (parityCode_mod_pow m y) x).mp c
  rw [mem_Ico] at hx hy
  have h2 : 2^(m+1) = 2*2^m := by rw [pow_succ]; ring
  have ex : x % 2^m = x - 2^m := by
    rw [Nat.mod_eq_sub_mod hx.1, Nat.mod_eq_of_lt (by omega)]
  have ey : y % 2^m = y - 2^m := by
    rw [Nat.mod_eq_sub_mod hy.1, Nat.mod_eq_of_lt (by omega)]
  change x % 2^m = y % 2^m at r
  omega

theorem six_of_counts (w : List Bool) (hl : w.length = 6)
    (h : ∀ i, 0 < i → i ≤ 6 → (w.take i).count true = i - if 4 ≤ i then 1 else 0) :
    w = bits 6 39 := by
  rw [six_bits]
  have h1 := h 1 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  clear h
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, t⟩⟩⟩⟩⟩⟩⟩
  all_goals (try simp at hl)
  revert h1 h2 h3 h4 h5 h6
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem card_le_of_words {m : ℕ} (hm : 6 ≤ m) (S : Finset ℕ)
    (shell : ∀ x ∈ S, x ∈ Ico (2^m) (2^(m+1)))
    (den : ∀ x ∈ S, Denominator m (bits m x)) :
    S.card ≤ (rowZeroBand (m+2)).card := by
  classical
  rw [← Finset.card_image_of_injOn (f := bits m)
    (fun x hx y hy e => bits_inj_shell (shell x hx) (shell y hy) e)]
  exact denominator_count hm _ (fun w hw => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    exact den x hx)

theorem M_le_rowZero (L : ℕ) (hL : 8 ≤ L) : M L ≤ (rowZeroBand L).card := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L-2, by omega⟩
  have hm : 6 ≤ m := by omega
  rw [(counts_eq_cards 0 (m+2)).2.2, Nat.add_sub_cancel]
  apply card_le_of_words hm
  · intro x hx
    exact (mem_filter.mp hx).1
  · intro x hx
    obtain ⟨_, hpre, hterm⟩ := mem_filter.mp hx
    refine ⟨bits_length _ _, ?_, ?_, ?_⟩
    · rw [take_bits hm]
      apply six_of_counts _ (bits_length _ _)
      intro i hi hi6
      rw [take_bits hi6, bits_count]
      exact (hpre i hi (by omega)).2 hi6
    · intro i hi
      rw [prefix_count hi]
      rcases Nat.eq_zero_or_pos i with rfl | ip
      · rw [pow_zero]
        exact Nat.one_le_pow _ _ (by decide)
      · exact (hpre i ip hi).1.le
    · rw [bits_count, show m + 5 = m + 2 + 3 by omega]
      exact hterm

end CollatzConjecture.RowZeroBallotLeBand
