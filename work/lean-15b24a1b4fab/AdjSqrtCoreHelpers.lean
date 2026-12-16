import Collatz.Community.Ledger.AffineCriterionBase
import Collatz.Community.Ledger.FairLowBits

/-!
# Label-blind helpers for the adjacent-change square-root core

Helpers for part lean-15b24a1b4fab (the core of `collatz_of_adjChanges_sqrt_saving`,
part m-d609fdcf20e2; paper route @anton n-221245c85d pp. 2, 4, 5, finite-grid form in
@matthewhart n-68676185e9 Part IV). Everything here holds for an arbitrary label
`g : ℕ → Bool`; nothing is specialised to `reachesOneBool`.

* `finDefect_even`, `finDefect_odd`: `g v = g (2v)` and `g (3v+2) = g (2v+1)` above the
  defect bound (step (b): every factor 3 is paid for by the two branch identities).
* `finDefect_terras`: with `FinDefect g D₀` and `D₀ ≤ m`,
  `g (2^n m + r) = g (3^(oddCount n r) m + T^n r)` (step (a), from `FairLowBits.terras`).
* `exists_adj_change`, `card_ne_shift_le`: the charging count
  `#{x ∈ [a,b) : g x ≠ g (x+d)} ≤ d · #{y ∈ [a,b+d) : g y ≠ g (y+1)}`, which turns the
  adjacent-change hypothesis into a bound for shifts by `d`.

This alone proves neither `noNontrivialCycle` nor `noDivergentOrbit`.
-/

namespace CollatzConjecture.AdjSqrtCore

open Finset Function CollatzConjecture.AffineCriterion

/-- Even branch of a label with finitely many defects: `g v = g (2v)` once `D₀ ≤ 2v`. -/
theorem finDefect_even {g : ℕ → Bool} {D₀ : ℕ} (h : FinDefect g D₀) {v : ℕ}
    (hv : D₀ ≤ 2 * v) : g v = g (2 * v) := by
  have h1 := h (2 * v) hv
  rwa [FairLowBits.step_two_mul] at h1

/-- Odd branch: `g (3v+2) = g (2v+1)` once `D₀ ≤ 2v+1`. -/
theorem finDefect_odd {g : ℕ → Bool} {D₀ : ℕ} (h : FinDefect g D₀) {v : ℕ}
    (hv : D₀ ≤ 2 * v + 1) : g (3 * v + 2) = g (2 * v + 1) := by
  have h1 := h (2 * v + 1) hv
  rwa [FairLowBits.step_two_mul_add_one] at h1

/-- Terras shift for a label with finitely many defects: on the residue class `r` mod `2^n`,
above the defect bound, `g` at `2^n m + r` equals `g` at `3^(oddCount n r) m + T^n r`. -/
theorem finDefect_terras {g : ℕ → Bool} {D₀ : ℕ} (h : FinDefect g D₀) (n m r : ℕ)
    (hm : D₀ ≤ m) :
    g (2 ^ n * m + r) = g (3 ^ FairLowBits.oddCount n r * m + shortcutStep^[n] r) := by
  have hx : 2 ^ n * D₀ ≤ 2 ^ n * m + r :=
    (Nat.mul_le_mul_left _ hm).trans (Nat.le_add_right _ _)
  rw [← FairLowBits.terras n m r]
  exact (h.iter_eq hx).symm

/-- `finDefect_terras` in div/mod form: for `D₀ ≤ x / 2^n`,
`g x = g (3^(oddCount n (x % 2^n)) · (x / 2^n) + T^n (x % 2^n))`. -/
theorem finDefect_terras_divmod {g : ℕ → Bool} {D₀ : ℕ} (h : FinDefect g D₀) (n x : ℕ)
    (hx : D₀ ≤ x / 2 ^ n) :
    g x = g (3 ^ FairLowBits.oddCount n (x % 2 ^ n) * (x / 2 ^ n)
      + shortcutStep^[n] (x % 2 ^ n)) := by
  have h1 := finDefect_terras h n (x / 2 ^ n) (x % 2 ^ n) hx
  rwa [Nat.div_add_mod] at h1

/-- A change between `x` and `x + d` forces an adjacent change at some `x + j`, `j < d`. -/
theorem exists_adj_change (g : ℕ → Bool) (x d : ℕ) (h : g x ≠ g (x + d)) :
    ∃ j < d, g (x + j) ≠ g (x + j + 1) := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  apply h
  have key : ∀ i ≤ d, g (x + i) = g x := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [← add_assoc, ← hne i (by omega), ih (by omega)]
  exact (key d le_rfl).symm

/-- Charging count: shifts by `d` disagree at most `d` times as often as adjacent pairs,
counted on the window enlarged by `d`. -/
theorem card_ne_shift_le (g : ℕ → Bool) (a b d : ℕ) :
    ((Ico a b).filter (fun x => g x ≠ g (x + d))).card
      ≤ d * ((Ico a (b + d)).filter (fun y => g y ≠ g (y + 1))).card := by
  set S := (Ico a (b + d)).filter (fun y => g y ≠ g (y + 1)) with hS
  have hsub : (Ico a b).filter (fun x => g x ≠ g (x + d))
      ⊆ (range d).biUnion (fun j => S.image (fun y => y - j)) := by
    intro x hx
    rw [mem_filter, mem_Ico] at hx
    obtain ⟨j, hj, hch⟩ := exists_adj_change g x d hx.2
    rw [mem_biUnion]
    refine ⟨j, mem_range.mpr hj, mem_image.mpr ⟨x + j, ?_, by omega⟩⟩
    rw [hS, mem_filter, mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hch⟩
  calc ((Ico a b).filter (fun x => g x ≠ g (x + d))).card
      ≤ ((range d).biUnion (fun j => S.image (fun y => y - j))).card := card_le_card hsub
    _ ≤ ∑ j ∈ range d, (S.image (fun y => y - j)).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range d, S.card := sum_le_sum (fun j _ => card_image_le)
    _ = d * S.card := by rw [sum_const, card_range, smul_eq_mul]

end CollatzConjecture.AdjSqrtCore
