import Collatz.Community.Ledger.AffinePhysicalShare

/-! # Physical share of the sparse parents `B ≡ 193834 mod 995328`

The progression `B = 193834 + 995328 t` (source `n = 4 B - 1 = 775335 + 3981312 t`, request
ray 0 `⟨615, 576, 154, 144⟩` at cofactor `1345 + 6912 t`) is from @mali's note n-9f3df898e8.
Its sources have `2 ^ 14 * 243 = 3981312`, all 15 prefix slopes noncontracting, overhead
`C = 10`, reserve `r = 17` and parent shift `39`; `AffinePhysicalShare.sparse_share` then gives,
for every `X ≥ 2 ^ 39`,

  `#{c ≤ X : S c} ≤ 18822 * 24 * 2 ^ 44 * #{B ≤ X : S B ∧ B % 995328 = 193834}`.

`callback_share` adds any property `Q` that holds at every sparse member of the progression
(for instance the literal Vtau step of `TauStep193834`, when it lands) and counts only parents
with an actual live source on this family. -/

namespace CollatzConjecture.Progression193834Share

open FullHorizonOccupancy FullHorizonShare AffinePhysicalShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport

theorem bounds : Bounds 775335 14 243 10 17 193834 995328 39 := by
  refine ⟨⟨121, by decide⟩, ?_, by decide, by decide, by decide, by decide⟩
  have finite : ∀ i : Fin 15, 2 ^ i.val ≤ shortcutSlope i.val 775335 := by decide +kernel
  exact fun i hi => finite ⟨i, by omega⟩

/-- A live source of the family puts its parent in the sparse set, on the progression. -/
theorem live_sparse (t : ℕ) (hl : Live (775335 + (2 ^ 14 * 243) * t)) :
    S (193834 + 995328 * t) ∧ (193834 + 995328 * t) % 995328 = 193834 := by
  have par : parent (⟨615, 576, 154, 144⟩ : RequestRay) (1345 + 6912 * t) =
      193834 + 995328 * t := by
    show 154 + 144 * (1345 + 6912 * t) = 193834 + 995328 * t
    ring
  have src : source (⟨615, 576, 154, 144⟩ : RequestRay) (1345 + 6912 * t) =
      775335 + (2 ^ 14 * 243) * t := by
    show 615 + 576 * (1345 + 6912 * t) = 775335 + (2 ^ 14 * 243) * t
    ring
  refine ⟨?_, by omega⟩
  unfold S
  rw [← par]
  apply sparse_of_request SparseShare.row_zero_mem (by decide)
  · rw [par]
    omega
  · rw [src]
    exact SymmetricShare.live_no_drops hl

/-- For `X ≥ 2 ^ 39` the original sparse count is at most `18822 * 24 * 2 ^ 44` times the
number of sparse parents `B ≤ X` with `B ≡ 193834 mod 995328`. -/
theorem share (X : ℕ) (large : 2 ^ 39 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 44 * (upTo (fun B => S B ∧ B % 995328 = 193834) X).card :=
  sparse_share bounds _ live_sparse large ((by decide : 51208120046 ≤ 2 ^ 39).trans large)

/-- The same bound counting only parents with an actual live source `775335 + 3981312 t` on
this family and carrying any property `Q` that every sparse member of the progression has. -/
theorem callback_share (Q : ℕ → Prop)
    (step : ∀ B, S B → B % 995328 = 193834 → Q B) (X : ℕ) (large : 2 ^ 39 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 44 * (upTo (fun B => LiveParent 775335 3981312 193834 995328 B ∧
        (S B ∧ B % 995328 = 193834 ∧ Q B)) X).card :=
  sparse_family_share bounds (fun B => S B ∧ B % 995328 = 193834 ∧ Q B)
    (fun t hl => ⟨(live_sparse t hl).1, (live_sparse t hl).2,
      step _ (live_sparse t hl).1 (live_sparse t hl).2⟩)
    large ((by decide : 51208120046 ≤ 2 ^ 39).trans large)

#print axioms bounds
#print axioms live_sparse
#print axioms share
#print axioms callback_share

end CollatzConjecture.Progression193834Share
