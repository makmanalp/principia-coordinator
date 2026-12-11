import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-! # A ternary class of parents outside `Residual4`, with Step at the `StepOn` level

Hold-free audit of findings n-e4409dba00 (first Lean piece of its plan). No new mathematics:
the landed `TriplingUniformOriginalArms.uniform_joint 0 0` gives one class `k ≡ r (mod 3^332)` and
two fixed words of length at most 54 and 486 that pay `B = 10 + 144 k` and `9 B - 1` strictly at
the original wallet. Once `B` has at least 486 binary digits both words fit the full horizon
`B.log2 + 1`, so `fullPair k = true`, the parent is outside `Residual4`, and the landed
`TriplingFullHorizonResidual.outside_r4_step` gives Step with the sparse Below that
`OneFamilyResidual.StepOn` supplies. No smaller family parent is used.

What this does not give: the share of `TriplingMersenneSupport.S` held by the class. That needs
the counting of `SparseShare` for a class modulo `3^334` in place of `3^11`; it is not proved here.
This is a bounded-clock certificate on one congruence class. -/

namespace CollatzConjecture.TriplingFullHorizonClass
open Function TriplingPhysicalBitHorizonWords

/-- One class of `k` modulo `3^332` on which both operands `B = 10 + 144 k` and `9 B - 1` have an
affordable ancestor within the full binary horizon, for every parent of at least 486 binary digits. -/
theorem fullPair_class : ∃ r : ℕ, ∀ k, k ≡ r [MOD 3 ^ 332] → 485 ≤ (10 + 144 * k).log2 →
    TriplingFullHorizonResidual.fullPair k = true := by
  obtain ⟨r, l, u, _, ll, ul, paths⟩ := TriplingUniformOriginalArms.uniform_joint 0 0
  refine ⟨r, fun k hk big => ?_⟩
  obtain ⟨⟨y, yp, py, lo⟩, ⟨z, zp, pz, hi⟩⟩ := paths k hk
  have lenL : l.length ≤ (10 + 144 * k).log2 + 1 := by omega
  have lenU : u.length ≤ (10 + 144 * k).log2 + 1 := by omega
  show (TriplingShortAncestorResidual.search (10 + 144 * k) ((10 + 144 * k).log2 + 1) (10 + 144 * k) &&
    TriplingShortAncestorResidual.search (10 + 144 * k) ((10 + 144 * k).log2 + 1)
      (9 * (10 + 144 * k) - 1)) = true
  apply Bool.and_eq_true_iff.mpr
  exact ⟨(TriplingShortAncestorResidual.search_iff ..).mpr
      ⟨y, l.length, yp, py.le, lenL, (itinerary lo).1⟩,
    (TriplingShortAncestorResidual.search_iff ..).mpr
      ⟨z, u.length, zp, pz.le, lenU, (itinerary hi).1⟩⟩

/-- Every parent `B = 10 (mod 144)` of that class with at least 486 binary digits is outside
`Residual4`. -/
theorem outside_r4_class : ∃ r : ℕ, ∀ B, B % 144 = 10 → B / 144 ≡ r [MOD 3 ^ 332] →
    485 ≤ B.log2 → ¬ TriplingFullHorizonResidual.Residual4 B := by
  obtain ⟨r, h⟩ := fullPair_class
  refine ⟨r, fun B prof cls big res => ?_⟩
  have eq : 10 + 144 * (B / 144) = B := by omega
  have full := h (B / 144) cls (by rw [eq]; exact big)
  unfold TriplingFullHorizonResidual.Residual4 TriplingFullHorizonResidual.test4 at res
  rw [full, Bool.or_true] at res
  exact Bool.noConfusion res

/-- Step at the `StepOn` level of `OneFamilyResidual` (sparse Below at the original wallet) for every
sparse parent of that class with at least 486 binary digits. -/
theorem class_step : ∃ r : ℕ, OneFamilyResidual.StepOn
    (fun B => B / 144 ≡ r [MOD 3 ^ 332] ∧ 485 ≤ B.log2) := by
  obtain ⟨r, h⟩ := outside_r4_class
  refine ⟨r, ?_⟩
  intro P hp B pB hS hR below
  obtain ⟨cls, big⟩ := hR
  have prof : B % 144 = 10 := TriplingOneFamilySparseRequests.sparse_profile
    (fuel := Nat.size) (rays := TriplingMersenneSupport.paperRequests) hS
  exact TriplingFullHorizonResidual.outside_r4_step P hp B pB hS (h B prof cls big) below

#print axioms fullPair_class
#print axioms outside_r4_class
#print axioms class_step

end CollatzConjecture.TriplingFullHorizonClass
