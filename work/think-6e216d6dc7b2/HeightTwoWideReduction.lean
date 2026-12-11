import Collatz.Community.Ledger.HeightTwoWideFrontier
import Collatz.Community.Ledger.OneFamilyEvenCoverLow0

namespace CollatzConjecture.HeightTwoWideReduction
open TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)

/-- The comparisons still required by the wider height-two frontier. -/
abbrev Remaining : Prop := ∀ b, Bottom b → TriplingAgreementBelowWith W ReachesOne b →
  ∀ d ∈ HeightTwoWideFrontier.frontier b, Q ReachesOne d

private theorem invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) :=
  (reachesOne_iff_shortcut n).trans
    ((shortcutReachesOne_step_iff n).symm.trans (reachesOne_iff_shortcut _).symm)

theorem collatz_iff_remaining : (∀ n : ℕ, 0 < n → ReachesOne n) ↔ Remaining :=
  ⟨fun all => (HeightTwoWideFrontier.criterion invariant).mp
    (fun n pos _ => ⟨fun _ => all (9*n-1) (by omega), fun _ => all n pos⟩),
   fun h => EvenCoverCert.collatz_iff_low0.mpr fun k =>
    (HeightTwoWideFrontier.criterion invariant).mpr h (10+288*k) (by omega) (by omega)⟩

theorem open_steps_iff_remaining : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining :=
  ⟨fun h => collatz_iff_remaining.mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz (collatz_iff_remaining.mpr h)⟩

#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
end CollatzConjecture.HeightTwoWideReduction
