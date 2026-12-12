import Collatz.Community.Ledger.Row224FourHeights
import Collatz.Community.Ledger.Row224HeightThreeComplete
import Collatz.Community.Ledger.Row224HeightThreeTable
import Collatz.Community.Ledger.ThreeRow314Price

namespace CollatzConjecture.ThreeRow224Closed
open ThreeLowPairRank (Q)
open private retained from Collatz.Community.Ledger.ThreeLowPairRank
open private inherits from Collatz.Community.Ledger.ThreeRow224Price

abbrev scale : ℕ := 2^78
noncomputable abbrev weight := Row224FourHeights.weight scale
abbrev Remaining (P : ℕ → Prop) := Row224FourHeights.Row314 scale P

private theorem margin : 2^30 < scale := by decide +kernel

/-- Every height-three caller is paid at this rank using only the plain row-314
gates of the finite certificate, charged to the original physical caller. -/
theorem three {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith weight P (244+576*t)) : Q P (244+576*t) := by
  obtain ⟨i,n,index,phase,fee⟩ := Row224HeightThreeComplete.select t
  apply Row224HeightThreeDAG.Node.pay (Row224HeightThreeTable.table_paid inv i n index) phase
  intro c cheap row pos unit size
  exact Row224FourHeights.buy314 (D:=Row224HeightThreeComplete.cap) (by decide +kernel) t below
    cheap row pos unit (size.trans (Nat.mul_le_mul_right _ fee))

/-- The complete physical row, including all high callers paid by the earlier reduction. -/
theorem row224 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith weight P (244+288*k)) : Q P (244+288*k) := by
  by_cases high : 2^8∣56+72*k
  · have old : ¬ThreeLowPairRank.Open (244+288*k) := by
      rintro (⟨j,e,lo⟩ | ⟨j,e,_⟩ | ⟨j,e,_⟩) <;> omega
    apply retained inv (Or.inl (by omega)) old
    exact inherits (by decide +kernel : 0<scale^4)
      (fun n => Nat.pow_le_pow_right (by decide : 0<scale) (Row224FourHeights.grade_le n))
      (fun live => old live.1) below
  by_cases a : k%2=0
  · have e : 244+288*k = 244+576*(k/2) := by omega
    rw [e] at below ⊢
    exact three inv _ below
  by_cases d : k%4=3
  · have e : 244+288*k = 1108+1152*(k/4) := by omega
    rw [e] at below ⊢
    exact Row224FourHeights.four inv margin _ below
  by_cases f : k%8=5
  · have e : 244+288*k = 1684+2304*(k/8) := by omega
    rw [e] at below ⊢
    exact Row224FourHeights.five inv margin _ below
  by_cases s : k%16=9
  · have e : 244+288*k = 2836+4608*(k/16) := by omega
    rw [e] at below ⊢
    exact Row224FourHeights.six inv margin _ below
  have e : 244+288*k = 532+9216*(k/32) := by omega
  rw [e] at below ⊢
  exact Row224FourHeights.seven inv margin _ below

/-- The previous row-303 payment is still valid at this same rank. -/
theorem row303 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i : ℕ)
    (below : TriplingAgreementBelowWith weight P (91+144*i)) : Q P (91+144*i) := by
  apply ThreeRow303Closed.row303 inv i
  apply inherits (by decide +kernel : 0<scale^4)
    (fun n => Nat.pow_le_pow_right (by decide : 0<scale) (Row224FourHeights.grade_le n)) ?_ below
  intro live
  rcases live.2 with r|r <;> omega

private theorem only314 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row224FourHeights.Remaining scale P ↔ Remaining P :=
  ⟨And.right, fun h => ⟨three inv,h⟩⟩

theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ Remaining P :=
  (Row224FourHeights.residue_agreement_iff_remaining inv margin).trans (only314 inv)

open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem collatz_iff_remaining : (∀ n : ℕ, 0<n → ReachesOne n) ↔ Remaining ReachesOne :=
  (Row224FourHeights.collatz_iff_remaining margin).trans (only314 invariant)

theorem open_steps_iff_remaining : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  (Row224FourHeights.open_steps_iff_remaining margin).trans (only314 invariant)

/-- The same single-row reduction allows any bounded natural price on its open callers. -/
theorem repriced_residue_agreement_iff_remaining {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {price : ℕ → ℕ} {C : ℕ}
    (positive : 0 < C) (bound : ∀ n, price n ≤ C) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔ ThreeRow314Price.Remaining scale price C P :=
  ThreeRow314Price.criterion inv (by decide +kernel) positive bound (row224 inv)

theorem repriced_collatz_iff_remaining {price : ℕ → ℕ} {C : ℕ}
    (positive : 0 < C) (bound : ∀ n, price n ≤ C) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ ThreeRow314Price.Remaining scale price C ReachesOne :=
  (collatz_iff_remaining.trans (residue_agreement_iff_remaining invariant).symm).trans
    (repriced_residue_agreement_iff_remaining invariant positive bound)

#print axioms three
#print axioms row224
#print axioms row303
#print axioms residue_agreement_iff_remaining
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining
#print axioms repriced_residue_agreement_iff_remaining
#print axioms repriced_collatz_iff_remaining
end CollatzConjecture.ThreeRow224Closed
