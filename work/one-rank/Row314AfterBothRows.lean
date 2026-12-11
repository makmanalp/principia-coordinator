import Collatz.Community.Ledger.Row314SpecialGraded
import Collatz.Community.Ledger.Row224HeightThreeComplete
import Collatz.Community.Ledger.Row224HeightThreeTable

namespace CollatzConjecture.Row314AfterBothRows
open ThreeLowPairRank (Q)
open Row224HeightThreeDAG (PaidPrefix)
open Row224HeightThreeIndex
open private bounded from Collatz.Community.Ledger.Row314SpecialGraded
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

theorem height_three {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (big : 2^77 < L) (t : ℕ)
    (below : TriplingAgreementBelowWith (Row314SpecialGraded.weight L) P (244+576*t)) :
    Q P (244+576*t) := by
  have old := ThreeRow314Price.below_preserved (by decide : 0<2917) bounded
    (by rintro ⟨_,bad⟩; omega : ¬(ThreeRow224Price.Live (244+576*t) ∧ (244+576*t)%288=82)) below
  obtain ⟨i,n,atIndex,phase,fee⟩ := Row224HeightThreeComplete.select t
  apply Row224HeightThreeDAG.Node.pay (Row224HeightThreeTable.table_paid inv i n atIndex) phase
  intro c cheap row cp unit size
  exact Row224FourHeights.buy314 (D:=2^77) big t old cheap row cp unit
    (size.trans (Nat.mul_le_mul_right _ fee))

theorem residue_agreement_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (big : 2^77 < L) : (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ Row314SpecialGraded.Row314 L P := by
  rw [Row314SpecialGraded.residue_agreement_iff_remaining inv (L:=L) (by omega)]
  exact ⟨And.right,fun rest => ⟨height_three inv big,rest⟩⟩

theorem collatz_iff {L : ℕ} (big : 2^77 < L) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Row314SpecialGraded.Row314 L ReachesOne := by
  rw [Row314SpecialGraded.collatz_iff_remaining (L:=L) (by omega)]
  exact ⟨And.right,fun rest => ⟨height_three invariant big,rest⟩⟩

theorem open_steps_iff {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Row314SpecialGraded.Row314 L ReachesOne := by
  rw [Row314SpecialGraded.open_steps_iff_remaining (L:=L) (by omega)]
  exact ⟨And.right,fun rest => ⟨height_three invariant big,rest⟩⟩

#print axioms height_three
#print axioms collatz_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314AfterBothRows
