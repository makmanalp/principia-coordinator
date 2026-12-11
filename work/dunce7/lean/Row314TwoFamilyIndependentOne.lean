import Collatz.Community.Ledger.Row314FlexiblePrice
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneJoin0
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneJoin1
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneJoin2
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneJoin3
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneJoin4
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneJoin5
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneJoin6
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneJoin7
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneJoin8

namespace CollatzConjecture.Row314TwoFamilyIndependentOne

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (Foot)
open Row314JointOwnOne
open Row314OwnOneFullGradeTable (grade)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem node3_0 (z : ℕ) : CoveredAt (0+3*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 0+3*z=0+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_0 (z/3) included inv positive live unpriced below
  · have eqn : 0+3*z=3+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_3 (z/3) included inv positive live unpriced below
  · have eqn : 0+3*z=6+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_6 (z/3) included inv positive live unpriced below

theorem node3_1 (z : ℕ) : CoveredAt (1+3*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 1+3*z=1+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_1 (z/3) included inv positive live unpriced below
  · have eqn : 1+3*z=4+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_4 (z/3) included inv positive live unpriced below
  · have eqn : 1+3*z=7+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_7 (z/3) included inv positive live unpriced below

theorem node3_2 (z : ℕ) : CoveredAt (2+3*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 2+3*z=2+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_2 (z/3) included inv positive live unpriced below
  · have eqn : 2+3*z=5+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_5 (z/3) included inv positive live unpriced below
  · have eqn : 2+3*z=8+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node9_8 (z/3) included inv positive live unpriced below

theorem node1_0 (z : ℕ) : CoveredAt (0+1*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 0+1*z=0+3*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node3_0 (z/3) included inv positive live unpriced below
  · have eqn : 0+1*z=1+3*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node3_1 (z/3) included inv positive live unpriced below
  · have eqn : 0+1*z=2+3*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee included inv positive live unpriced below
    exact node3_2 (z/3) included inv positive live unpriced below


theorem paid_of_fee {fee : ℕ → ℕ} {ceiling : ℕ} (included : Tariff fee)
    {P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (notFoot : CanPay fee (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (82+288*h)) : Q P (82+288*h) := by
  have eqn : 82+288*h=82+576*(h/2) := by omega
  rw [eqn] at live notFoot below ⊢
  have grounded := Row314OwnOneFullGradeTable.positive (h/2)
  simpa only [Nat.zero_add, Nat.one_mul] using
    (node1_0 (h/2) included inv (by simpa using grounded) (by simpa using live)
      (by simpa using notFoot) (by simpa using below))


theorem paid {R S A X : ℕ → Prop}
    (six : ∀ b, SixDonor b → R b)
    (included : ∀ b, Row314IndependentOwnOne.Donors b → X b)
    (inside : ∀ b, Row314JointInterior.Donors b → A b)
    {P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (off : ¬S (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (Row314TwoFamilyPrice.weight R S A X grade L) P (82+288*h)) :
    Q P (82+288*h) := by
  apply paid_of_fee (fee:=Row314TwoFamilyPrice.price R S A X grade) _ inv family _ live below
  · have old := Row314IndependentOwnOne.flexible (S:=S) included inside
    constructor
    · intro b one
      rw [Row314TwoFamilyPrice.off_six grade (by omega)]
      exact old.own b one
    · intro b nr sup
      have five : b%2304=2098 := by
        rcases sup with d|d <;> exact d.1
      rw [Row314TwoFamilyPrice.off_six grade (by omega)]
      exact old.five b nr sup
    · intro b nr one five actual
      by_cases isSix : b%4608=946
      · rw [Row314TwoFamilyPrice.low_six grade isSix (six b (actual isSix))]
        decide
      rw [Row314TwoFamilyPrice.off_six grade isSix]
      exact old.other b nr one five
  · change _ ≤ Row314TwoFamilyPrice.price R S A X grade (82+288*h)
    rw [Row314TwoFamilyPrice.off_six grade (by omega)]
    exact (Row314FlexiblePrice.at_grade grade (by omega) off).ge

#print axioms paid
end CollatzConjecture.Row314TwoFamilyIndependentOne
