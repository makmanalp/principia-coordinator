import Collatz.Community.Ledger.Row314FlexiblePrice
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314CarryOneJoin0
import Collatz.Community.Ledger.Row314CarryOneJoin1
import Collatz.Community.Ledger.Row314CarryOneJoin2
import Collatz.Community.Ledger.Row314CarryOneJoin3
import Collatz.Community.Ledger.Row314CarryOneJoin4
import Collatz.Community.Ledger.Row314CarryOneJoin5
import Collatz.Community.Ledger.Row314CarryOneJoin6
import Collatz.Community.Ledger.Row314CarryOneJoin7
import Collatz.Community.Ledger.Row314CarryOneJoin8

namespace CollatzConjecture.Row314CarryOne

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
    intro P L ceiling fee W included inv positive live unpriced below
    exact node9_0 (z/3) included inv positive live unpriced below
  · have eqn : 0+3*z=3+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee W included inv positive live unpriced below
    exact node9_3 (z/3) included inv positive live unpriced below
  · have eqn : 0+3*z=6+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee W included inv positive live unpriced below
    exact node9_6 (z/3) included inv positive live unpriced below

theorem node3_1 (z : ℕ) : CoveredAt (1+3*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 1+3*z=1+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee W included inv positive live unpriced below
    exact node9_1 (z/3) included inv positive live unpriced below
  · have eqn : 1+3*z=4+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee W included inv positive live unpriced below
    exact node9_4 (z/3) included inv positive live unpriced below
  · have eqn : 1+3*z=7+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee W included inv positive live unpriced below
    exact node9_7 (z/3) included inv positive live unpriced below

theorem node3_2 (z : ℕ) : CoveredAt (2+3*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 2+3*z=2+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee W included inv positive live unpriced below
    exact node9_2 (z/3) included inv positive live unpriced below
  · have eqn : 2+3*z=5+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee W included inv positive live unpriced below
    exact node9_5 (z/3) included inv positive live unpriced below
  · have eqn : 2+3*z=8+9*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee W included inv positive live unpriced below
    exact node9_8 (z/3) included inv positive live unpriced below

theorem node1_0 (z : ℕ) : CoveredAt (0+1*z) := by
  have branches : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases branches with b|b|b
  · have eqn : 0+1*z=0+3*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee W included inv positive live unpriced below
    exact node3_0 (z/3) included inv positive live unpriced below
  · have eqn : 0+1*z=1+3*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee W included inv positive live unpriced below
    exact node3_1 (z/3) included inv positive live unpriced below
  · have eqn : 0+1*z=2+3*(z/3) := by omega
    rw [eqn]
    intro P L ceiling fee W included inv positive live unpriced below
    exact node3_2 (z/3) included inv positive live unpriced below


open Row314MiddleOwnOne (CanPay Tariff)
theorem paid_of_fee {fee W : ℕ → ℕ} {L ceiling : ℕ} (included : Tariff fee ∧ Order (ThreeRow314Price.weight L fee ceiling) W)
    {P : ℕ → Prop} {h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (notFoot : CanPay fee (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith W P (82+288*h)) : Q P (82+288*h) := by
  have eqn : 82+288*h=82+576*(h/2) := by omega
  rw [eqn] at live notFoot below ⊢
  have grounded := Row314OwnOneFullGradeTable.positive (h/2)
  simpa only [Nat.zero_add, Nat.one_mul] using
    (node1_0 (h/2) included inv (by simpa using grounded) (by simpa using live)
      (by simpa using notFoot) (by simpa using below))



open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)

theorem paid {W : ℕ → ℕ} {L : ℕ} (move : Order (Row314MiddleFootprints.weight L) W)
    {P : ℕ → Prop} {h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (outside : ¬Shield (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith W P (82+288*h)) : Q P (82+288*h) := by
  let E := Row314MiddleFootprints.Allowed
  have guard : ∀ b, Row314MiddleOwnOne.FiveDonor b → ¬Row314MiddleRaise.Promoted E b := fun _ h t => t.2.2.2.2 (Or.inr (Or.inl h))
  apply paid_of_fee (fee:=Row314MiddleRaise.price E) (L:=L) (ceiling:=Row314FootRank.ceiling) ⟨?_,move⟩ inv family _ live below
  · have old := Row314IndependentOwnOne.flexible (S:=Shield) (A:=LowDonors) (X:=Row314TwoFamilyIndependentFootprints.Donors)
        (fun _ h => h.2.elim) (fun _ h => Or.inr (Or.inl h))
    constructor
    · intro b one
      rw [Row314MiddleRaise.non_five (by omega),Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega)]
      exact old.own b one
    · intro b nr sup active
      have five := active.1
      rw [Row314MiddleRaise.off (guard _ active),Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega)]
      exact old.five b nr sup
    · intro b nr one five used
      rw [Row314MiddleRaise.non_five five,Row314MiddleRaise.old]
      by_cases isSix : b%4608=946
      · rw [Row314TwoFamilyPrice.low_six grade isSix (show CheapSix b from Or.inl (used isSix))]
        decide
      rw [Row314TwoFamilyPrice.off_six grade isSix]
      exact old.other b nr one five
  · change _ ≤ Row314MiddleRaise.price E (82+288*h)
    rw [Row314MiddleRaise.non_five (by omega),Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega)]
    exact (Row314FlexiblePrice.at_grade grade (by omega) outside).ge

#print axioms paid
end CollatzConjecture.Row314CarryOne
