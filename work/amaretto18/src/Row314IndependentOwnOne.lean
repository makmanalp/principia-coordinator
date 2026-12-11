import Collatz.Community.Ledger.Row314FlexiblePrice
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.Row314IndependentOwnOneJoin0
import Collatz.Community.Ledger.Row314IndependentOwnOneJoin1
import Collatz.Community.Ledger.Row314IndependentOwnOneJoin2
import Collatz.Community.Ledger.Row314IndependentOwnOneJoin3
import Collatz.Community.Ledger.Row314IndependentOwnOneJoin4
import Collatz.Community.Ledger.Row314IndependentOwnOneJoin5
import Collatz.Community.Ledger.Row314IndependentOwnOneJoin6
import Collatz.Community.Ledger.Row314IndependentOwnOneJoin7
import Collatz.Community.Ledger.Row314IndependentOwnOneJoin8

namespace CollatzConjecture.Row314IndependentOwnOne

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

theorem flexible {S A X : ℕ → Prop} (included : ∀ b, Row314IndependentOwnOne.Donors b → X b)
    (inside : ∀ b, Row314JointInterior.Donors b → A b) : Tariff (Row314FlexiblePrice.price S A X grade) := by
  constructor
  · exact fun _ one => Row314FlexiblePrice.own_cap grade one
  · intro b nr supported
    rcases supported with donor|⟨five,foot|interior⟩
    · have five := donor.1
      rw [Row314FlexiblePrice.at_not_one grade (by omega)]
      exact Row314StratifiedPrice.of_X grade five nr (included b donor)
    · rw [Row314FlexiblePrice.at_not_one grade (by omega)]
      exact (Row314StratifiedPrice.of_foot grade five nr foot).trans (by decide)
    · rw [Row314FlexiblePrice.at_not_one grade (by omega),Row314StratifiedPrice.of_A grade five nr (inside b interior)]
      decide
  · intro b nr one five
    rw [Row314FlexiblePrice.at_not_one grade one,Row314StratifiedPrice.at_noncomp5 grade five]
    simp only [Row314FootRank.price,if_neg nr,if_neg one]
    split_ifs <;> decide

theorem paid_with_support {S A X : ℕ → Prop} (included : ∀ b, Row314IndependentOwnOne.Donors b → X b)
    (inside : ∀ b, Row314JointInterior.Donors b → A b)
    {P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (off : ¬S (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X grade L) P (82+288*h)) : Q P (82+288*h) := by
  apply paid_of_fee (flexible included inside) inv family _ live below
  exact (Row314FlexiblePrice.at_grade grade (by omega) off).ge

theorem paid_standard_support {S X : ℕ → Prop} (included : ∀ b, Row314IndependentOwnOne.Donors b → X b)
    {P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (off : ¬S (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S Row314LocalizedFootprints.LowDonors X grade L) P (82+288*h)) : Q P (82+288*h) :=
  paid_with_support included (fun _ h => Or.inr (Or.inl h)) inv family off live below


theorem paid_with {S A X : ℕ → Prop} (inside : ∀ b, Row314JointInterior.Donors b → A b)
    {P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (off : ¬S (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S A X grade L) P (82+288*h)) : Q P (82+288*h) :=
  paid_with_support (fun _ d => d.2.elim) inside inv family off live below

theorem paid {S X : ℕ → Prop} {P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (family : h%2=0) (off : ¬S (82+288*h)) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (Row314FlexiblePrice.weight S Row314LocalizedFootprints.LowDonors X grade L) P (82+288*h)) : Q P (82+288*h) :=
  paid_standard_support (fun _ d => d.2.elim) inv family off live below

#print axioms paid_with
#print axioms paid
end CollatzConjecture.Row314IndependentOwnOne
