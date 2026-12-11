import Collatz.Community.Ledger.Row314ChooseSix
namespace CollatzConjecture.Row314ChooseSixExtra
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)

def Earlier (R H : ℕ → Prop) (b : ℕ) : Prop := R b ∨ ¬H ((b-946)/4608)

theorem paid {R H X P : ℕ → Prop} {L h : ℕ} {W : ℕ → ℕ}
    (move : Row314PartialSix.Order (Earlier R H) (Row314GradedCriterion.weight X L) W)
    (high : ∀ v, H v → ¬R (946+4608*v) → Live (946+4608*v) →
      TriplingAgreementBelowWith W P (946+4608*v) → Q P (946+4608*v))
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (six : h%16=3) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith W P (82+288*h)) : Q P (82+288*h) := by
  classical
  by_cases old : Earlier R H (82+288*h)
  · exact Row314PartialSix.paid move inv six live ⟨old,below⟩
  have source : 82+288*h=946+4608*(h/16) := by omega
  have id : ((82+288*h)-946)/4608=h/16 := by omega
  have ok : H (h/16) := by
    by_contra miss
    exact old (Or.inr (by rwa [id]))
  have off : ¬R (82+288*h) := fun hit => old (Or.inl hit)
  rw [source] at live below off ⊢
  exact high _ ok off live below

#print axioms paid
end CollatzConjecture.Row314ChooseSixExtra
