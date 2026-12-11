import Collatz.Community.Ledger.Row314PartialSix
import Collatz.Community.Ledger.Row314SixWithoutFive
namespace CollatzConjecture.Row314ChooseSix
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314SixWithoutFive (Selected)

/-- Keep the earlier book at cheap sources and at high sources still needing
the earlier book. Other high sources take an independently priced five-free path. -/
def Earlier (R : ℕ → Prop) (b : ℕ) : Prop := R b ∨ ¬Selected ((b-946)/4608)

theorem paid {R X P : ℕ → Prop} {L ceiling h : ℕ} {fee : ℕ → ℕ}
    (move : Row314PartialSix.Order (Earlier R) (Row314GradedCriterion.weight X L)
       (ThreeRow314Price.weight L fee ceiling))
    (noFive : Row314SixWithoutFive.Tariff fee)
    (expensive : ∀ b, b%4608=946 → ¬R b → 2^600≤fee b)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (six : h%16=3) (live : Live (82+288*h))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (82+288*h)) :
    Q P (82+288*h) := by
  classical
  by_cases old : Earlier R (82+288*h)
  · exact Row314PartialSix.paid move inv six live ⟨old,below⟩
  have source : 82+288*h=946+4608*(h/16) := by omega
  have id : ((82+288*h)-946)/4608=h/16 := by omega
  have tag : Selected (h/16) := by
    by_contra miss
    exact old (Or.inr (by rwa [id]))
  have amount := expensive (82+288*h) (by omega) (fun hit => old (Or.inl hit))
  rw [source] at live below amount ⊢
  exact Row314SixWithoutFive.paid noFive inv tag live amount below

#print axioms paid
end CollatzConjecture.Row314ChooseSix
