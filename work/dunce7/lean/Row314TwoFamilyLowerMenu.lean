import Collatz.Community.Ledger.Row314TwoFamilyLower
import Collatz.Community.Ledger.Row314TwoFamilyPrice
import Collatz.Community.Ledger.Row314FlexibleLowerMenus

namespace CollatzConjecture.Row314TwoFamilyLower

open ThreeRow224Price (Live)
set_option exponentiation.threshold 2048

theorem six_of_image {b : ℕ} (hit : SixImages b) : b%4608=946 := by
  cases hit <;> assumption

private theorem flexible_at {R S A X : ℕ → Prop} {G : ℕ → ℕ} {L b : ℕ} (live : Live b)
    (eq : Row314TwoFamilyPrice.price R S A X G b=Row314FlexiblePrice.price S A X G b) :
    Row314TwoFamilyPrice.weight R S A X G L b=Row314FlexiblePrice.weight S A X G L b := by
  by_cases row : b%288=82
  · rw [Row314TwoFamilyPrice.weight,Row314FlexiblePrice.weight,Row314TariffBottom.weight,Row314TariffBottom.weight,
      ThreeRow314Price.at_open314 live row,ThreeRow314Price.at_open314 live row,eq]
  · have no : ¬(Live b ∧ b%288=82) := fun h => row h.2
    rw [Row314TwoFamilyPrice.weight,Row314FlexiblePrice.weight,Row314TariffBottom.weight,Row314TariffBottom.weight,
      ThreeRow314Price.at_protected no,ThreeRow314Price.at_protected no]

theorem menu {R S A X : ℕ → Prop} {G : ℕ → ℕ} {L : ℕ}
    (one : ∀ b, Row314RepriceLower.DirectImages b → S b)
    (six : ∀ b, SixImages b → R b) :
    Menu A X G L (Row314TwoFamilyPrice.weight R S A X G L) := by
  constructor
  · intro b live offOne offSix
    rw [flexible_at live (Row314TwoFamilyPrice.off_six G offSix)]
    exact Row314FlexibleLowerMenus.non_one S A X G L live offOne
  · intro b live hit
    have tag := six_of_image hit
    have eq := (Row314TwoFamilyPrice.low_six (S:=S) (A:=A) (X:=X) G tag (six b hit)).trans
      (Row314TwoFamilyPrice.old_six (S:=S) (A:=A) (X:=X) G tag).symm
    rw [flexible_at live eq]
    exact (Row314FlexibleLowerMenus.non_one S A X G L live (by omega)).le
  · intro b live hit
    have tag := Row314FlexibleLowerMenus.direct_one hit
    rw [flexible_at live (Row314TwoFamilyPrice.off_six G (by omega : b%4608≠946))]
    exact (Row314FlexibleLowerMenus.direct one).low b live hit

#print axioms menu
end CollatzConjecture.Row314TwoFamilyLower
