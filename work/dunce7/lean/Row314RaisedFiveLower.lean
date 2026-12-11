import Collatz.Community.Ledger.Row314TwoFamilyLower
namespace CollatzConjecture.Row314RaisedFiveLower
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314StratifiedPrice (weight price)
open Row314RepriceLower (DirectImages)
open Row314TwoFamilyLower (SixImages)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option exponentiation.threshold 2048

/-- Four physical middle-priced companion-five helper images of the direct paths. -/
inductive MiddleImages : ℕ → Prop where
  | ray0 (t : ℕ) : MiddleImages (368490207538+309237645312*t)
  | ray1 (t : ℕ) : MiddleImages (727777711666+695784701952*t)
  | ray2 (t : ℕ) : MiddleImages (750660274738+587068342272*t)
  | ray3 (t : ℕ) : MiddleImages (2669014310194+2087354105856*t)

structure Menu (A X : ℕ → Prop) (G : ℕ → ℕ) (L : ℕ) (V W : ℕ → ℕ) : Prop where
  base : Row314TwoFamilyLower.Menu A X G L V
  other : ∀ b, Live b → b%2304≠2098 → W b ≤ V b
  listed : ∀ b, Live b → b%2304=2098 → A b ∨ MiddleImages b → W b ≤ V b
  caller : ∀ b, Live b → b%2304=2098 → V b ≤ W b

theorem pay {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} {L : ℕ} {V W : ℕ → ℕ} (menu : Menu A X G L V W)
    {f g : Form} {amount limit t : ℕ}
    (fiveClass : (value g t)%2304=2098 → A (value g t) ∨ MiddleImages (value g t))
    (sixClass : (value g t)%4608=946 → SixImages (value g t))
    (classified : g.constant%576≠82 ∧ g.slope%576=0 ∨ DirectImages (value g t))
    (right : f.constant%2304=2098 ∧ f.slope%2304=0) (gright : g.constant%288=82 ∧ g.slope%288=0) (safe : Safe g)
    (fits : amount*g.constant < limit*f.constant ∧ amount*g.slope ≤ limit*f.slope)
    (grow : limit ≤ price A X G (value f t)) (cost : price A X G (value g t) ≤ amount)
    (live : Live (value f t)) (below : TriplingAgreementBelowWith W P (value f t)) :
    Q P (value g t) := by
  have br := mod_val f t _ _ right.1 right.2
  have gr := mod_val g t _ _ gright.1 gright.2
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have newCap : W (value g t) ≤ V (value g t) := by
    by_cases h : (value g t)%2304=2098
    · exact menu.listed _ gl h (fiveClass h)
    · exact menu.other _ gl h
  have cap : V (value g t) ≤ weight A X G L (value g t) := by
    by_cases six : (value g t)%4608=946
    · exact menu.base.six _ gl (sixClass six)
    rcases classified with ⟨off,flat⟩|own
    · have x := mod_val g t 576 _ rfl flat
      exact (menu.base.neutral _ gl (by omega) six).le
    · exact menu.base.low _ gl own
  have bound : amount *value g t < limit*value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le fits.1 (Nat.mul_le_mul_right t fits.2)
  apply below _ (by omega) (by omega)
  apply lt_of_lt_of_le ?_ (menu.caller _ live br)
  rw [menu.base.neutral _ live (by omega) (by omega)]
  apply (newCap.trans cap).trans_lt
  rw [weight,ThreeRow314Price.at_open314 gl gr,ThreeRow314Price.at_open314 live (by omega)]
  exact (Nat.mul_le_mul_right _ cost).trans_lt (bound.trans_le (Nat.mul_le_mul_right _ grow))
end CollatzConjecture.Row314RaisedFiveLower
