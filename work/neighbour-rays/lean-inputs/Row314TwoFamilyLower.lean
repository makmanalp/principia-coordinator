import Collatz.Community.Ledger.Row314RepriceLower
namespace CollatzConjecture.Row314TwoFamilyLower
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314StratifiedPrice (weight price)
open Row314RepriceLower (DirectImages)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option exponentiation.threshold 2048

/-- The actual companion-six helpers requested by the direct comparison books. -/
inductive SixImages : ℕ → Prop where
  | ray0 (t : ℕ) (six : (123919282+63700992*t)%4608=946) : SixImages (123919282+63700992*t)
  | ray1 (t : ℕ) (six : (146867122+75497472*t)%4608=946) : SixImages (146867122+75497472*t)
  | ray2 (t : ℕ) (six : (363106738+339738624*t)%4608=946) : SixImages (363106738+339738624*t)
  | ray3 (t : ℕ) (six : (610846642+362797056*t)%4608=946) : SixImages (610846642+362797056*t)
  | ray4 (t : ℕ) (six : (1601921458+1207959552*t)%4608=946) : SixImages (1601921458+1207959552*t)
  | ray5 (t : ℕ) (six : (2316852658+1811939328*t)%4608=946) : SixImages (2316852658+1811939328*t)
  | ray6 (t : ℕ) (six : (3604323250+2717908992*t)%4608=946) : SixImages (3604323250+2717908992*t)
  | ray7 (t : ℕ) (six : (3672876466+2717908992*t)%4608=946) : SixImages (3672876466+2717908992*t)
  | ray8 (t : ℕ) (six : (4593941938+3623878656*t)%4608=946) : SixImages (4593941938+3623878656*t)
  | ray9 (t : ℕ) (six : (6107508658+3057647616*t)%4608=946) : SixImages (6107508658+3057647616*t)
  | ray10 (t : ℕ) (six : (6436764082+4831838208*t)%4608=946) : SixImages (6436764082+4831838208*t)
  | ray11 (t : ℕ) (six : (7422300082+5804752896*t)%4608=946) : SixImages (7422300082+5804752896*t)
  | ray12 (t : ℕ) (six : (10042519474+6879707136*t)%4608=946) : SixImages (10042519474+6879707136*t)
  | ray13 (t : ℕ) (six : (14119604146+9663676416*t)%4608=946) : SixImages (14119604146+9663676416*t)

structure Menu (A X : ℕ → Prop) (G : ℕ → ℕ) (L : ℕ) (W : ℕ → ℕ) : Prop where
  neutral : ∀ b, Live b → b%576≠82 → b%4608≠946 → W b=weight A X G L b
  six : ∀ b, Live b → SixImages b → W b≤weight A X G L b
  low : ∀ b, Live b → DirectImages b → W b≤weight A X G L b

theorem pay {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} {L : ℕ} {W : ℕ → ℕ} (menu : Menu A X G L W)
    {f g : Form} {amount limit t : ℕ}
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
  have cap : W (value g t) ≤ weight A X G L (value g t) := by
    by_cases six : (value g t)%4608=946
    · exact menu.six _ gl (sixClass six)
    rcases classified with ⟨off,flat⟩|own
    · have x := mod_val g t 576 _ rfl flat
      exact (menu.neutral _ gl (by omega) six).le
    · exact menu.low _ gl own
  have bound : amount *value g t < limit*value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le fits.1 (Nat.mul_le_mul_right t fits.2)
  apply below _ (by omega) (by omega)
  rw [menu.neutral _ live (by omega) (by omega)]
  apply cap.trans_lt
  rw [weight,ThreeRow314Price.at_open314 gl gr,ThreeRow314Price.at_open314 live (by omega)]
  exact (Nat.mul_le_mul_right _ cost).trans_lt (bound.trans_le (Nat.mul_le_mul_right _ grow))
end CollatzConjecture.Row314TwoFamilyLower
