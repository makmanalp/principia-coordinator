import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314WideSixData
import Collatz.Community.Ledger.Row314StratifiedCompSixCore
import Collatz.Community.Ledger.Row314StratDirectCore
namespace CollatzConjecture.Row314CarrySixWide
open Row314WideSix
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314FlexiblePrice (weight price)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private LowForm low_at from Collatz.Community.Ledger.Row314FootCore
set_option exponentiation.threshold 2048
set_option maxRecDepth 30000
structure Shield (W : ℕ → ℕ) (S A X : ℕ → Prop) (G : ℕ → ℕ) (L : ℕ) : Prop where
  move : Row314CarrySix.Order (weight S A X G L) W
  one : ∀ b, Needed b → S b
  inside : ∀ b, Row314JointInterior.Donors b → A b

theorem buy {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} {L : ℕ} {f g : Form} {amount t : ℕ}
    {W : ℕ → ℕ} (move : (weight S A X G L) (value g t)<(weight S A X G L) (value f t) → W (value g t)<W (value f t))
    (six : value f t%4608=946) (gright : g.constant%288=82 ∧ g.slope%288=0) (safe : Safe g)
    (fits : amount*g.constant < 2^94*f.constant ∧ amount*g.slope ≤ 2^94*f.slope)
    (cost : price S A X G (value g t) ≤ amount)
    (live : Live (value f t)) (below : TriplingAgreementBelowWith W P (value f t)) :
    Q P (value g t) := by
  have gr := mod_val g t _ _ gright.1 gright.2
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have bound : amount*value g t < 2^94*value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le fits.1 (Nat.mul_le_mul_right t fits.2)
  apply below _ (by omega) (by omega)
  apply move
  rw [weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 gl gr,
    ThreeRow314Price.at_open314 live (by omega),Row314FlexiblePrice.at_not_one G (by omega : value f t%576≠82),
    Row314StratifiedPrice.compSix_price G six]
  exact (Nat.mul_le_mul_right _ cost).trans_lt bound

theorem cheap_other {S A X : ℕ → Prop} (G : ℕ → ℕ) {g : Form} (t : ℕ)
    (lo : LowForm g) (a : value g t%576 ≠ 82) (b : value g t%2304 ≠ 2098) (c : value g t%4608 ≠ 946) :
    price S A X G (value g t) ≤ 1 := by
  rw [Row314FlexiblePrice.at_not_one G a,Row314StratifiedPrice.at_noncomp5 G b,Row314FootRank.price,
    if_neg (low_at lo t),if_neg c,if_neg a]

end CollatzConjecture.Row314CarrySixWide
