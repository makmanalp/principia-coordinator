import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314StratifiedPrice

namespace CollatzConjecture.Row314FootCallerCheap
open Row314JointCheap
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314FootRank (low)
open Row314StratifiedPrice (weight)
open private Legal replay low_at from Collatz.Community.Ledger.Row314FootCore
open private floor_price from Collatz.Community.Ledger.Row314CheapOneCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

theorem joint_leaf {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, Called b → A b)
    {f : Form} {clock : ℕ} {gs : List Gate} (known : Paired f gs) (book : Row314CheapOne.Book f clock gs) (t : ℕ)
    (foot : Row314FootRank.Foot (value f t)) (live : Live (value f t)) (below : TriplingAgreementBelowWith (weight A X G L) P (value f t)) : Q P (value f t) := by
  obtain ⟨⟨own,stride⟩,legal,allowed⟩ := book
  have br := mod_val f t _ _ own stride
  apply replay inv legal t
  intro g hg
  obtain ⟨safe,comp,flat,lo,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp allowed g hg)
  have gc := mod_val g.form t _ _ comp flat
  have gr : value g.form t%288=82 := by omega
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have size : value g.form t < low*value f t := by
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  apply below _ (by omega) (by omega)
  rw [weight,ThreeRow314Price.at_open314 gl gr,ThreeRow314Price.at_open314 live (by omega),
      Row314StratifiedPrice.of_A G gc (low_at lo t) (shield _ ⟨f,gs,known,g,hg,t,foot,rfl⟩),
      Row314StratifiedPrice.at_noncomp5 G (show value f t%2304≠2098 by omega),Nat.one_mul]
  exact size.trans_le (Nat.mul_le_mul_right _ (floor_price G br))

#print axioms joint_leaf
end CollatzConjecture.Row314FootCallerCheap
