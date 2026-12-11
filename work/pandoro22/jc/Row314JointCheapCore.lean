import Collatz.Community.Ledger.Row314JointCheapCatalog
import Collatz.Community.Ledger.Row314JointPrice

namespace CollatzConjecture.Row314JointCheap
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314FootRank (low)
open Row314JointPrice (weight)
open private Legal replay low_at from Collatz.Community.Ledger.Row314FootCore
open private floor_price from Collatz.Community.Ledger.Row314CheapOneCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

theorem joint_leaf {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (shield : ∀ b, ExtraCheap b → E b)
    {f : Form} {clock : ℕ} {gs : List Gate} (known : Known gs) (book : Row314CheapOne.Book f clock gs) (t : ℕ)
    (live : Live (value f t)) (below : TriplingAgreementBelowWith (weight E G L) P (value f t)) : Q P (value f t) := by
  obtain ⟨⟨own,stride⟩,legal,allowed⟩ := book
  have br := mod_val f t _ _ own stride
  apply replay inv legal t
  intro g hg
  obtain ⟨safe,comp,flat,lo,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp allowed g hg)
  have gc := mod_val g.form t _ _ comp flat
  have gr : value g.form t%288=82 := by omega
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have cheap : Row314FootRank.price G (value g.form t)=1 := by
    simp [Row314FootRank.price,low_at lo t,show value g.form t%4608 ≠ 946 by omega,
      show value g.form t%576 ≠ 82 by omega]
  have size : value g.form t < low*value f t := by
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  apply below _ (by omega) (by omega)
  rw [weight,ThreeRow314Price.at_open314 gl gr,ThreeRow314Price.at_open314 live (by omega),
      Row314JointPrice.at_keep G (Row314JointPrice.keep_of_extra (shield _ (hits known hg t))),
      Row314JointPrice.at_noncomp5 G (show value f t%2304≠2098 by omega),cheap,Nat.one_mul]
  exact size.trans_le (Nat.mul_le_mul_right _ (floor_price G br))

#print axioms joint_leaf
end CollatzConjecture.Row314JointCheap
