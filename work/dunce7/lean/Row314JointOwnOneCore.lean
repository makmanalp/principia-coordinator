import Collatz.Community.Ledger.Row314JointOwnOneDonors
import Collatz.Community.Ledger.Row314JointPrice
import Collatz.Community.Ledger.Row314OwnOneFullGradeTable

namespace CollatzConjecture.Row314JointOwnOne

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314FootRank (factor Foot)
open Row314FootOne (Ticket Book)
open Row314JointPrice (weight)
open Row314OwnOneFullGradeTable (grade)
open private replay from Collatz.Community.Ledger.Row314FootCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private price_source price_target table_ok cap from Collatz.Community.Ledger.Row314FootOne

def CoveredAt (q : ℕ) : Prop :=
  ∀ {P : ℕ → Prop} {L : ℕ} {E : ℕ → Prop}, (∀ b, Donors b → E b) →
    (∀ n, P n ↔ P (shortcutStep n)) → 0 < grade q → Live (82+576*q) → ¬ Foot (82+576*q) →
    TriplingAgreementBelowWith (weight E grade L) P (82+576*q) → Q P (82+576*q)

theorem jointLeaf {E : ℕ → Prop} (included : ∀ b, Donors b → E b) {G : ℕ → ℕ}
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {f : Form} {clock level period : ℕ} {rs : List Ticket} (known : Accepted rs)
    (check : Book G f clock level period rs) (t : ℕ) (live : Live (value f t)) (no : ¬ Foot (value f t))
    (below : TriplingAgreementBelowWith (weight E G L) P (value f t)) : Q P (value f t) := by
  obtain ⟨⟨own,stride⟩,st,legal,good⟩ := check
  have one := mod_val f t _ _ own stride
  have charge := price_source one no (table_ok st t one)
  have sourcePrice := Row314JointPrice.at_noncomp5 (E:=E) G
    (by omega : value f t%2304≠2098)
  apply replay inv legal t
  intro g hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
  obtain ⟨safe,row,flat,lo,range,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp good r hr)
  have gr := mod_val r.gate.form t _ _ row flat
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have donorPrice : Row314JointPrice.price E G (value r.gate.form t) =
      Row314FootRank.price G (value r.gate.form t) := by
    by_cases five : value r.gate.form t%2304=2098
    · exact Row314JointPrice.at_keep G (Row314JointPrice.keep_of_extra (included _ (donor_of_mem known hr five)))
    exact Row314JointPrice.at_noncomp5 G five
  have cost := price_target (G:=G) lo range t
  have size : cap r*value r.gate.form t<factor level*value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  apply below _ (by omega) (by omega)
  rw [weight,ThreeRow314Price.at_open314 gl gr,ThreeRow314Price.at_open314 live (by omega),
      donorPrice,sourcePrice,charge]
  exact (Nat.mul_le_mul_right _ cost).trans_lt size

end CollatzConjecture.Row314JointOwnOne
