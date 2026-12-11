import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneCore
import Collatz.Community.Ledger.Row314MiddleRaise
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneBooks
import Collatz.Community.Ledger.Row314TwoFamilyPrice
import Collatz.Community.Ledger.Row314DeepStableOwnOneCore
import Collatz.Community.Ledger.Row314FlexiblePrice
import Collatz.Community.Ledger.Row314JointOwnOneDonors
import Collatz.Community.Ledger.Row314OwnOneFullGradeTable

namespace CollatzConjecture.Row314MiddleOwnOne
open Row314TwoFamilyIndependentOne (Used SixDonor)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314FootRank (low factor Foot idx)
open Row314FootOne (Ticket Book)
open Row314OwnOneFullGradeTable (grade)
open Row314JointOwnOne
open private replay low_at from Collatz.Community.Ledger.Row314FootCore
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private table_ok cap from Collatz.Community.Ledger.Row314FootOne


open Row314IndependentOwnOne (Supported SafeDonors)
def FiveDonor (b : ℕ) : Prop := b%2304=2098 ∧
  ∃ rs, Used rs ∧ ∃ r∈rs, ∃ t, b=value r.gate.form t
structure Tariff (fee : ℕ → ℕ) : Prop where
  own : ∀ b, b%576=82 → fee b ≤ factor (grade (idx b))
  five : ∀ b, ¬Row314OwnThreeFourFive.Raised b → Supported b → FiveDonor b → fee b ≤ low * Row314CompSixRank.scale
  other : ∀ b, ¬ Row314OwnThreeFourFive.Raised b → b%576≠82 → b%2304≠2098 →
    (b%4608=946 → SixDonor b) → fee b ≤ low * Row314CompSixRank.scale

def CanPay (fee : ℕ → ℕ) (b : ℕ) : Prop := factor (grade (idx b)) ≤ fee b

def CoveredAt (q : ℕ) : Prop :=
  ∀ {P : ℕ → Prop} {L ceiling : ℕ} {fee : ℕ → ℕ}, Tariff fee →
    (∀ n, P n ↔ P (shortcutStep n)) → 0 < grade q → Live (82+576*q) → CanPay fee (82+576*q) →
    TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (82+576*q) → Q P (82+576*q)

theorem leaf {fee : ℕ → ℕ} (tariff : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} {f : Form} {clock level period : ℕ}
    {rs : List Ticket} (active : Used rs) (known : SafeDonors rs) (check : Book grade f clock level period rs) (t : ℕ)
    (live : Live (value f t)) (charge : CanPay fee (value f t))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (value f t)) :
    Q P (value f t) := by
  obtain ⟨⟨own,stride⟩,st,legal,good⟩ := check
  have one := mod_val f t _ _ own stride
  change factor (grade (idx (value f t))) ≤ fee (value f t) at charge
  have deg : grade (idx (value f t))=level := table_ok st t one
  rw [deg] at charge
  apply replay inv legal t
  intro g hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
  obtain ⟨safe,row,flat,lo,range,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp good r hr)
  have gr := mod_val r.gate.form t _ _ row flat
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have cost : fee (value r.gate.form t) ≤ cap r := by
    by_cases h1 : value r.gate.form t%576=82
    · have hit : ¬ Avoids r.gate.form.constant r.gate.form.slope 576 82 :=
        fun av => avoids_at av t h1
      rw [cap, if_neg hit]
      exact (tariff.own _ h1).trans (Row314FootRank.factor_mono (table_ok (range.resolve_left hit) t h1))
    have base : fee (value r.gate.form t) ≤ low*Row314CompSixRank.scale := by
      by_cases h5 : value r.gate.form t%2304=2098
      · exact tariff.five _ (low_at lo t) (known r hr t h5) ⟨h5,rs,active,r,hr,t,rfl⟩
      exact tariff.other _ (low_at lo t) h1 h5 (fun six => ⟨six,rs,active,r,hr,t,rfl⟩)
    apply base.trans
    unfold cap
    split
    · exact Nat.le_refl _
    · exact Row314FootRank.factor_ge _
  have size : cap r * value r.gate.form t < factor level * value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  apply below _ (by omega) (by omega)
  rw [ThreeRow314Price.at_open314 gl gr,ThreeRow314Price.at_open314 live (by omega)]
  exact (Nat.mul_le_mul_right _ cost).trans_lt (size.trans_le (Nat.mul_le_mul_right _ charge))

#print axioms leaf
end CollatzConjecture.Row314MiddleOwnOne
