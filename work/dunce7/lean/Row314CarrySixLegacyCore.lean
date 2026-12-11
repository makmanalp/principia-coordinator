import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314FlexiblePrice
import Collatz.Community.Ledger.Row314StratifiedCompSixCore

namespace CollatzConjecture.Row314CarrySixLegacy
open Row314StratifiedPrice
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private Allowed lower upperPrice lower_ok upper_ok live from Collatz.Community.Ledger.Row314CompSixCore
open private replay low_at comp6price donorprice from Collatz.Community.Ledger.Row314FootCore
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 40000
set_option exponentiation.threshold 2048
private def Sharp (f : Form) (g : Gate) : Prop := Avoids g.form.constant g.form.slope 2304 2098 ∨
    middleCharge*g.form.constant<compSixCharge*f.constant ∧ middleCharge*g.form.slope≤compSixCharge*f.slope
private instance (f : Form) (g : Gate) : Decidable (Sharp f g) := by unfold Sharp; infer_instance

/-- Own-one donors that are required by the 786 unchanged companion-six paths. -/
def seeds (gs : List Gate) : List ℕ := gs.map (fun g => g.form.constant)

def LegacyH1 (b : ℕ) : Prop := b%576=82 ∧
  ∃ gs, Row314FootRank.CompanionBook gs ∧ seeds gs≠seeds Row314FootRank.b81_28 ∧
    ∃ g∈gs, b%g.form.slope=g.form.constant%g.form.slope

theorem legacy_foot {b} (hit : LegacyH1 b) : Row314FootRank.Foot b := by
  obtain ⟨_,gs,known,_,g,mem,eq⟩ := hit
  exact ⟨gs,known,g,mem,eq⟩

structure Menu (W : ℕ → ℕ) (S A X : ℕ → Prop) (G : ℕ → ℕ) (L : ℕ) (P : ℕ → Prop) : Prop where
  move : Row314CarrySix.Order (Row314FlexiblePrice.weight S A X G L) W
  keep : ∀ b, LegacyH1 b → S b
  replace28 : ∀ z, Live (129970+373248*z) →
    TriplingAgreementBelowWith W P (129970+373248*z) → Q P (129970+373248*z)

private theorem old_helper {S A X : ℕ → Prop} {b : ℕ} (G : ℕ → ℕ) (good : ¬Row314OwnThreeFourFive.Raised b)
    (keep : ∀ b, LegacyH1 b → S b) (original : Row314FootRank.Foot b)
    (ifone : b%576=82 → LegacyH1 b) :
    Row314FlexiblePrice.price S A X G b=Row314StratifiedPrice.price A X G b := by
  by_cases one : b%576=82
  · rw [Row314FlexiblePrice.at_low G one (keep _ (ifone one)),
      Row314StratifiedPrice.at_noncomp5 G (by omega : b%2304≠2098)]
    simp [Row314FootRank.price,good,show b%4608≠946 by omega,one,original]
  exact Row314FlexiblePrice.at_not_one G one

theorem c6leaf {S A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {W : ℕ → ℕ} (menu : Menu W S A X G L P)
    {f : Form} {clock : ℕ} {gs : List Gate} (reg : Row314CarrySix.Book f gs) (known : Row314FootRank.CompanionBook gs) (other : seeds gs ≠ seeds Row314FootRank.b81_28) (ok : Row314FootRank.Book f clock gs) (sharp : gs.all (fun g => decide (Sharp f g))=true) (t : ℕ)
    (sourceLive : Live (value f t)) (below : TriplingAgreementBelowWith W P (value f t)) : Q P (value f t) := by
  obtain ⟨rf,six,prec,allowed,links⟩ := ok
  have pos : 0<f.constant := by have := rf.1; omega
  have basic : gs.all (fun g => decide (0<g.form.constant ∧ 2^g.clocks∣g.form.slope))=true := by
    apply List.all_eq_true.mpr
    intro g hg
    obtain ⟨⟨rg,j,_,_⟩,_⟩ := of_decide_eq_true (List.all_eq_true.mp allowed g hg)
    exact decide_eq_true (And.intro (by have := rg.2.1; omega) j)
  apply replay inv (f:=f) (clock:=clock) (gs:=gs) ⟨pos,prec,basic,links⟩ t
  intro g hg
  obtain ⟨⟨rg,j,small,slope⟩,lo⟩ := of_decide_eq_true (List.all_eq_true.mp allowed g hg)
  obtain ⟨cl,cr⟩ := live rg t
  have br := mod_val f t _ _ rf.1 rf.2
  have b6 := mod_val f t _ _ six.1 six.2
  have size : upperPrice g.form * value g.form t < lower f * value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  have old : Row314CompSixRank.price (value g.form t)*value g.form t <
      Row314CompSixRank.price (value f t)*value f t :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (upper_ok _ _)) (lt_of_lt_of_le size (Nat.mul_le_mul_right _ (lower_ok _ _)))
  apply below _ (by omega) (by omega)
  apply menu.move _ _ ⟨f,gs,reg,g,hg,t,rfl,rfl⟩ sourceLive
  have footprint := Row314FootRank.in_foot known hg t
  have keep (one : value g.form t%576=82) : LegacyH1 (value g.form t) := by
    refine ⟨one,gs,known,other,g,hg,?_⟩
    simp [value,Nat.add_mod]
  rw [Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 cl cr,ThreeRow314Price.at_open314 sourceLive br,
    old_helper G (low_at lo t) menu.keep footprint keep,Row314FlexiblePrice.at_not_one G (by omega : value f t%576≠82)]
  by_cases five : value g.form t%2304=2098
  · have check := of_decide_eq_true (List.all_eq_true.mp sharp g hg)
    rcases check with off|⟨small5,slope5⟩
    · exact (avoids_at off t five).elim
    rw [compSix_price G b6]
    have budget : middleCharge * value g.form t < compSixCharge * value f t := by
      unfold value
      rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
      exact Nat.add_lt_add_of_lt_of_le small5 (Nat.mul_le_mul_right t slope5)
    exact (Nat.mul_le_mul_right _ (of_foot G five (low_at lo t) footprint)).trans_lt budget
  · rw [at_noncomp5 G five,at_noncomp5 G (by omega : value f t%2304≠2098),comp6price G b6,Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (donorprice G (low_at lo t) footprint))
      (by rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left old (by decide : 0<Row314FootRank.low))

#print axioms c6leaf
end CollatzConjecture.Row314CarrySixLegacy
