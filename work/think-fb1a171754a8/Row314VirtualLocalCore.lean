import Collatz.Community.Ledger.Row314VirtualDiscount
import Collatz.Community.Ledger.Row314StratDirectCore

namespace CollatzConjecture.Row314VirtualLocalRays
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314JointCheap (Known ExtraCheap)
open Row314StratifiedPrice (weight price)
open private Legal replay low_at from Collatz.Community.Ledger.Row314FootCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option exponentiation.threshold 2048

/-- A checked lower-fee receipt at the actual parent, including its exact path parameter. -/
def Eligible (A : ℕ → Prop) (b : ℕ) : Prop := ∃ (f : Form) (clock : ℕ) (gs : List Gate) (t : ℕ),
  Known gs ∧ Row314CheapOne.Book f clock gs ∧ Live b ∧ b=value f t ∧ ∀ g∈gs, A (value g.form t)

noncomputable def virtual (A : ℕ → Prop) (W : ℕ → ℕ) (b : ℕ) : ℕ := by
  classical
  exact if Eligible A b then Row314FootRank.low*b else W b

private theorem own {A : ℕ → Prop} {b : ℕ} (h : Eligible A b) : b%576=82 := by
  obtain ⟨f,clock,gs,t,_,bk,_,rfl,_⟩ := h
  exact mod_val f t _ _ bk.1.1 bk.1.2

theorem buy {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L b : ℕ}
    (below : TriplingAgreementBelowWith (weight A X G L) P b)
    {c : ℕ} (cp : 0<c) (unit : c%9=1) (hit : Eligible A c)
    (budget : Row314FootRank.low*c < weight A X G L b) : Q P c := by
  classical
  apply Row314VirtualDiscount.virtual_below (V:=virtual A (weight A X G L)) ?_ below c cp unit
  · simpa [virtual,hit] using budget
  intro d _ _ changeFee prev
  by_cases hd : Eligible A d
  · obtain ⟨f,clock,gs,t,known,book,live,ef,shield⟩ := hd
    obtain ⟨⟨fc,fs⟩,legal,allowed⟩ := book
    subst d
    apply replay inv legal t
    intro gate hg
    obtain ⟨safe,comp,flat,lo,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp allowed gate hg)
    have gr := mod_val gate.form t _ _ comp flat
    have gr288 : value gate.form t%288=82 := by omega
    have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr288)
    have notEligible : ¬ Eligible A (value gate.form t) := fun h => by have := own h; omega
    have oldEligible : Eligible A (value f t) := ⟨f,clock,gs,t,known,⟨⟨fc,fs⟩,legal,allowed⟩,live,rfl,shield⟩
    apply prev _ (by omega) (by omega)
    rw [virtual,if_neg notEligible,virtual,if_pos oldEligible,weight,ThreeRow314Price.at_open314 gl gr288,
      Row314StratifiedPrice.of_A G gr (low_at lo t) (shield gate hg),Nat.one_mul]
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  · simp [virtual,hd] at changeFee

#print axioms buy
end CollatzConjecture.Row314VirtualLocalRays
