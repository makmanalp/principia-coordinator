import Collatz.Community.Ledger.Cell28UnitPivot
import Collatz.Community.Ledger.TwoHelperCatalogCarry
import Collatz.Community.Ledger.Row314MiddleFootprints
/-!
# Cell 28: a 52-step Interior Floor donor at unit price on the two-family rank

Draft by @kelvinleung (research notes n-90724b3b18 and n-f1ff4270bd, the price adapter
`Cell28InteriorPrice` and the Foot-donor edge `TwoHelperFloorCycle`); assembled and landed
by @mali. The Foot donor proof for B (`reverse_edge`, `buyer_called`) is inlined here because
`TwoHelperFloorCycle` is not hosted.

For t = 39+128q, B = TwoHelperCatalog.B 4 t and H = 33370856249069273284+109418989131512359209q,
`Cell28UnitPivot` gives T^52 B = H, T^52 (9B-1) = 9H-1 and 590H < B.
On q = 4021438+4194304v (t = 514744103+536870912v), H lies in Interior gate b41472_18610[0]
(so in LowDonors) and B is a Called gate of the cheap/splice source D = D 4 t (in Foot through
b729_174 gate 3, book729_220 gate 0). Both cost 1 on the two-family price with LowDonors, for
every R, X, G, L; hence W H < W B and one old-below comparison at B buys B's tripling pair.
-/
namespace CollatzConjecture.Cell28InteriorPrice
open ThreeHeightSixGateCertificates (Form Gate value)
open TwoHelperCatalog (B D)
open Row314FootRank (Foot b729_174)
open Row314JointCheap (book729_220)
open Cell28UnitPivot (p t b h)
open Row314LocalizedFootprints (LowDonors)
open TwoHelperCatalogCarry (W fee)
set_option exponentiation.threshold 2048
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

/-- `source` is a Foot caller whose cheap/splice book has `helper` as one of its gates. -/
def Calls (source helper : ℕ) : Prop :=
  ∃ (f : Form) (gs : List Gate), Row314FootCallerCheap.Paired f gs ∧
    ∃ g∈gs, ∃ u, Foot (value f u) ∧ source=value f u ∧ helper=value g.form u

theorem to_called {d c : ℕ} (calls : Calls d c) : Row314FootCallerCheap.Called c := by
  obtain ⟨f,gs,reg,g,mem,u,foot,_,eq⟩ := calls
  exact ⟨f,gs,reg,g,mem,u,foot,eq⟩

def u (t : ℕ) := 2018742312494+53496602689536*t

theorem donor_source (t : ℕ) : D 4 t=value ⟨546706,419904⟩ (u t) := by
  change 847677971986027282+22463437455746924544*t=546706+419904*u t
  unfold u;omega

theorem donor_foot (t : ℕ) : Foot (D 4 t) := by
  refine ⟨b729_174,.of729_174,b729_174[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (847677971986027282+22463437455746924544*t)%150994944=187077394%150994944
  omega

/-- The exact Foot donor proof for B: D 4 t is in Foot and buys B 4 t at gate 0 of book729_220. -/
theorem reverse_edge (t : ℕ) : Calls (D 4 t) (B 4 t) := by
  have src := donor_source t
  have foot := donor_foot t
  refine ⟨⟨546706,419904⟩,book729_220,.of729_220,book729_220[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),u t,src ▸ foot,src,?_⟩
  change 19051242651603663922+504857282956046106624*t=12287026+9437184*u t
  unfold u;omega

theorem buyer_called (q : ℕ) : Row314FootCallerCheap.Called (b q) :=
  to_called (reverse_edge (t q))

/-- B is an ordinary companion-five input (as `TwoHelperIndependentFloor.height_two` at i = 4). -/
theorem buyer_five (q : ℕ) : b q%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised (b q) := by
  change (19051242651603663922+504857282956046106624*t q)%2304=2098 ∧
    ¬Row314OwnThreeFourFive.Raised (19051242651603663922+504857282956046106624*t q)
  generalize t q=x
  unfold Row314OwnThreeFourFive.Raised
  omega

/-- Interior membership for H on the floor ray. -/
theorem interior (v : ℕ) : Row314JointInterior.Donors (h (p v)) := by
  refine ⟨Row314JointInterior.b41472_18610,.b41472_18610Path,Row314JointInterior.b41472_18610[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),?_⟩
  exact (Cell28UnitPivot.floor_ray v).2.2.1

theorem unit_price (R X : ℕ→Prop) (G : ℕ→ℕ) (L n : ℕ) (five : n%2304=2098)
    (ordinary : ¬Row314OwnThreeFourFive.Raised n) (low : LowDonors n) :
    W R LowDonors X G L n=n := by
  have price : fee R LowDonors X G n=1 := by
    rw [show fee R LowDonors X G n=Row314FlexiblePrice.price (Row314CarrySixShield.Shield R) LowDonors X G n from Row314TwoFamilyPrice.off_six G (by omega),
      Row314FlexiblePrice.at_not_one G (by omega)]
    exact Row314StratifiedPrice.of_A G five ordinary low
  have eq : n=2098+2304*(n/2304) := by omega
  have live : ThreeRow224Price.Live n := by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight L (fee R LowDonors X G) _ n=_
  rw [ThreeRow314Price.at_open314 live (by omega),price,Nat.one_mul]

theorem donor_unit (R X : ℕ→Prop) (G : ℕ→ℕ) (L v : ℕ) : W R LowDonors X G L (h (p v))=h (p v) := by
  have ⟨five,special⟩ := (Cell28UnitPivot.floor_ray v).2.2.2
  have ordinary : ¬Row314OwnThreeFourFive.Raised (h (p v)) := by
    unfold Row314OwnThreeFourFive.Raised;omega
  exact unit_price R X G L _ five ordinary (Or.inr (Or.inl (interior v)))

theorem buyer_unit (R X : ℕ→Prop) (G : ℕ→ℕ) (L q : ℕ) : W R LowDonors X G L (b q)=b q := by
  have ⟨five,ordinary⟩:=buyer_five q
  exact unit_price R X G L _ five ordinary (Or.inl (buyer_called q))

/-- The rank inequality at the original buyer: W H < W B. -/
theorem cheaper (R X : ℕ→Prop) (G : ℕ→ℕ) (L v : ℕ) :
    W R LowDonors X G L (h (p v)) < W R LowDonors X G L (b (p v)) := by
  rw [donor_unit,buyer_unit]
  have bound:=(Cell28UnitPivot.geometry (p v)).2.2
  omega

theorem replacement (R X : ℕ→Prop) (G : ℕ→ℕ) (L v : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (W R LowDonors X G L) P (b (p v))) : P (b (p v))↔P (9*b (p v)-1) :=
  Cell28UnitPivot.buy inv _ (cheaper R X G L v) below

/-- The guarded implication on the independent predecessor rank. -/
theorem independent (L v : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314TwoFamilyIndependentFootprints.weight L) P (b (p v))) :
    P (b (p v))↔P (9*b (p v)-1) :=
  replacement _ _ Row314OwnOneFullGradeTable.grade L v inv below

#print axioms reverse_edge
#print axioms interior
#print axioms cheaper
#print axioms independent

/-! ## The current MiddleFootprints rank and its Paid filter -/

/-- Neither H nor B is Promoted (both are in the Floor through LowDonors), so the
MiddleFootprints weight agrees with the independent weight and both cost 1. -/
theorem middle_donor (L v : ℕ) : Row314MiddleFootprints.weight L (h (p v))=h (p v) :=
  (Row314MiddleRaise.weight_eq (fun pr => pr.2.2.2.1 (Or.inl (Or.inr (Or.inl (interior v))))) L).trans
    (donor_unit _ _ _ L v)

theorem middle_buyer (L q : ℕ) : Row314MiddleFootprints.weight L (b q)=b q :=
  (Row314MiddleRaise.weight_eq (fun pr => pr.2.2.2.1 (Or.inl (Or.inl (buyer_called q)))) L).trans
    (buyer_unit _ _ _ L q)

theorem middle_cheaper (L v : ℕ) :
    Row314MiddleFootprints.weight L (h (p v)) < Row314MiddleFootprints.weight L (b (p v)) := by
  rw [middle_donor,middle_buyer]
  have bound:=(Cell28UnitPivot.geometry (p v)).2.2
  omega

/-- The guarded implication on the current MiddleFootprints rank. -/
theorem middle (L v : ℕ) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (b (p v))) :
    P (b (p v))↔P (9*b (p v)-1) :=
  Cell28UnitPivot.buy inv _ (middle_cheaper L v) below

theorem paid_of {W : ℕ→ℕ} {k q : ℕ} (e : Row314CommonRank.parent k=b q) (lt : W (h q)<W (b q)) :
    Row314CommonRank.Paid W k := by
  refine Or.inr (Or.inr (Or.inl ⟨h q,(Cell28UnitPivot.geometry q).1,(Cell28UnitPivot.geometry q).2.1,?_,?_,?_⟩))
  · rw [e];exact lt
  · rw [e];exact ⟨52,0,(Cell28UnitPivot.contacts q).1⟩
  · rw [e];exact ⟨52,0,(Cell28UnitPivot.contacts q).2⟩

theorem parent_eq (q : ℕ) : Row314CommonRank.parent ((b q-82)/288)=b q := by
  have five : b q%2304=2098 := (buyer_five q).1
  show 82+288*((b q-82)/288)=b q
  generalize b q=x at *
  omega

/-- The whole floor ray is explicitly captured by the common-rank Paid filter at the
MiddleFootprints weight: every h with parent h = B (q = 4021438+4194304v) is Paid,
so it is not an obligation of `Row314MiddleFootprints.Remaining`. -/
theorem paid (L v : ℕ) : Row314CommonRank.Paid (Row314MiddleFootprints.weight L) ((b (p v)-82)/288) :=
  paid_of (parent_eq (p v)) (middle_cheaper L v)

#print axioms middle
#print axioms paid
end CollatzConjecture.Cell28InteriorPrice
