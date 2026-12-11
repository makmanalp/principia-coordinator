import Collatz.Community.Ledger.Row314Cell28FloorSubstitution
import Collatz.Community.Ledger.Row314TwoDonorCuts

/-! A finite test for buying both intermediate comparisons of the cell-28 path at its original caller.
The four clocks in a leg may differ. The two terminal comparisons can be used in either direction. -/
namespace CollatzConjecture.Row314Cell28FloorCover
open ThreeHeightSixGateCertificates (Form value endpoint upper Safe)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open private endpoints_labels mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private path_labels from Collatz.Community.Ledger.Row314Cell28FloorSubstitution
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 4096

def head : Fin 13 → ℕ := ![31129325362, 102956847922, 64302142258, 132185465650, 810292663090, 14296163122, 655673840434, 83629495090, 501055017778, 678889313074, 833508135730, 524270490418, 136054711090]
def increment : Fin 13 → ℕ := ![19327352832, 57982058496, 57982058496, 77309411328, 463856467968, 9663676416, 463856467968, 57982058496, 463856467968, 463856467968, 463856467968, 463856467968, 77309411328]

structure Leg where
  gate : Fin 13
  start : ℕ
  slope : ℕ
  flip : Bool
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ

def Leg.terminal (x : Leg) : Form := ⟨head x.gate+increment x.gate*x.start,x.slope⟩
def arm (f : Form) (side : Bool) := if side then upper f else f

structure Cover where
  center : ℕ
  precision : ℕ
  left : Leg
  right : Leg

def Cover.param (c : Cover) (z : ℕ) := c.center+2^c.precision*z
def Cover.b (c : Cover) : Form := ⟨TwoHelperCatalog.B 4 c.center, TwoHelperCatalog.stepB 4*2^c.precision⟩
def Cover.d (c : Cover) : Form := ⟨TwoHelperCatalog.D 4 c.center, TwoHelperCatalog.stepD 4*2^c.precision⟩
def Cover.e (c : Cover) : Form := ⟨TwoHelperCatalog.E 4 c.center, TwoHelperCatalog.stepE 4*2^c.precision⟩

def Ready (f : Form) : Prop := Safe f ∧ f.constant%288=82 ∧ f.slope%288=0
instance (f : Form) : Decidable (Ready f) := by unfold Ready; infer_instance

/-- The four fixed excursions and the two affine size tests certify the whole progression.
The gate stride condition keeps the same physical unit-fee donor at every parameter. -/
def Leg.Valid (x : Leg) (f b : Form) : Prop :=
  let g := x.terminal
  0<f.constant ∧ 0<g.constant ∧ Ready g ∧ increment x.gate ∣ g.slope ∧
  g.constant<b.constant ∧ g.slope≤b.slope ∧
  2^x.i ∣ f.slope ∧ 2^x.j ∣ g.slope ∧ 2^x.k ∣ f.slope ∧ 2^x.l ∣ g.slope ∧
  endpoint f x.i = endpoint (arm g x.flip) x.j ∧
  endpoint (upper f) x.k = endpoint (arm g (!x.flip)) x.l
instance (x : Leg) (f b : Form) : Decidable (x.Valid f b) := by unfold Leg.Valid; infer_instance

def Cover.Valid (c : Cover) : Prop := Ready c.b ∧ c.left.Valid c.d c.b ∧ c.right.Valid c.e c.b
instance (c : Cover) : Decidable c.Valid := by unfold Cover.Valid; infer_instance

private theorem member (i : Fin 13) (t : ℕ) : Row314DirectSupport.Donors (head i+increment i*t) := by
  fin_cases i
  · exact .gate0 _
  · exact .gate1 _
  · exact .gate2 _
  · exact .gate3 _
  · exact .gate4 _
  · exact .gate5 _
  · exact .gate6 _
  · exact .gate7 _
  · exact .gate8 _
  · exact .gate9 _
  · exact .gate10 _
  · exact .gate11 _
  · exact .gate12 _

private theorem at_leg (x : Leg) (z : ℕ) (stride : increment x.gate ∣ x.terminal.slope) :
    Row314DirectSupport.Donors (value x.terminal z) := by
  obtain ⟨v,hv⟩ := stride
  change Row314DirectSupport.Donors (head x.gate+increment x.gate*x.start+x.terminal.slope*z)
  rw [hv, Nat.mul_assoc, Nat.add_assoc, ←Nat.mul_add]
  exact member x.gate _

private theorem live {f : Form} (r : Ready f) (z : ℕ) : Live (value f z) :=
  ThreeRow224Price.live_of_cheap (ThreeHeightSixGateCertificates.safe_at r.1 z).1
    (Or.inr (mod_val f z _ _ r.2.1 r.2.2))

/-- Eliminate an intermediate comparison without comparing its own price to the outer caller. -/
theorem Leg.pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {U : ℕ → Prop}
    {x : Leg} {f b : Form} (r : Ready b) (v : x.Valid f b) (z : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight U L) P (value b z)) : Q P (value f z) := by
  obtain ⟨fp,gp,gr,dvd,h,s,ai,cj,ak,cl,left,right⟩ := v
  have donor := at_leg x z dvd
  have row := mod_val x.terminal z _ _ gr.2.1 gr.2.2
  have key := Row314MiddleThreeFloorCuts.direct_key (E:=U) L (live gr z) donor
  have cap := Row314MiddleThreeFloorCuts.caller_lower (E:=U) L (live r z)
    (mod_val b z _ _ r.2.1 r.2.2)
  have less : value x.terminal z < value b z := Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_right z s)
  have fund : Q P (value x.terminal z) := below _ (by omega) (by omega)
    (key.trans_lt (less.trans_le cap))
  have lhs := (endpoints_labels inv (f:=f) (j:=x.i) (k:=z) fp ai).1
  have rhs := (endpoints_labels inv (f:=f) (j:=x.k) (k:=z) fp ak).2
  have m := endpoints_labels inv (f:=x.terminal) (j:=x.j) (k:=z) gp cj
  have n := endpoints_labels inv (f:=x.terminal) (j:=x.l) (k:=z) gp cl
  rw [left] at lhs
  rw [right] at rhs
  cases orient : x.flip
  · simp only [arm,orient,Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at lhs rhs
    exact (lhs.trans m.1.symm).trans (fund.trans (n.2.trans rhs.symm))
  · simp only [arm,orient,Bool.not_true,Bool.false_eq_true, ite_false, ite_true] at lhs rhs
    exact (lhs.trans m.2.symm).trans (fund.symm.trans (n.1.trans rhs.symm))

theorem Cover.pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} {U : ℕ → Prop}
    {c : Cover} (v : c.Valid) (z : ℕ)
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight U L) P (value c.b z)) : Q P (value c.b z) := by
  have p := TwoHelperCatalog.contacts 4 (c.param z)
  have eqB : TwoHelperCatalog.B 4 (c.param z)=value c.b z := by unfold Cover.param Cover.b TwoHelperCatalog.B value; dsimp; ring
  have eqD : TwoHelperCatalog.D 4 (c.param z)=value c.d z := by unfold Cover.param Cover.d TwoHelperCatalog.D value; dsimp; ring
  have eqE : TwoHelperCatalog.E 4 (c.param z)=value c.e z := by unfold Cover.param Cover.e TwoHelperCatalog.E value; dsimp; ring
  rw [eqB,eqD,eqE] at p
  exact path_labels inv p (Leg.pay inv v.1 v.2.1 z below) (Leg.pay inv v.1 v.2.2 z below)

def Covered (h : ℕ) : Prop :=
  ∃ c : Cover, c.Valid ∧ ∃ z, Row314TariffBottom.parent h=value c.b z

theorem covered_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L h : ℕ} {U : ℕ → Prop}
    (hit : Covered h) : Row314TariffBottom.Goal (Row314MiddleRaise.weight U L) P h := by
  obtain ⟨c,valid,z,e⟩ := hit
  intro below
  rw [e] at below ⊢
  exact Cover.pay inv valid z below

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314BuyerFootprints.Explicit L h → ¬Row314CommonRank.Paid (Row314BuyerFootprints.weight L) h →
    ¬Row314TwoDonorCuts.Cut h → ¬Covered h → Row314TariffBottom.Goal (Row314BuyerFootprints.weight L) P h

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne := by
  rw [Row314TwoDonorCuts.open_steps_iff_buyer_remaining big]
  constructor
  · intro old h scope unpaid oldCut _
    exact old h scope unpaid oldCut
  intro next h scope unpaid oldCut
  by_cases hit : Covered h
  · exact covered_pay invariant hit
  exact next h scope unpaid oldCut hit

/-- All cell-28 terminal substitutions lie outside the nine previously bought catalog rays. -/
theorem separate_catalog (z t : ℕ) (i : Fin 10) (other : i≠4) :
    TwoHelperCatalog.B 4 z ≠ TwoHelperCatalog.B i t := by
  have separate : ∀ j : Fin 10, j≠4 →
      ThreeHeightSixGateCertificates.Avoids (TwoHelperCatalog.baseB 4)
      (TwoHelperCatalog.stepB 4) (TwoHelperCatalog.stepB j)
      (TwoHelperCatalog.baseB j % TwoHelperCatalog.stepB j) := by
    decide +kernel
  have h := avoids_at (separate i other) z
  intro eq
  change TwoHelperCatalog.baseB 4+TwoHelperCatalog.stepB 4*z=
    TwoHelperCatalog.baseB i+TwoHelperCatalog.stepB i*t at eq
  rw [eq] at h
  exact h (by rw [Nat.add_mul_mod_self_left])

#print axioms Cover.pay
#print axioms covered_pay
#print axioms open_steps_iff_remaining
theorem disjoint {h : ℕ} (hit : Covered h) : ¬Row314TwoDonorCuts.Cut h := by
  obtain ⟨c,_,z,eq⟩ := hit
  rintro ⟨i,other,t,name⟩
  apply separate_catalog (c.param z) t i other
  rw [←name,eq]
  unfold Cover.param Cover.b TwoHelperCatalog.B value
  dsimp
  ring

#print axioms disjoint
end CollatzConjecture.Row314Cell28FloorCover
