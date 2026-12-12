import Collatz.Community.Ledger.NativeUpperPathAPI
import Collatz.Community.Ledger.Row314BinarySeed
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog

/-! Price conditions for all 5135 helpers in the physical ray 40 certificate of n-701f926494. -/
namespace CollatzConjecture.RayPackedStock
open ThreeHeightSixGateCertificates (Gate Form value)
open Row314FootInterior (Receipt)
open Row314JointInterior (PathData)
open Row314FootRank (Foot CompanionBook)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314StratifiedPrice (Floor)
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 2048

def buyer (z : ℕ) := 27023769890578+21134460321792*z
def Ready (a s : ℕ) : Prop :=
  ∀ z, let c := a+s*z
       Floor LowDonors c ∧ c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧ c<2^30*buyer z

def ordinary (a s : ℕ) : Prop :=
  a%2304=2098 ∧ s%9437184=0 ∧ a%9437184≠6010930 ∧
  a<2^30*27023769890578 ∧ s≤2^30*21134460321792
instance (a s : ℕ) : Decidable (ordinary a s) := by unfold ordinary;infer_instance

theorem admitFloor {a s : ℕ} (ok : ordinary a s)
    (f : ∀ z, Floor LowDonors (a+s*z)) : Ready a s := by
  obtain ⟨five,step,nr,l,r⟩:=ok
  intro z
  have mul : (s*z)%9437184=0 := by rw [Nat.mul_mod,step];simp
  have lt : a+s*z<2^30*buyer z := by
    unfold buyer
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right _ r)
  exact ⟨f z,by omega,by unfold Row314OwnThreeFourFive.Raised;omega,lt⟩

theorem interior {rs : List Receipt} (book : PathData rs) (i : ℕ) (hi : i<rs.length)
    (a s : ℕ) (ok : ordinary a s)
    (eq : a%rs[i].gate.form.slope=rs[i].gate.form.constant%rs[i].gate.form.slope ∧
        s%rs[i].gate.form.slope=0) : Ready a s := by
  apply admitFloor ok
  intro z
  refine .inl (.inr (.inl ⟨rs,book,rs[i],List.getElem_mem _,?_⟩))
  rw [Nat.add_mod,Nat.mul_mod,eq.2,eq.1];simp

theorem companion {gs : List Gate} (book : CompanionBook gs)
    (i : ℕ) (hi : i<gs.length) (a s : ℕ)
    (eq : a%gs[i].form.slope=gs[i].form.constant%gs[i].form.slope ∧ s%gs[i].form.slope=0)
    (z : ℕ) : Foot (a+s*z) := by
  refine ⟨gs,book,gs[i],List.getElem_mem _,?_⟩
  rw [Nat.add_mod,Nat.mul_mod,eq.2,eq.1];simp

theorem called {f : Form} {gs ts : List Gate} (pair : Row314FootCallerCheap.Paired f gs)
    (book : CompanionBook ts) (i j : ℕ) (hi : i<gs.length) (hj : j<ts.length)
    (u p a s : ℕ) (ok : ordinary a s)
    (eq : a=gs[i].form.constant+gs[i].form.slope*u ∧ s=gs[i].form.slope*p ∧
      (f.constant+f.slope*u)%ts[j].form.slope=ts[j].form.constant%ts[j].form.slope ∧
      (f.slope*p)%ts[j].form.slope=0) : Ready a s := by
  apply admitFloor ok
  intro z
  refine .inl (.inl ⟨f,gs,pair,gs[i],List.getElem_mem _,u+p*z,?_,?_⟩)
  · unfold value
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc]
    exact companion book j hj _ _ eq.2.2 z
  · rw [eq.1,eq.2.1];unfold value;ring

theorem from127 {ts : List Gate} (book : CompanionBook ts)
    (i : ℕ) (hi : i<ts.length) (u p a s : ℕ) (ok : ordinary a s)
    (eq : a=36658+82944*u ∧ s=82944*p ∧
      (65170+147456*u)%ts[i].form.slope=ts[i].form.constant%ts[i].form.slope ∧
      (147456*p)%ts[i].form.slope=0) : Ready a s := by
  apply admitFloor ok
  intro z
  refine .inr (.inl ⟨u+p*z,?_,?_⟩)
  · change a+s*z=82+288*(127+288*(u+p*z))
    rw [eq.1,eq.2.1];ring
  · change Foot (82+288*(226+512*(u+p*z)))
    rw [show 82+288*(226+512*(u+p*z))=65170+147456*u+147456*p*z by ring]
    exact companion book i hi _ _ eq.2.2 z

#print axioms interior
#print axioms called
#print axioms from127
end CollatzConjecture.RayPackedStock

namespace CollatzConjecture.RayPacked
open ThreeHeightSixGateCertificates (Gate Form)
open Row314FootInterior (Receipt)
open Row314JointInterior (PathData)
open Row314FootRank (CompanionBook)
open RayPackedStock (Ready ordinary interior called from127)

structure Entry where
  form : NativeUpperPathAPI.Form
  paid : Ready form.a form.s

def S (e j : ℕ) := 2^e * 3^j
def A (e j d : ℕ) :=
  S e j * 27023769890578 / 21134460321792 + (if d%2=0 then d/2 else 0)
    - (if d%2=1 then (d+1)/2 else 0)

def I {rs : List Receipt} (b : PathData rs) (i e j d : ℕ)
    (hi : i<rs.length := by decide +kernel)
    (ok : ordinary (A e j d) (S e j) := by decide +kernel)
    (eq : A e j d%rs[i].gate.form.slope=rs[i].gate.form.constant%rs[i].gate.form.slope ∧
        S e j%rs[i].gate.form.slope=0 := by decide +kernel) : Entry :=
  ⟨⟨A e j d,S e j,e⟩,interior b i hi _ _ ok eq⟩

def U (g : Gate) (a : ℕ) := (a-g.form.constant)/g.form.slope
def V (g : Gate) (s : ℕ) := s/g.form.slope

def P {f : Form} {gs ts : List Gate} (pair : Row314FootCallerCheap.Paired f gs)
    (b : CompanionBook ts) (i k e j d : ℕ)
    (hi : i<gs.length := by decide +kernel) (hk : k<ts.length := by decide +kernel)
    (ok : ordinary (A e j d) (S e j) := by decide +kernel)
    (eq : A e j d=gs[i].form.constant+gs[i].form.slope*U gs[i] (A e j d) ∧
      S e j=gs[i].form.slope*V gs[i] (S e j) ∧
      (f.constant+f.slope*U gs[i] (A e j d))%ts[k].form.slope=ts[k].form.constant%ts[k].form.slope ∧
      (f.slope*V gs[i] (S e j))%ts[k].form.slope=0 := by decide +kernel) : Entry :=
  ⟨⟨A e j d,S e j,e⟩,called pair b i k hi hk (U gs[i] (A e j d)) (V gs[i] (S e j)) _ _ ok eq⟩

def F {ts : List Gate} (b : CompanionBook ts) (i e j d : ℕ)
    (hi : i<ts.length := by decide +kernel)
    (ok : ordinary (A e j d) (S e j) := by decide +kernel)
    (eq : A e j d=36658+82944*((A e j d-36658)/82944) ∧
      S e j=82944*(S e j/82944) ∧
      (65170+147456*((A e j d-36658)/82944))%ts[i].form.slope=ts[i].form.constant%ts[i].form.slope ∧
      (147456*(S e j/82944))%ts[i].form.slope=0 := by decide +kernel) : Entry :=
  ⟨⟨A e j d,S e j,e⟩,from127 b i hi ((A e j d-36658)/82944) (S e j/82944) _ _ ok eq⟩

theorem valid (xs : List Entry) {g : NativeUpperPathAPI.Form} (mem : g ∈ xs.map Entry.form) :
    Ready g.a g.s := by
  obtain ⟨x,_,rfl⟩:=List.mem_map.mp mem
  exact x.paid
#print axioms valid
end CollatzConjecture.RayPacked
