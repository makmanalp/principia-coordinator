import Collatz.Community.Ledger.HeightTwoLargePurchase
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.HeightTwoChainKernel
open Function TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open ThreeHeightSixGateCertificates (Form Gate Leaf value upper endpoint connects Avoids)
open private avoids_at mod_val endpoints_labels
  from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 19000
set_option maxHeartbeats 2200000

def source (l : Leaf) : Form := ⟨946+1152*l.seed,1152*l.period⟩

def ordinary (f : Form) : Prop :=
  (f.constant%144=91 ∧ f.slope%144=0 ∧ Avoids f.constant f.slope 128 43) ∨
  (f.constant%576=244 ∧ f.slope%576=0)

instance (f : Form) : Decidable (ordinary f) := by
  unfold ordinary
  infer_instance

private theorem ordinary_at {f : Form} (h : ordinary f) (k : ℕ) :
    W (value f k)=81000*value f k ∧ value f k%9=1 := by
  rcases h with ⟨a,b,c⟩|⟨a,b⟩
  · have row := mod_val f k 144 91 a b
    have other := avoids_at c k
    change value f k%128≠43 at other
    exact ⟨HeightTwoLiteralPrice.donor (Or.inl ⟨row,other⟩),by omega⟩
  · have row := mod_val f k 576 244 a b
    exact ⟨HeightTwoLiteralPrice.donor (Or.inr row),by omega⟩

def gateValid (caller : Form) (g : Gate) : Prop :=
  0<g.form.constant ∧ 2^g.clocks∣g.form.slope ∧ ordinary g.form ∧
    81000*g.form.constant<16384000*caller.constant ∧
    81000*g.form.slope≤16384000*caller.slope

instance (caller : Form) (g : Gate) : Decidable (gateValid caller g) := by
  unfold gateValid
  infer_instance

private theorem gate_price {caller : Form} {g : Gate} (valid : gateValid caller g) (k : ℕ) :
    81000*value g.form k<16384000*value caller k := by
  obtain ⟨_,_,_,base,slope⟩ := valid
  calc
    _ = 81000*g.form.constant+(81000*g.form.slope)*k := by unfold value;ring
    _ < 16384000*caller.constant+(16384000*caller.slope)*k :=
      Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right k slope)
    _ = _ := by unfold value;ring

private theorem gate_label {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {caller : Form} {g : Gate} (valid : gateValid caller g) {k : ℕ}
    (cost : W (value caller k)=16384000*value caller k)
    (below : TriplingAgreementBelowWith W P (value caller k)) :
    P (value g.entry k) ↔ P (value g.exit k) := by
  have price := gate_price valid k
  obtain ⟨pos,fit,row,_,_⟩ := valid
  obtain ⟨paid,unit⟩ := ordinary_at row k
  have receipt : W (value g.form k)<W (value caller k) := by
    rwa [paid,cost]
  have q := below (value g.form k) (by unfold value;omega) unit receipt
  obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=k) pos fit
  have both := lo.symm.trans (q.trans hi)
  cases flip : g.backwards
  · simpa [Gate.entry,Gate.exit,flip] using both
  · simpa [Gate.entry,Gate.exit,flip] using both.symm

private theorem chain_label {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    {caller : Form} {gs : List Gate} {left right : Form}
    (paid : gs.all (fun g => decide (gateValid caller g))=true)
    (link : connects left gs right=true) {k : ℕ}
    (cost : W (value caller k)=16384000*value caller k)
    (below : TriplingAgreementBelowWith W P (value caller k)) :
    P (value left k) ↔ P (value right k) := by
  induction gs generalizing left with
  | nil =>
    have eq : left=right := of_decide_eq_true link
    rw [eq]
  | cons g gs ih =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp paid
    obtain ⟨e,t⟩ := Bool.and_eq_true_iff.mp link
    have eq : left=g.entry := of_decide_eq_true e
    rw [eq]
    exact (gate_label inv (of_decide_eq_true h₁) cost below).trans (ih h₂ t)

def valid (l : Leaf) : Prop :=
  0<l.period ∧ l.seed<l.period ∧ 2^l.clocks∣(source l).slope ∧
    (l.gates.all fun g => decide (gateValid (source l) g))=true ∧
    connects (endpoint (source l) l.clocks) l.gates (endpoint (upper (source l)) l.clocks)=true

instance (l : Leaf) : Decidable (valid l) := by
  unfold valid
  infer_instance

theorem source_at (l : Leaf) (k : ℕ) :
    value (source l) k=HeightTwoLiteralPrice.parent (l.seed+l.period*k) := by
  unfold source value HeightTwoLiteralPrice.parent
  dsimp only
  ring

theorem pay {l : Leaf} (ok : valid l) (k : ℕ) {P : ℕ→Prop}
    (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith W P (value (source l) k)) :
    Q P (value (source l) k) := by
  have cost : W (value (source l) k)=16384000*value (source l) k := by
    rw [source_at,HeightTwoLiteralPrice.price]
  obtain ⟨_,_,fit,paid,word⟩ := ok
  have pos : 0<(source l).constant := by change 0<946+1152*l.seed;omega
  obtain ⟨a,b⟩ := endpoints_labels inv (k:=k) pos fit
  exact a.trans ((chain_label inv paid word cost below).trans b.symm)

#print axioms source_at
#print axioms pay
end CollatzConjecture.HeightTwoChainKernel
