import Collatz.Community.Ledger.Row314FootCore

namespace CollatzConjecture.Row314FootOne
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open Row314FootRank (Foot factor idx weight low high)
open private Legal replay LowForm low_at from Collatz.Community.Ledger.Row314FootCore
open private endpoints_labels mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

structure Ticket where
  gate : Gate
  degree : ℕ
  period : ℕ

private def table (G : ℕ → ℕ) (f : Form) (d p : ℕ) (exactDegree : Bool) : Prop :=
  0<p ∧ f.slope*p%419904=0 ∧ (List.range p).all (fun i =>
    let v := value f i
    if v%576=82 then
      if exactDegree then decide (G (idx v)=d) else decide (G (idx v) ≤ d)
    else true)=true
private instance (G : ℕ → ℕ) (f : Form) (d p : ℕ) (e : Bool) : Decidable (table G f d p e) := by
  unfold table; infer_instance

private theorem table_ok {G : ℕ → ℕ} {f : Form} {d p : ℕ} {e : Bool} (check : table G f d p e)
    (t : ℕ) (atOne : value f t%576=82) : if e then G (idx (value f t))=d else G (idx (value f t))≤d := by
  obtain ⟨pPos,period,all⟩ := check
  have h := List.all_eq_true.mp all (t%p) (List.mem_range.mpr (Nat.mod_lt t pPos))
  have divide := Nat.mod_add_div t p
  have eq : value f t=(f.constant+f.slope*(t%p))+(f.slope*p)*(t/p) := by
    calc
      _ = f.constant+f.slope*(t%p+p*(t/p)) := congrArg (fun x => f.constant+f.slope*x) divide.symm
      _ = _ := by ring
  have same : value f t%419904=value f (t%p)%419904 := by
    rw [eq]
    simpa [value] using mod_val ⟨f.constant+f.slope*(t%p),f.slope*p⟩ (t/p) 419904
      ((f.constant+f.slope*(t%p))%419904) rfl period
  have mod576 : value f (t%p)%576=82 := by omega
  have idxEq : idx (value f (t%p))=idx (value f t) := by unfold idx; rw [same]
  cases e <;> simpa [mod576,idxEq] using h

private def cap (r : Ticket) : ℕ :=
  if Avoids r.gate.form.constant r.gate.form.slope 576 82 then low*Row314CompSixRank.scale else factor r.degree
private def admissible (G : ℕ → ℕ) (f : Form) (d : ℕ) (r : Ticket) : Prop :=
  let g:=r.gate
  Safe g.form ∧ g.form.constant%288=82 ∧ g.form.slope%288=0 ∧ LowForm g.form ∧
  (Avoids g.form.constant g.form.slope 576 82 ∨ table G g.form r.degree r.period false) ∧
  cap r*g.form.constant < factor d*f.constant ∧ cap r*g.form.slope ≤ factor d*f.slope
private instance (G : ℕ → ℕ) (f : Form) (d : ℕ) (r : Ticket) : Decidable (admissible G f d r) := by
  unfold admissible; infer_instance
def Book (G : ℕ → ℕ) (f : Form) (clock d p : ℕ) (rs : List Ticket) : Prop :=
  (f.constant%576=82 ∧ f.slope%576=0) ∧ table G f d p true ∧
  Legal f clock (rs.map Ticket.gate) ∧ rs.all (fun r => decide (admissible G f d r))=true
instance (G : ℕ → ℕ) (f : Form) (c d p : ℕ) (rs : List Ticket) : Decidable (Book G f c d p rs) := by
  unfold Book; infer_instance

private theorem price_source {G : ℕ → ℕ} {b d : ℕ} (one : b%576=82) (no : ¬Foot b) (deg : G (idx b)=d) :
    Row314FootRank.price G b=factor d := by
  have shield : ¬Row314OwnThreeFourFive.Raised b := by unfold Row314OwnThreeFourFive.Raised; omega
  simp [Row314FootRank.price,shield,show b%4608≠946 by omega,one,no,deg]

private theorem price_target {G : ℕ → ℕ} {r : Ticket} (lo : LowForm r.gate.form)
    (range : Avoids r.gate.form.constant r.gate.form.slope 576 82 ∨ table G r.gate.form r.degree r.period false)
    (t : ℕ) : Row314FootRank.price G (value r.gate.form t) ≤ cap r := by
  classical
  have shield := low_at lo t
  unfold cap
  by_cases av : Avoids r.gate.form.constant r.gate.form.slope 576 82
  · rw [if_pos av]
    have one : value r.gate.form t%576≠82 := avoids_at av t
    simp only [Row314FootRank.price,if_neg shield,if_neg one]
    split <;> decide
  rw [if_neg av]
  simp only [Row314FootRank.price,if_neg shield]
  split
  · exact Row314FootRank.factor_ge _
  split
  · rename_i own
    split
    · exact (by decide : low ≤ low*Row314CompSixRank.scale).trans (Row314FootRank.factor_ge _)
    exact Row314FootRank.factor_mono (table_ok (range.resolve_left av) t own)
  exact (by decide : 1≤low*Row314CompSixRank.scale).trans (Row314FootRank.factor_ge _)

theorem ownOne_leaf {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {f : Form} {clock level period : ℕ} {rs : List Ticket} (check : Book G f clock level period rs) (t : ℕ)
    (live : Live (value f t)) (no : ¬Foot (value f t))
    (below : TriplingAgreementBelowWith (weight G L) P (value f t)) : Q P (value f t) := by
  obtain ⟨⟨own,stride⟩,st,legal,good⟩ := check
  have one := mod_val f t _ _ own stride
  have charge := price_source one no (table_ok st t one)
  apply replay inv legal t
  intro g hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
  obtain ⟨safe,row,flat,lo,range,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp good r hr)
  have gr := mod_val r.gate.form t _ _ row flat
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have cost := price_target lo range t
  have size : cap r*value r.gate.form t<factor level*value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  apply below _ (by omega) (by omega)
  rw [weight,ThreeRow314Price.at_open314 gl gr,ThreeRow314Price.at_open314 live (by omega),charge]
  exact (Nat.mul_le_mul_right _ cost).trans_lt size

#print axioms ownOne_leaf
end CollatzConjecture.Row314FootOne
