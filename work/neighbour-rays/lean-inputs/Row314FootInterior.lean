import Collatz.Community.Ledger.Row314FootOne

namespace CollatzConjecture.Row314FootInterior
open ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (Foot CompanionBook price weight low)
open private LowForm low_at Legal replay from Collatz.Community.Ledger.Row314FootCore
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-- An actual companion-six donor supplies a cheap own-one comparison
whenever the latter has the same residue modulo the donor stride. -/
structure Sponsor where
  form : Form
  applies : ∀ b, b%form.slope=form.constant%form.slope → Foot b
def sponsor {gs : List Gate} (book : CompanionBook gs) (g : Gate) (mem : g∈gs) : Sponsor :=
  ⟨g.form,fun b eq => ⟨gs,book,g,mem,eq⟩⟩
def sponsorAt {gs : List Gate} (book : CompanionBook gs) (i : ℕ) (inside : i<gs.length) : Sponsor :=
  sponsor book gs[i] (List.getElem_mem inside)
structure Receipt where
  gate : Gate
  witness : Option Sponsor

private def Supports (s f : Form) : Prop :=
  f.slope*2%s.slope=0 ∧
  (f.constant%576=82 → f.constant%s.slope=s.constant%s.slope) ∧
  ((f.constant+f.slope)%576=82 → (f.constant+f.slope)%s.slope=s.constant%s.slope)
private instance (s f : Form) : Decidable (Supports s f) := by unfold Supports; infer_instance
private theorem supported {s f : Form} (h : Supports s f) (r : f.slope%288=0) (t : ℕ)
    (own : value f t%576=82) : value f t%s.slope=s.constant%s.slope := by
  obtain ⟨flat,a,b⟩ := h
  have split : value f t=(f.constant+f.slope*(t%2))+(f.slope*2)*(t/2) := by
    have eq := Nat.mod_add_div t 2
    calc
      _ = f.constant+f.slope*(t%2+2*(t/2)) := congrArg (fun n => f.constant+f.slope*n) eq.symm
      _ = _ := by ring
  have congr (m : ℕ) (ok : f.slope*2%m=0) : value f t%m=(f.constant+f.slope*(t%2))%m := by
    rw [split]
    exact mod_val ⟨_,f.slope*2⟩ (t/2) m _ rfl ok
  have one := congr 576 (by omega)
  rw [congr s.slope flat]
  rcases (show t%2=0 ∨ t%2=1 by omega) with e|e
  · simp [e] at one ⊢
    exact a (one ▸ own)
  · simp [e] at one ⊢
    exact b (one ▸ own)
private def cap (r : Receipt) : ℕ := match r.witness with | none => 1 | some _ => low
private def Eligible (f : Form) (r : Receipt) : Prop :=
  let g:=r.gate
  Safe g.form ∧ g.form.constant%288=82 ∧ g.form.slope%288=0 ∧ LowForm g.form ∧
  Avoids g.form.constant g.form.slope 4608 946 ∧
  (match r.witness with | none => Avoids g.form.constant g.form.slope 576 82 | some s => Supports s.form g.form) ∧
  cap r*g.form.constant < low*f.constant ∧ cap r*g.form.slope ≤ low*f.slope
private instance (f : Form) (r : Receipt) : Decidable (Eligible f r) := by
  unfold Eligible
  match r.witness with | none => infer_instance | some _ => infer_instance
def Book (f : Form) (clock : ℕ) (rs : List Receipt) : Prop :=
  (f.constant%576=82 ∧ f.slope%576=0) ∧ Legal f clock (rs.map Receipt.gate) ∧
  rs.all (fun r => decide (Eligible f r))=true
instance (f : Form) (clock : ℕ) (rs : List Receipt) : Decidable (Book f clock rs) := by
  unfold Book; infer_instance
private theorem source {G : ℕ → ℕ} {b : ℕ} (one : b%576=82) : low ≤ price G b := by
  have no : ¬Row314OwnThreeFourFive.Raised b := by unfold Row314OwnThreeFourFive.Raised; omega
  simp only [price,if_neg no,if_neg (show b%4608≠946 by omega),if_pos one]
  split
  · exact le_rfl
  · exact (by decide : low≤low*Row314CompSixRank.scale).trans (Row314FootRank.factor_ge _)
theorem leaf {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {f : Form} {clock : ℕ} {rs : List Receipt} (check : Book f clock rs) (t : ℕ) (live : Live (value f t))
    (below : TriplingAgreementBelowWith (weight G L) P (value f t)) : Q P (value f t) := by
  obtain ⟨⟨row,flat⟩,legal,good⟩ := check
  have one := mod_val f t _ _ row flat
  apply replay inv legal t
  intro k hk
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  obtain ⟨safe,gr,gflat,glo,six,witness,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp good r hr)
  have rr := mod_val r.gate.form t _ _ gr gflat
  have act := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr rr)
  have no6 : value r.gate.form t%4608≠946 := avoids_at six t
  have cost : price G (value r.gate.form t)≤cap r := by
    classical
    simp only [price,if_neg (low_at glo t),if_neg no6]
    cases h : r.witness with
    | none =>
      rw [h] at witness
      have no1 : value r.gate.form t%576≠82 := avoids_at witness t
      simp [cap,h,no1]
    | some s =>
      rw [h] at witness
      by_cases own : value r.gate.form t%576=82
      · have inside := s.applies _ (supported witness gflat t own)
        simp [cap,h,own,inside]
      · simp [cap,h,own,low]
  have size : cap r*value r.gate.form t < low*value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  apply below _ (by omega) (by omega)
  rw [weight,ThreeRow314Price.at_open314 act rr,ThreeRow314Price.at_open314 live (by omega)]
  exact (Nat.mul_le_mul_right _ cost).trans_lt
    (size.trans_le (Nat.mul_le_mul_right _ (source one)))
#print axioms leaf
end CollatzConjecture.Row314FootInterior
