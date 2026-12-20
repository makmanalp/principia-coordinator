import Collatz.Community.Ledger.Row314OneTripleLocalPayment
import Collatz.Community.Ledger.Row314TransferLaneShield

/-!
# Which comp-five nodes carry the owner-2815 terminal lane

For the owner-2815 terminal lane `lane t = 362313774226+1391569403904*t`
(`Row314Owner2815Labels.terminal`), a complete replay of `Row314CompFiveGraph.Used` over all
4865 nodes of `Row314CompFiveGraph.book` (kernel-checked chunk by chunk) shows that a point of
the lane is a terminal only at the primitive edges

* node 87, edge `226450+1769472 u` (so `u = 204758+786432 t`),
* node 1960, edge `3765394+10616832 u` (so `u = 34126+131072 t`),
* node 1987, edge `226450+1769472 u` (so `u = 204758+786432 t`),
* node 2815, edge `53076128914+154618822656 u` (so `u = 2+9 t`),

and never through a reference edge (`used_cases`). This is the census of kelvinleung's
n-f5a6572e92 / n-4acbfa5edc, replayed in Lean. The replay machinery is copied from
`Row314TransferLanePayment` (itself after `Row314Owner60WholePayment`), with the four tracked
nodes above and no rebase exception.
-/

namespace CollatzConjecture.Row314Owner2815LaneReplay
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node Header)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
open Row314AffineTerminals (Terminal)

/-- The owner-2815 terminal lane (equal to `Row314Owner2815Labels.terminal`). -/
def lane (t : ℕ) := 362313774226+1391569403904*t
def F87 : Form := ⟨226450,1769472⟩
def F1960 : Form := ⟨3765394,10616832⟩
def F1987 : Form := ⟨226450,1769472⟩
def F2815 : Form := ⟨53076128914,154618822656⟩
def origin87 : Claim := ⟨⟨15922,124416⟩,5435931856⟩
def origin1960 : Claim := ⟨⟨264754,746496⟩,26512177⟩
def origin1987 : Claim := ⟨⟨15922,124416⟩,1811977274⟩
def origin2815 : Claim := ⟨⟨9225010,26873856⟩,140737544279382⟩

/-- The only ways a lane point is a terminal of node `i` at parameter `u`. -/
def Cases (i u t : ℕ) : Prop :=
  (i=87 ∧ value F87 u=lane t) ∨ (i=1960 ∧ value F1960 u=lane t) ∨
  (i=1987 ∧ value F1987 u=lane t) ∨ (i=2815 ∧ value F2815 u=lane t)

private def sameClaim (a b : Claim) : Prop := a.form=b.form ∧ a.fee=b.fee
private instance (a b : Claim) : Decidable (sameClaim a b) := by
  unfold sameClaim
  infer_instance

private def apart (a b c d : ℕ) : Prop := a % Nat.gcd b d ≠ c % Nat.gcd b d
private instance (a b c d : ℕ) : Decidable (apart a b c d) := by
  unfold apart
  infer_instance

private theorem apart_ne {a b c d : ℕ} (h : apart a b c d) (u t : ℕ) : a+b*u ≠ c+d*t := by
  intro eq
  have hb := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left b d)
  have hd := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right b d)
  apply h
  have hm := congrArg (fun x => x % Nat.gcd b d) eq
  simpa [Nat.add_mod,Nat.mul_mod,hb,hd] using hm

private def primitiveOK (i : ℕ) (e : Edge) : Prop :=
  match e.prior with
  | none => apart e.gate.form.constant e.gate.form.slope 362313774226 1391569403904 ∨
      (i=87 ∧ e.gate.form=F87) ∨ (i=1960 ∧ e.gate.form=F1960) ∨ (i=1987 ∧ e.gate.form=F1987) ∨
      (i=2815 ∧ e.gate.form=F2815)
  | some _ => True
private instance (i : ℕ) (e : Edge) : Decidable (primitiveOK i e) := by
  unfold primitiveOK
  split <;> infer_instance

/-- Reference check for lane `F` at tracked claim `o`. -/
private def refOK (o : Claim) (F : Form) (header : Header) (n : Node) (e : Edge) : Prop :=
  match e.prior with
  | none => True
  | some k => match (n.claims header)[k]? with
    | none => True
    | some d => ¬sameClaim d o ∨
        apart (F.constant+F.slope*offset d.form e.gate.form) (F.slope*stride d.form e.gate.form)
          362313774226 1391569403904
private instance (o : Claim) (F : Form) (header : Header) (n : Node) (e : Edge) :
    Decidable (refOK o F header n e) := by
  unfold refOK
  split
  · infer_instance
  · split <;> infer_instance

private def NodeOK (header : Header) (i : ℕ) (n : Node) : Prop :=
  n.edges.all (fun e => decide (primitiveOK i e))=true ∧
  (87 ∉ n.deps ∨ n.edges.all (fun e => decide (refOK origin87 F87 header n e))=true) ∧
  (1960 ∉ n.deps ∨ n.edges.all (fun e => decide (refOK origin1960 F1960 header n e))=true) ∧
  (1987 ∉ n.deps ∨ n.edges.all (fun e => decide (refOK origin1987 F1987 header n e))=true) ∧
  (2815 ∉ n.deps ∨ n.edges.all (fun e => decide (refOK origin2815 F2815 header n e))=true)
private instance (header : Header) (i : ℕ) (n : Node) : Decidable (NodeOK header i n) := by
  unfold NodeOK
  infer_instance

private def cn (header : Header) : ℕ → List Node → Bool
  | _,[] => true
  | i,n::ns => decide (NodeOK header i n) && cn header (i+1) ns

private def GetOK (header : Header) (start : ℕ) (get : ℕ → Option Node) : Prop :=
  ∀ k n, get k=some n → NodeOK header (start+k) n

private theorem check_get {header : Header} {start : ℕ} {nodes : List Node}
    (ok : cn header start nodes=true) : GetOK header start (fun k => nodes[k]?) := by
  intro k n hit
  induction nodes generalizing start k with
  | nil => simp at hit
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases k with
    | zero =>
      have nx : x=n := by simpa using hit
      subst n
      simpa using of_decide_eq_true head
    | succ k =>
      have rest : xs[k]?=some n := by simpa using hit
      have result := ih tail k rest
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using result

private theorem append_get {header : Header} {start a : ℕ} {f g : ℕ → Option Node}
    (hf : GetOK header start f) (hg : GetOK header (start+a) g) :
    GetOK header start (fun k => if k<a then f k else g (k-a)) := by
  intro k n hit
  by_cases lt : k<a
  · exact hf k n (by simpa [lt] using hit)
  · have eq : start+a+(k-a)=start+k := by omega
    have result := hg (k-a) n (by simpa [lt] using hit)
    simpa only [eq] using result

/-- A reference edge into a tracked node never rebases onto the lane. -/
private theorem lane_ref {header : Header} {u t : ℕ} {n : Node} {e : Edge} {k : ℕ} {d o : Claim}
    {F : Form} (ref : e.prior=some k) (dep : (n.claims header)[k]?=some d)
    (dc : d=o) (safe : refOK o F header n e)
    (hu : value F (offset d.form e.gate.form+stride d.form e.gate.form*u)=lane t) : False := by
  simp only [refOK,ref,dep] at safe
  rcases safe with wrong | separate
  · exact wrong (by rw [dc]; exact ⟨rfl,rfl⟩)
  · have hu' : F.constant+F.slope*offset d.form e.gate.form+
        F.slope*stride d.form e.gate.form*u=lane t := by
      rw [← hu]
      simp only [value]
      ring
    exact apart_ne separate u t hu'

private theorem terminal_cases {header : Header} {get : ℕ → Option Node}
    (ok : GetOK header 0 get)
    (h87 : header 87=some origin87)
    (h1960 : header 1960=some origin1960)
    (h1987 : header 1987=some origin1987)
    (h2815 : header 2815=some origin2815)
    {i u c : ℕ} (term : Terminal get header i u c) :
    ∀ t, c=lane t → Cases i u t := by
  induction term with
  | @primitive i u n e hit mem bare =>
    intro t eq
    have good : NodeOK header i n := by simpa using ok i n hit
    have safe : primitiveOK i e :=
      of_decide_eq_true (List.all_eq_true.mp good.1 e mem)
    simp only [primitiveOK,bare] at safe
    rcases safe with separate | ⟨hi,form⟩ | ⟨hi,form⟩ | ⟨hi,form⟩ | ⟨hi,form⟩
    · exact False.elim (apart_ne separate u t eq)
    · exact Or.inl ⟨hi,by rw [← form]; exact eq⟩
    · exact Or.inr (Or.inl ⟨hi,by rw [← form]; exact eq⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hi,by rw [← form]; exact eq⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hi,by rw [← form]; exact eq⟩))
  | @via i u n e k d j c hit mem ref dep member index below ih =>
    intro t eq
    have good : NodeOK header i n := by simpa using ok i n hit
    exfalso
    rcases ih t eq with ⟨rfl,hu⟩ | ⟨rfl,hu⟩ | ⟨rfl,hu⟩ | ⟨rfl,hu⟩
    · have dc : d=origin87 := by
        rw [h87] at index
        exact (Option.some.inj index).symm
      rcases good.2.1 with absent | edges
      · exact absent member
      exact lane_ref ref dep dc (of_decide_eq_true (List.all_eq_true.mp edges e mem)) hu
    · have dc : d=origin1960 := by
        rw [h1960] at index
        exact (Option.some.inj index).symm
      rcases good.2.2.1 with absent | edges
      · exact absent member
      exact lane_ref ref dep dc (of_decide_eq_true (List.all_eq_true.mp edges e mem)) hu
    · have dc : d=origin1987 := by
        rw [h1987] at index
        exact (Option.some.inj index).symm
      rcases good.2.2.2.1 with absent | edges
      · exact absent member
      exact lane_ref ref dep dc (of_decide_eq_true (List.all_eq_true.mp edges e mem)) hu
    · have dc : d=origin2815 := by
        rw [h2815] at index
        exact (Option.some.inj index).symm
      rcases good.2.2.2.2 with absent | edges
      · exact absent member
      exact lane_ref ref dep dc (of_decide_eq_true (List.all_eq_true.mp edges e mem)) hu

