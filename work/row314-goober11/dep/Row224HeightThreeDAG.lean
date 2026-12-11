import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row224HeightThreeDAG

open ThreeHeightSixGateCertificates (Form Gate value endpoint upper Safe safe_at connects)
open ThreeCompanionSevenRank (Cheap7)
open private endpoints_labels mod_val from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates

structure Edge where
  gate : Gate
  ref : Option ℕ

structure Node where
  seed : ℕ
  period : ℕ
  clock : ℕ
  fee : ℕ
  edges : List Edge

def Node.source (n : Node) : Form := ⟨244+576*n.seed,576*n.period⟩

abbrev Buyer (P : ℕ → Prop) (budget : ℕ) : Prop :=
  ∀ c, Cheap7 c → c % 288 = 82 → 0 < c → c % 9 = 1 → c ≤ budget →
    (P c ↔ P (9*c-1))

def Node.Paid (P : ℕ → Prop) (n : Node) : Prop :=
  ∀ u, Buyer P (n.fee * value n.source u) →
    (P (value n.source u) ↔ P (9 * value n.source u - 1))

private def offset (f g : Form) : ℕ :=
  (g.constant - f.constant) / f.slope

private def stride (f g : Form) : ℕ :=
  g.slope / f.slope

private def Rebases (f g : Form) : Prop :=
  f.constant + f.slope * offset f g = g.constant ∧ f.slope * stride f g = g.slope

private instance (f g : Form) : Decidable (Rebases f g) := by
  unfold Rebases
  infer_instance

private theorem rebase_at {f g : Form} (ok : Rebases f g) (u : ℕ) :
    value f (offset f g + stride f g * u) = value g u := by
  obtain ⟨a,b⟩ := ok
  calc
    _ = (f.constant+f.slope*offset f g) + (f.slope*stride f g)*u := by unfold value; ring
    _ = _ := by simp only [a,b,value]

private def Primitive (source : Form) (fee : ℕ) (f : Form) : Prop :=
  Safe f ∧ f.constant % 288 = 82 ∧ f.slope % 288 = 0 ∧
    f.constant ≤ fee*source.constant ∧ f.slope ≤ fee*source.slope

private instance (source : Form) (fee : ℕ) (f : Form) : Decidable (Primitive source fee f) := by
  unfold Primitive
  infer_instance

private def Reference (source : Form) (fee : ℕ) (f : Form) (n : Node) : Prop :=
  Rebases n.source f ∧ n.fee * f.constant ≤ fee * source.constant ∧
    n.fee * f.slope ≤ fee * source.slope

private instance (source : Form) (fee : ℕ) (f : Form) (n : Node) :
    Decidable (Reference source fee f n) := by
  unfold Reference
  infer_instance

private def Edge.CostValid (prior : Array Node) (source : Form) (fee : ℕ) (e : Edge) : Prop :=
  match e.ref with
  | none => Primitive source fee e.gate.form
  | some i =>
    match prior[i]? with
    | none => False
    | some n => Reference source fee e.gate.form n

private instance (prior : Array Node) (source : Form) (fee : ℕ) (e : Edge) :
    Decidable (e.CostValid prior source fee) := by
  unfold Edge.CostValid
  split
  · infer_instance
  · split <;> infer_instance

private def Edge.Valid (prior : Array Node) (source : Form) (fee : ℕ) (e : Edge) : Prop :=
  0 < e.gate.form.constant ∧ 2^e.gate.clocks ∣ e.gate.form.slope ∧ e.CostValid prior source fee

private instance (prior : Array Node) (source : Form) (fee : ℕ) (e : Edge) :
    Decidable (e.Valid prior source fee) := by
  unfold Edge.Valid
  infer_instance

private theorem cost_at {f g : Form} {fee cost : ℕ} (u : ℕ)
    (base : cost*g.constant ≤ fee*f.constant) (slope : cost*g.slope ≤ fee*f.slope) :
    cost*value g u ≤ fee*value f u := calc
  _ = cost*g.constant+(cost*g.slope)*u := by unfold value; ring
  _ ≤ fee*f.constant+(fee*f.slope)*u := Nat.add_le_add base (Nat.mul_le_mul_right u slope)
  _ = _ := by unfold value; ring

abbrev PaidPrefix (P : ℕ → Prop) (prior : Array Node) : Prop :=
  ∀ (i : ℕ) (n : Node), prior[i]? = some n → Node.Paid P n

private theorem Edge.sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {prior : Array Node} {source : Form} {fee : ℕ} {e : Edge}
    (valid : e.Valid prior source fee) (paid : PaidPrefix P prior) (u : ℕ)
    (buy : Buyer P (fee * value source u)) :
    P (value e.gate.entry u) ↔ P (value e.gate.exit u) := by
  obtain ⟨pos,precise,cost⟩ := valid
  have payment : P (value e.gate.form u) ↔ P (9*value e.gate.form u-1) := by
    cases ref : e.ref with
    | none =>
      have primitive : Primitive source fee e.gate.form := by
        simpa only [Edge.CostValid, ref] using cost
      obtain ⟨safe,row,fixed,base,step⟩ := primitive
      obtain ⟨cheap,_,unit⟩ := safe_at safe u
      have bound : value e.gate.form u ≤ fee*value source u := by
        simpa using cost_at (f:=source) (g:=e.gate.form) (fee:=fee) (cost:=1) u (by simpa using base) (by simpa using step)
      exact buy _ cheap (mod_val e.gate.form u _ _ row fixed) (by unfold value; omega) unit bound
    | some i =>
      cases hit : prior[i]? with
      | none => simp [Edge.CostValid, ref, hit] at cost
      | some n =>
        have reference : Reference source fee e.gate.form n := by
          simpa only [Edge.CostValid, ref, hit] using cost
        obtain ⟨rebasing,base,step⟩ := reference
        have same := rebase_at rebasing u
        have bound := cost_at u base step
        have earlier := paid i n hit (offset n.source e.gate.form + stride n.source e.gate.form*u)
        rw [same] at earlier
        exact earlier (fun c hc row p unit fee' => buy c hc row p unit (fee'.trans bound))
  obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=u) pos precise
  have both := lo.symm.trans (payment.trans hi)
  cases h : e.gate.backwards
  · simpa [ThreeHeightSixGateCertificates.Gate.entry, ThreeHeightSixGateCertificates.Gate.exit, h]
      using both
  · simpa [ThreeHeightSixGateCertificates.Gate.entry, ThreeHeightSixGateCertificates.Gate.exit, h]
      using both.symm

private theorem path_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {prior : Array Node} {source : Form} {fee : ℕ} {edges : List Edge} {a b : Form}
    (fees : edges.all (fun e => decide (e.Valid prior source fee)) = true)
    (hit : connects a (edges.map Edge.gate) b = true)
    (paid : PaidPrefix P prior) (u : ℕ) (buy : Buyer P (fee * value source u)) :
    P (value a u) ↔ P (value b u) := by
  induction edges generalizing a with
  | nil =>
    rw [show a = b from of_decide_eq_true hit]
  | cons e tail ih =>
    have ⟨price, rest⟩ := Bool.and_eq_true_iff.mp fees
    have ⟨link, next⟩ := Bool.and_eq_true_iff.mp hit
    rw [show a = e.gate.entry from of_decide_eq_true link]
    exact (Edge.sound inv (of_decide_eq_true price) paid u buy).trans (ih rest next)

def Node.Valid (prior : Array Node) (n : Node) : Prop :=
  n.seed < n.period ∧ 2^n.clock ∣ n.source.slope ∧
    n.edges.all (fun e => decide (e.Valid prior n.source n.fee)) = true ∧
    connects (endpoint n.source n.clock) (n.edges.map Edge.gate)
      (endpoint (upper n.source) n.clock) = true

instance (prior : Array Node) (n : Node) : Decidable (n.Valid prior) := by
  unfold Node.Valid
  infer_instance

theorem Node.sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {prior : Array Node} {n : Node} (valid : n.Valid prior) (paid : PaidPrefix P prior) :
    n.Paid P := by
  intro u buy
  obtain ⟨_,precise,fees,path⟩ := valid
  have pos : 0 < n.source.constant := by change 0 < 244+576*n.seed; omega
  obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=u) pos precise
  exact lo.trans ((path_sound inv fees path paid u buy).trans hi.symm)

def checks (prior : Array Node) : List Node → Bool
  | [] => true
  | n :: tail => decide (n.Valid prior) && checks (prior.push n) tail

theorem checks_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {prior : Array Node} {nodes : List Node}
    (verified : checks prior nodes = true) (paid : PaidPrefix P prior) :
    PaidPrefix P (prior ++ nodes.toArray) := by
  induction nodes generalizing prior with
  | nil => simpa using paid
  | cons head tail ih =>
    obtain ⟨ok, rest⟩ := Bool.and_eq_true_iff.mp verified
    have added := Node.sound inv (of_decide_eq_true ok) paid
    have paid' : PaidPrefix P (prior.push head) := by
      intro i n hit
      rw [Array.getElem?_push] at hit
      by_cases last : i = prior.size
      · have same : head=n := Option.some.inj (by simpa only [ite_eq_left last] using hit)
        exact same ▸ added
      · exact paid i n (by simpa only [ite_eq_right last] using hit)
    simpa only [List.push_append_toArray] using ih rest paid'

theorem sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {nodes : List Node} (verified : checks #[] nodes = true) : PaidPrefix P nodes.toArray := by
  simpa using (checks_sound inv verified (by intro i n hit; simp at hit))

theorem Node.pay {P : ℕ → Prop} {n : Node} (cert : n.Paid P) {t : ℕ}
    (phase : t % n.period = n.seed) (buy : Buyer P (n.fee * (244+576*t))) :
    P (244+576*t) ↔ P (9*(244+576*t)-1) := by
  let u := t / n.period
  have split : n.seed + n.period*u = t := by simpa only [u,phase] using Nat.mod_add_div t n.period
  have physical : value n.source u = 244+576*t := by
    change 244 + 576*n.seed + (576*n.period)*u = _
    rw [← split]
    ring
  rw [← physical] at buy ⊢
  exact cert u buy

#print axioms checks_sound
#print axioms Node.pay
end CollatzConjecture.Row224HeightThreeDAG
