import Collatz.Ledger.Row314Ray40CommonBudget

namespace CollatzConjecture.Row314Ray40ThreeGates
open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Chain)
open Row314Ray40Expanded (caller leaves)
open Row314ResidualBuyerRank (rank Source Purchased)
open Row314CommonRank (Below parent)
open ThreeLowPairRank (Q)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 60000
set_option maxHeartbeats 60000000

/-- The two arms of each helper meet the neighboring arms at the stated clocks
    for every parameter on the original physical ray. -/
def chain : Chain :=
  ⟨caller, 30, [
    ⟨⟨18448226911970002, 14427791579676672⟩, false, 41, 41⟩,
    ⟨⟨5597328698624379826, 4377498837804122112⟩, false, 54, 54⟩,
    ⟨⟨201503833150477668274, 157589958160948396032⟩, false, 56, 56⟩], 30⟩

theorem valid : chain.Valid := by decide +kernel

private theorem entries : (chain.hops.all fun h => decide
    (0 < h.form.constant ∧ h.form.constant % 9 = 1 ∧ h.form.slope % 9 = 0 ∧
      h.form ∈ leaves)) = true := by decide +kernel

theorem transfer {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (qs : ∀ h ∈ chain.hops, Q P (value h.form t)) : Q P (value caller t) :=
  AffineHelperChain.Chain.sound inv valid t qs

def Funded (t : ℕ) : Prop :=
  ∀ h ∈ chain.hops, rank (value h.form t) < rank (value caller t)

theorem of_full {t : ℕ} (old : Row314Ray40CommonBudget.Funded t) : Funded t := by
  intro h mem
  exact old _ (of_decide_eq_true (List.all_eq_true.mp entries h mem)).2.2.2

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {t : ℕ}
    (funds : Funded t) (below : Below rank P (value caller t)) : Q P (value caller t) := by
  apply transfer inv t
  intro h mem
  obtain ⟨pos,unit,flat,_⟩ := of_decide_eq_true (List.all_eq_true.mp entries h mem)
  exact below _ (Nat.add_pos_left pos _) (mod_val h.form t 9 1 unit flat) (funds h mem)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h = value caller t → ¬Funded t) → Below rank P (parent h) → Q P (parent h)

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314Ray40CommonBudget.Remaining P ↔ Remaining P := by
  constructor
  · intro prior h src outside miss
    exact prior h src outside (fun t eq funds => miss t eq (of_full funds))
  intro rest h src outside _
  by_cases hit : ∃ t, parent h = value caller t ∧ Funded t
  · obtain ⟨t,eq,funds⟩ := hit
    rw [eq]
    exact pay inv funds
  exact rest h src outside (fun t eq funds => hit ⟨t,eq,funds⟩)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314Ray40CommonBudget.open_steps_iff.trans (remaining_iff invariant)

#print axioms valid
#print axioms transfer
#print axioms of_full
#print axioms pay
#print axioms open_steps_iff
end CollatzConjecture.Row314Ray40ThreeGates
