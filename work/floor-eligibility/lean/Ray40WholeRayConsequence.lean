import Collatz.Community.Ledger.Row314Ray40ThreeGates
import Collatz.Community.Ledger.Row314OriginalWallet

/-!
# Ray 40 removed from `Row314Ray40ThreeGates.Remaining`, given the whole-ray certificate

Step (4) of part lean-55665fb21bb7. The whole-ray certificate is one explicit hypothesis
`Cert`: for every `t`, `Supports old B (old B)` at `B = value caller t`
(`= 27023769890578 + 21134460321792*t`). From it, every live parent on the ray is paid at
the unchanged guarded rank (`Row314OriginalWallet.pay_if_original` together with
`Row314BudgetRankFusion.edge`), so `open_steps_iff` holds with `Remaining` restricted off the ray.
No graph or certificate computation is used here.
-/
namespace CollatzConjecture.Ray40WholeRayConsequence
open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open Row314ResidualBuyerRank (rank Source Purchased Live)
open Row314CommonRank (Below parent)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- The whole-ray certificate (step (3) of the part), as a hypothesis. -/
def Cert : Prop := ∀ t, Supports old (value caller t) (old (value caller t))

/-- Original-budget support at a live parent pays it at the current guarded rank. -/
theorem pay_live {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (live : Live b) (cert : Supports old b (old b)) : Below rank P b → Q P b :=
  Row314OriginalWallet.pay_if_original inv fun eq below =>
    cert P inv fun y yp yu fee =>
      below y yp yu ((Row314BudgetRankFusion.edge (not_not_intro live)).mpr
        (.inl ((Row314PrepaidRank.le_old old y).trans_lt (fee.trans_eq eq.symm))))

/-- `Remaining` with every parent on physical ray 40 removed. -/
def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬Purchased (parent h) →
    (∀ t, parent h = value caller t → ¬Row314Ray40ThreeGates.Funded t) →
    (∀ t, parent h ≠ value caller t) → Below rank P (parent h) → Q P (parent h)

theorem remaining_iff (cert : Cert) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314Ray40ThreeGates.Remaining P ↔ Remaining P := by
  constructor
  · intro prior h src bought miss _
    exact prior h src bought miss
  intro rest h src bought miss
  by_cases on : ∃ t, parent h = value caller t
  · obtain ⟨t,eq⟩ := on
    rw [eq]
    exact pay_live inv (eq ▸ ⟨h,rfl,src⟩) (cert t)
  exact rest h src bought miss (fun t eq => on ⟨t,eq⟩)

/-- The open steps, with ray 40 removed, under the whole-ray certificate. -/
theorem open_steps_iff (cert : Cert) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining_iff cert invariant)

/-- The buyer form is the physical ray-40 buyer of `Ray40HelperPrice`. -/
theorem caller_value (t : ℕ) : value caller t = 27023769890578+21134460321792*t := rfl

end CollatzConjecture.Ray40WholeRayConsequence
