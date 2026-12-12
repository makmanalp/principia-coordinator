import Collatz.Community.Ledger.Row314ShieldFloorCuts
import Collatz.Community.Ledger.Row314B59049Gate10TwoHelper

/-!
# A cut for chain payments in the Shield suite

`Row314ShieldFloorCuts.Suite` lists named families whose callers are paid
through the `extra` field of `Row314TariffBottom.Purchases`. That field only asks,
for each cut member `h`, for the goal
`TriplingAgreementBelowWith (joint L) P (parent h) → Q P (parent h)`;
it does not require the payment to have the single-helper shape of
`Row314CommonRank.Paid`. So a chain through several cheaper helpers can be used
as a cut without any change of rank.

`ChainPaid L h` is that goal for every `shortcutStep`-invariant `P`, and
`purchases_chain` extends any `Purchases` by a family of chain-paid callers.
The instance here is the two-helper chain of `Row314B59049Gate10TwoHelper`
(book `b59049_36992`, gate 10 at `j = 20789 + 32768*z`, helpers at gates 8 and 9):
`open_steps_iff_suite_gate10` is `Row314ShieldFloorCuts.open_steps_iff_suite`
with the cut `Suite L h ∨ Gate10 h`. The original theorem is unchanged.
-/

namespace CollatzConjecture.Row314ShieldTwoHelperCut

open Row314ShieldFloor (joint Kept')
open Row314TariffBottom (parent Goal Purchases)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314MiddleFootprints (Allowed)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- A chain payment at caller parent `h` on the joint rank, for every
`shortcutStep`-invariant `P`. -/
def ChainPaid (L h : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    TriplingAgreementBelowWith (joint L) P (parent h) → ThreeLowPairRank.Q P (parent h)

/-- A chain payment discharges the Shield callback exactly as the Suite entries do. -/
theorem chain_goal {L h : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (cut : ChainPaid L h) : Goal (joint L) P h :=
  cut P inv

/-- Extend any `Purchases` by a family of callers paid by a goal proof. -/
theorem purchases_or {W : ℕ → ℕ} {F K E E' P : ℕ → Prop} (pay : Purchases W F K E P)
    (pay' : ∀ h, E' h → Goal W P h) : Purchases W F K (fun h => E h ∨ E' h) P :=
  ⟨pay.six, pay.one, pay.five, pay.legacy,
    fun h hit live => hit.elim (fun e => pay.extra h e live) (fun e => pay' h e)⟩

/-- The Shield suite extended by any family of chain-paid callers. -/
theorem purchases_chain {L : ℕ} {E' P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (paid : ∀ h, E' h → ChainPaid L h) :
    Purchases (joint L) Shield Kept' (fun h => Row314ShieldFloorCuts.Suite L h ∨ E' h) P :=
  purchases_or (Row314ShieldFloorCuts.all_purchases inv) (fun h e => chain_goal inv (paid h e))

/-- Same equivalence as `open_steps_iff_suite`, for any chain-paid extra family. -/
theorem open_steps_iff_suite_chain {L : ℕ} {E' : ℕ → Prop} (big : 2^77 < L)
    (paid : ∀ h, E' h → ChainPaid L h) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314TariffBottom.Sparse (joint L) Shield Kept'
        (fun h => Row314ShieldFloorCuts.Suite L h ∨ E' h) ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big (Row314ShieldFloor.protected_tariff Allowed)
    (purchases_chain invariant paid)

/-! ## The b59049_36992 gate 10 two-helper family -/

/-- Callers whose parent is the gate-10 node `C z` of `Row314B59049Gate10TwoHelper`. -/
def Gate10 (h : ℕ) : Prop := ∃ z, parent h = Row314B59049Gate10TwoHelper.C z

/-- The family is the progression `h = 18309158524015626 + 28855583159353344*z`. -/
theorem gate10_index (z : ℕ) : Gate10 (18309158524015626 + 28855583159353344*z) :=
  ⟨z, by
    show 82 + 288*(18309158524015626 + 28855583159353344*z) = Row314B59049Gate10TwoHelper.C z
    unfold Row314B59049Gate10TwoHelper.C; ring⟩

/-- `gate10_joint` is a chain payment at every `Gate10` caller. -/
theorem gate10_paid (L : ℕ) {h : ℕ} (cut : Gate10 h) : ChainPaid L h := by
  obtain ⟨z, hz⟩ := cut
  intro P inv below
  change TriplingAgreementBelowWith (joint L) P (82+288*h) at below
  change ThreeLowPairRank.Q P (82+288*h)
  have e : 82+288*h = Row314B59049Gate10TwoHelper.C z := hz
  rw [e] at below ⊢
  exact Row314B59049Gate10TwoHelper.gate10_joint inv z L below

theorem all_purchases_gate10 {L : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (joint L) Shield Kept' (fun h => Row314ShieldFloorCuts.Suite L h ∨ Gate10 h) P :=
  purchases_chain inv (fun _ cut => gate10_paid L cut)

/-- `open_steps_iff_suite` with the two-helper gate 10 family added to the Suite. -/
theorem open_steps_iff_suite_gate10 {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314TariffBottom.Sparse (joint L) Shield Kept'
        (fun h => Row314ShieldFloorCuts.Suite L h ∨ Gate10 h) ReachesOne :=
  open_steps_iff_suite_chain big (fun _ cut => gate10_paid L cut)

#print axioms purchases_chain
#print axioms open_steps_iff_suite_chain
#print axioms gate10_index
#print axioms gate10_paid
#print axioms open_steps_iff_suite_gate10
end CollatzConjecture.Row314ShieldTwoHelperCut
