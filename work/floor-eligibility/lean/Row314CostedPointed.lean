import Collatz.Community.Ledger.Row314CostlyTerminalLift
import Collatz.Community.Ledger.Row314TariffBottom
import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314CompFiveLocate
import Collatz.Community.Ledger.ThreeRow224Closed

namespace CollatzConjecture.Row314CostedPointed

open Row314CommonRank (parent Guard Below Paid)
open Row314OwnTwoLift (OwnOne subsetWeight)
open ThreeHeightSixGateCertificates (value)
open Row314CompFiveLocate (pick pick_spec)
open ThreeRow224Closed (scale)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314TariffBottom (Protected Purchases Tight)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

variable {s : ℕ} {fee : ℕ → ℕ} {F Keep Extra : ℕ → Prop}

noncomputable abbrev oldWeight (s : ℕ) (fee : ℕ → ℕ) := Row314TariffBottom.weight s fee scale

def Residual (s : ℕ) (fee : ℕ → ℕ) (F Keep Extra : ℕ → Prop) (h : ℕ) : Prop :=
  Tight F Keep h ∧ h % 32768 ≠ 20871 ∧ ¬Row314CompSixCuts.Six h ∧
    ¬Paid (oldWeight s fee) h ∧ ¬Extra h

theorem classify {h : ℕ} (_ : Guard h) (res : Residual s fee F Keep Extra h) :
    OwnOne (parent h) ∨ h % 8 = 7 := by
  rcases res.1 with ⟨even,_⟩ | ⟨five,_⟩
  · left
    unfold OwnOne parent
    refine ⟨by omega, ?_⟩
    intro forbidden
    exact res.2.2.1 ⟨h / 512, Or.inl (by omega)⟩
  · exact Or.inr five

private theorem oldPaid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (tariff : Protected s fee) (pay : Purchases (oldWeight s fee) F Keep Extra P)
    {h : ℕ} (guard : Guard h) (outside : ¬Residual s fee F Keep Extra h)
    (below : Below (oldWeight s fee) P (parent h)) : Q P (parent h) := by
  classical
  have live : Live (parent h) :=
    ⟨Or.inr (Or.inr ⟨h,rfl,guard⟩), Or.inr (by unfold parent; omega)⟩
  have old := fun (raised : Row314OwnThreeFourFive.Raised (parent h)) =>
    Row314TariffBottom.Protected.retain tariff raised below
  by_cases special : h % 32768 = 20871
  · exact Row314CompSixRank.special_paid inv special (old (by unfold Row314OwnThreeFourFive.Raised parent; omega))
  by_cases fifth : h % 32 = 9
  · exact Row314CompSixRank.ownFive_paid inv fifth (old (by unfold Row314OwnThreeFourFive.Raised parent; omega))
  by_cases fourth : h % 16 = 1
  · exact Row314CompSixRank.ownFour_paid inv fourth (old (by unfold Row314OwnThreeFourFive.Raised parent; omega))
  by_cases third : h % 8 = 5
  · exact Row314CompSixRank.ownThree_paid inv third (old (by unfold Row314OwnThreeFourFive.Raised parent; omega))
  by_cases sixth : h % 16 = 3
  · exact pay.six h sixth live below
  by_cases funded : Paid (oldWeight s fee) h
  · exact Row314CommonRank.pay inv funded below
  by_cases checked : Extra h
  · exact pay.extra h checked live below
  by_cases tight : Tight F Keep h
  · by_cases named : Row314CompSixCuts.Six h
    · exact pay.legacy h tight named live below
    exact (outside ⟨tight,special,named,funded,checked⟩).elim
  have family : h % 2 = 0 ∨ h % 8 = 7 := by
    have noOwn : ¬ (64 ∣ 46 + 162 * h) := fun hit => guard (Or.inl hit)
    have noComp : ¬ (128 ∣ 56 + 216 * h) := fun hit => guard (Or.inr (Or.inl hit))
    by_cases branch : h % 16 = 11
    · exact (noComp (by omega)).elim
    by_cases branch : h % 32 = 25
    · exact (noOwn (by omega)).elim
    omega
  rcases family with even | five
  · exact pay.one h even (fun hit => tight (.inl ⟨even,hit⟩)) live below
  · exact pay.five h five special (fun hit => tight (.inr ⟨five,hit⟩)) live below

abbrev cap := Row314CompFiveSelector.cap
abbrev K : ℕ := cap + 1

/-- This caller uses the actual selected DAG claim at the actual rebased parameter. -/
def terminal (h c : ℕ) : Prop :=
  ∃ z, pick (h/8) = some z ∧ Row314CompFiveGraph.Used z.index z.parameter c ∧
    c ≤ z.claim.fee * parent h


noncomputable abbrev Discounted (s : ℕ) (fee : ℕ → ℕ) (F Keep Extra : ℕ → Prop) :=
  Row314CostlyTerminalLift.Costly (oldWeight s fee) (Residual s fee F Keep Extra) terminal

noncomputable local instance : DecidablePred (Discounted s fee F Keep Extra) :=
  fun c => Classical.propDecidable (Discounted s fee F Keep Extra c)

noncomputable abbrev weight (s : ℕ) (fee : ℕ → ℕ) (F Keep Extra : ℕ → Prop) :=
  subsetWeight (Discounted s fee F Keep Extra) scale fee (Row314TariffBottom.ceiling s) K

/-- The surviving callback at the new weight. Already paid comparisons are excluded. -/
def Remaining (s : ℕ) (fee : ℕ → ℕ) (F Keep Extra P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → Row314CostlyTerminalLift.Callback (Residual s fee F Keep Extra)
    (Discounted s fee F Keep Extra) h → ¬Paid (weight s fee F Keep Extra) h →
    Below (weight s fee F Keep Extra) P (parent h) → Q P (parent h)

theorem only_height_one {h : ℕ}
    (hit : Row314CostlyTerminalLift.Callback (Residual s fee F Keep Extra)
      (Discounted s fee F Keep Extra) h) : OwnOne (parent h) := by
  rcases hit with old | discounted
  · exact old.2
  · exact discounted.1

private theorem five {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {h : ℕ} (branch : h % 8 = 7)
    (buy : ∀ c, terminal h c → OwnOne c → c ≤ cap * parent h → Q P c) : Q P (parent h) := by
  obtain ⟨z,picked,hit,physical,fee⟩ := pick_spec (h/8)
  have address : value z.claim.form z.parameter = parent h :=
    physical.trans (Row314OwnTwoLift.compFive_parent branch).symm
  have paid := Row314CompFiveGraph.pay inv hit z.parameter (fun c used row safe bound => by
    have size : c ≤ z.claim.fee * parent h := by simpa only [address] using bound
    exact buy c ⟨z,picked,used,size⟩ ⟨row,safe⟩
      (Nat.le_trans size (Nat.mul_le_mul_right _ fee)))
  simpa only [address,Q] using paid


theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (tariff : Protected s fee) (positive : ∀ b, 0 < fee b)
    (pay : Purchases (oldWeight s fee) F Keep Extra P) :
    (∀ n, 0 < n → n % 9 = 1 → Q P n) ↔ Remaining s fee F Keep Extra P := by
  have unfiltered := Row314CostlyTerminalLift.criterion
    (remaining := Residual s fee F Keep Extra) (terminal := terminal)
    (L := scale) (fee := fee) (C := Row314TariffBottom.ceiling s) (D := cap) (K := K)
    inv (by decide +kernel) (Nat.lt_of_lt_of_le (positive 0) (tariff.bounded 0))
    (Nat.lt_succ_self cap) tariff.bounded (fun h _ => positive (parent h))
    (ThreeRow224Closed.row224 inv) (fun _ => oldPaid inv tariff pay) (fun _ => classify)
    (fun _ _ _ branch buy => five inv branch buy)
  constructor
  · intro all h guard active _ below
    exact unfiltered.mp all h guard active below
  · intro callbacks
    apply unfiltered.mpr
    intro h guard active below
    classical
    by_cases done : Paid (weight s fee F Keep Extra) h
    · exact Row314CommonRank.pay inv done below
    · exact callbacks h guard active done below

theorem collatz_iff (tariff : Protected s fee) (positive : ∀ b, 0 < fee b)
    (pay : Purchases (oldWeight s fee) F Keep Extra ReachesOne) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ Remaining s fee F Keep Extra ReachesOne := by
  refine Iff.trans ?_ (criterion invariant tariff positive pay)
  exact ⟨fun all b pos _ => ⟨fun _ => all (9*b-1) (by omega), fun _ => all b pos⟩,
    fun all => EvenCoverCert.collatz_iff_low0.mpr (fun k => all (10+288*k) (by omega) (by omega))⟩
theorem open_steps_iff (tariff : Protected s fee) (positive : ∀ b, 0 < fee b)
    (pay : Purchases (oldWeight s fee) F Keep Extra ReachesOne) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining s fee F Keep Extra ReachesOne :=
  (show (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ (∀ n : ℕ, 0 < n → ReachesOne n) from
    ⟨fun both => collatz_of_open_steps both.1 both.2, open_steps_of_collatz⟩).trans (collatz_iff tariff positive pay)

#print axioms criterion
#print axioms collatz_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314CostedPointed
