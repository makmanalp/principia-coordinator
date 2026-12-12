import Collatz.Community.Ledger.Row314OwnTwoLift

namespace CollatzConjecture.Row314CostlyTerminalLift

open Row314CommonRank (parent Guard Below)
open Row314OwnTwoLift (OwnOne Admissible subsetFee subsetWeight)
open ThreeLowPairRank (Q)
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift

/-- Discount a terminal only if an original residual companion-five caller
could not buy it below that caller's original weight. -/
def Costly (old : ℕ → ℕ) (remaining : ℕ → Prop) (terminal : ℕ → ℕ → Prop)
    (c : ℕ) : Prop :=
  OwnOne c ∧ ∃ h, Guard h ∧ remaining h ∧ h % 8 = 7 ∧ terminal h c ∧ old (parent h) ≤ old c

abbrev Callback (remaining cheap : ℕ → Prop) (h : ℕ) : Prop :=
  (remaining h ∧ OwnOne (parent h)) ∨ cheap (parent h)

theorem admissible {old : ℕ → ℕ} {remaining : ℕ → Prop} {terminal : ℕ → ℕ → Prop} :
    Admissible (Costly old remaining terminal) :=
  fun c hit => ownOne_admissible c hit.1

theorem at_discount {old : ℕ → ℕ} {remaining : ℕ → Prop} {terminal : ℕ → ℕ → Prop}
    [DecidablePred (Costly old remaining terminal)] {L C K c : ℕ} {fee : ℕ → ℕ}
    (hit : Costly old remaining terminal c) :
    subsetWeight (Costly old remaining terminal) L fee C K c = c :=
  Row314OwnTwoLift.subset_at_cheap admissible hit

theorem at_retained {old : ℕ → ℕ} {remaining : ℕ → Prop} {terminal : ℕ → ℕ → Prop}
    [DecidablePred (Costly old remaining terminal)] {L C K c : ℕ} {fee : ℕ → ℕ}
    (keep : ¬ Costly old remaining terminal c) :
    subsetWeight (Costly old remaining terminal) L fee C K c =
      K * ThreeRow314Price.weight L fee C c :=
  Row314OwnTwoLift.subset_at_protected keep

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {remaining : ℕ → Prop} {terminal : ℕ → ℕ → Prop}
    {L C D K : ℕ} {fee : ℕ → ℕ}
    [DecidablePred (Costly (ThreeRow314Price.weight L fee C) remaining terminal)]
    (lp : 0 < L) (cp : 0 < C) (margin : D < K)
    (bound : ∀ c, fee c ≤ C) (positive : ∀ h, Guard h → 0 < fee (parent h))
    (settled224 : ∀ k, Below (Row224FourHeights.weight L) P (244+288*k) → Q P (244+288*k))
    (oldPaid : ∀ h, Guard h → ¬ remaining h →
      Below (ThreeRow314Price.weight L fee C) P (parent h) → Q P (parent h))
    (classify : ∀ h, Guard h → remaining h → OwnOne (parent h) ∨ h % 8 = 7)
    (five : ∀ h, Guard h → remaining h → h % 8 = 7 →
      (∀ c, terminal h c → OwnOne c → c ≤ D * parent h → Q P c) → Q P (parent h)) :
    let cheap := Costly (ThreeRow314Price.weight L fee C) remaining terminal
    (∀ n, 0 < n → n % 9 = 1 → Q P n) ↔
    ∀ h, Guard h → Callback remaining cheap h →
      Below (subsetWeight cheap L fee C K) P (parent h) → Q P (parent h) := by
  classical
  dsimp only
  let old := ThreeRow314Price.weight L fee C
  let cheap := Costly old remaining terminal
  change (∀ n, 0 < n → n % 9 = 1 → Q P n) ↔
    ∀ h, Guard h → Callback remaining cheap h →
      Below (subsetWeight cheap L fee C K) P (parent h) → Q P (parent h)
  refine ⟨fun all h _ _ _ => all _ (by unfold parent; omega) (by unfold parent; omega), ?_⟩
  intro callback
  have kp : 0 < K := by omega
  have cap (b : ℕ) : subsetFee cheap fee K b ≤ K*C := by
    unfold subsetFee
    split
    · exact Nat.mul_pos kp cp
    · exact Nat.mul_le_mul_left _ (bound b)
  apply (ThreeRow314Price.criterion inv lp (Nat.mul_pos kp cp) cap settled224).mpr
  intro h guard below
  change Below (subsetWeight cheap L fee C K) P (parent h) at below
  by_cases hit : cheap (parent h)
  · exact callback h guard (Or.inr hit) below
  have oldBelow : Below old P (parent h) :=
    Row314OwnTwoLift.subset_old_below admissible kp positive hit below
  by_cases res : remaining h
  · rcases classify h guard res with one | comp
    · exact callback h guard (Or.inl ⟨res,one⟩) below
    · apply five h guard res comp
      intro c terminalHit one size
      by_cases smaller : old c < old (parent h)
      · obtain ⟨k,eq,_⟩ := ownOne_admissible c one
        exact oldBelow c (by rw [eq]; unfold parent; omega)
          (by rw [eq]; unfold parent; omega) smaller
      · exact Row314OwnTwoLift.subset_buy admissible margin guard hit (positive h guard)
          below c ⟨one,h,guard,res,comp,terminalHit,Nat.le_of_not_gt smaller⟩ size
  · exact oldPaid h guard res oldBelow

#print axioms criterion
end CollatzConjecture.Row314CostlyTerminalLift
