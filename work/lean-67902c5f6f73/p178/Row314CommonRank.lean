import Collatz.Community.Ledger.ThreeRow314Price
import Collatz.Community.Ledger.Row314SmallerPaths
import Collatz.Community.Ledger.Row314SmallerTransfers
import Collatz.Community.Ledger.Row314SeedContraction

namespace CollatzConjecture.Row314CommonRank
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open OriginalPaidRayResidual (Merged)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

abbrev parent (h : ℕ) := 82+288*h
abbrev Guard := Row314SeedContraction.Live314
abbrev Below := TriplingAgreementBelowWith

/-- A funded path may use differently priced parents. The order condition is
checked only against the caller of that particular path. -/
def Paid (W : ℕ → ℕ) (h : ℕ) : Prop :=
  Merged (parent h) ∨ Row314SeedContraction.Contracted W h ∨
  (∃ c, 0<c ∧ c%9=1 ∧ W c<W (parent h) ∧
    Row314SmallerTransfers.Meets (parent h) c ∧
    Row314SmallerTransfers.Meets (9*parent h-1) (9*c-1)) ∨
  (Row314SmallerPaths.Covered h ∧
    ∀ c, Live c → c%288=82 → c<parent h → W c<W (parent h))

private theorem meet_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a b : ℕ} (m : Row314SmallerTransfers.Meets a b) : P a ↔ P b := by
  obtain ⟨i,j,e⟩ := m
  have label (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
  exact (label i a).trans (e ▸ (label j b).symm)

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {W h}
    (fund : Paid W h) (below : Below W P (parent h)) : Q P (parent h) := by
  rcases fund with merged | contract | ⟨c,cp,cr,lt,left,right⟩ | ⟨path,order⟩
  · obtain ⟨k,eq⟩ := merged
    exact meet_labels inv ⟨k,k,eq⟩
  · exact Row314SeedContraction.pay inv contract below
  · exact (meet_labels inv left).trans ((below c cp cr lt).trans (meet_labels inv right).symm)
  · exact Row314SmallerPaths.smaller_pay inv path W order below

def Frontier (W : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Guard h → ¬Paid W h → Below W P (parent h) → Q P (parent h)

theorem row_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L fee mult} :
    ThreeRow314Price.Remaining L fee mult P ↔ Frontier (ThreeRow314Price.weight L fee mult) P := by
  constructor
  · intro all h guard _ below
    exact all h guard below
  intro cases h guard below
  by_cases found : Paid (ThreeRow314Price.weight L fee mult) h
  · exact pay inv found below
  · exact cases h guard found below

/-- Both side rows may be retained in full once the old row-224 callback is supplied. -/
theorem one_row {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L mult : ℕ} {fee : ℕ → ℕ} (lp : 0 < L) (mp : 0 < mult) (bound : ∀ c, fee c ≤ mult)
    (settled224 : ∀ k, Below (Row224FourHeights.weight L) P (244+288*k) → Q P (244+288*k)) :
    (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ Frontier (ThreeRow314Price.weight L fee mult) P :=
  (ThreeRow314Price.criterion inv lp mp bound settled224).trans (row_iff inv)

private theorem live_of_guard {h : ℕ} (guard : Guard h) : Live (parent h) :=
  ⟨Or.inr (Or.inr ⟨h,rfl,guard⟩), Or.inr (by unfold parent; omega)⟩

/-- Positive constant price on the live row retains every physically descending
single-helper or multi-helper proof from the four-height rank. -/
theorem flat_order {L mult k h : ℕ} (kp : 0<k) (guard : Guard h)
    {c : ℕ} (cl : Live c) (row : c%288=82) (lt : c<parent h) :
    ThreeRow314Price.weight L (fun _ => k) mult c <
      ThreeRow314Price.weight L (fun _ => k) mult (parent h) := by
  rw [ThreeRow314Price.at_open314 cl row,ThreeRow314Price.at_open314 (live_of_guard guard)
    (by unfold parent; omega)]
  exact Nat.mul_lt_mul_of_pos_left lt kp

theorem flat_transfer {L mult k h : ℕ} (kp : 0<k) (guard : Guard h)
    (desc : Row314SmallerTransfers.Descends (parent h)) :
    Paid (ThreeRow314Price.weight L (fun _ => k) mult) h := by
  obtain ⟨c,cp,lt,row,cl,left,right⟩ := desc
  exact Or.inr (Or.inr (Or.inl ⟨c,cp,by omega,flat_order kp guard cl row lt,left,right⟩))

theorem flat_path {L mult k h : ℕ} (kp : 0<k) (guard : Guard h)
    (path : Row314SmallerPaths.Covered h) :
    Paid (ThreeRow314Price.weight L (fun _ => k) mult) h :=
  Or.inr (Or.inr (Or.inr ⟨path,fun _ cl row lt => flat_order kp guard cl row lt⟩))

/-- This single result needs no completed row-224 theorem. At the landed shared
rank, the only other callback is its height-three progression. -/
theorem open_steps_iff {L : ℕ} (big : 2^30<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      (∀ t, Below (Row224FourHeights.weight L) ReachesOne (244+576*t) → Q ReachesOne (244+576*t)) ∧
      Frontier (Row224FourHeights.weight L) ReachesOne := by
  apply (Row224FourHeights.open_steps_iff_remaining big).trans
  constructor
  · rintro ⟨three,row⟩
    exact ⟨three,fun h guard _ below => row h guard below⟩
  rintro ⟨three,rest⟩
  refine ⟨three,?_⟩
  intro h guard below
  by_cases found : Paid (Row224FourHeights.weight L) h
  · exact pay invariant found below
  · exact rest h guard found below

#print axioms pay
#print axioms one_row
#print axioms flat_transfer
#print axioms flat_path
#print axioms open_steps_iff
end CollatzConjecture.Row314CommonRank
