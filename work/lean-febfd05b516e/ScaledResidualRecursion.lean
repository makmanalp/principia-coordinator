import Collatz.Community.Ledger.ScaledOuterWallet

namespace CollatzConjecture.ScaledResidualRecursion
open Function Finset EvenCoverActualParent EvenCoverParentDensity TriplingNineStackedThree
open ExactEvenGatePrice (last maximum)

def arm (d n : ℕ) := (List.range (max 768 d.log2+1)).any fun j =>
  let x:=shortcutStep^[j] n
  decide (0<x ∧ last x<d)

def smaller (d : ℕ) := arm d d && arm d (9*d-1)
def frontier (B : ℕ) := (ScaledOuterWallet.outstanding B).filter fun d => smaller d=false

private theorem endpoint {d n : ℕ} (yes : arm d n=true) :
    ∃ j,0<shortcutStep^[j] n ∧ last (shortcutStep^[j] n)<d := by
  obtain ⟨j,_,ok⟩:=List.any_eq_true.mp yes
  exact ⟨j,of_decide_eq_true ok⟩

private theorem orbit {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j x : ℕ) :
    P x ↔ P (shortcutStep^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

/-- When the price of the current literal gate is already above the
outer budget, a cheaper literal successor is automatically smaller in
physical size. The bound uses the exact last gate, including rounding. -/
theorem order {B k x : ℕ} (px : 0<x) (dear : W B≤ W (10+288*k)) :
    (∀ h, 10+288*h<196609*x → (W (10+288*h)<W B ∨ 10+288*h<10+288*k)) ↔ last x<10+288*k := by
  rw [ExactEvenGatePrice.price] at dear
  constructor
  · intro prior
    let m:=(196609*x-11)/288
    have inside:= (maximum px).1
    change 10+288*m<196609*x at inside
    change 10+288*m<10+288*k
    rcases prior m inside with lower|small
    · rw [ExactEvenGatePrice.price] at lower
      exact Nat.lt_of_mul_lt_mul_left (lower.trans_le dear)
    · exact small
  intro limit h inside
  exact Or.inr ((((maximum px).2 h).mp inside).trans_lt limit)

private theorem by_size {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {d : ℕ} (paid : smaller d=true)
    (below : ∀ k, 10+288*k<d → (P (10+288*k)↔P (9*(10+288*k)-1))) :
    P d ↔ P (9*d-1) := by
  obtain ⟨one,two⟩:=Bool.and_eq_true_iff.mp paid
  have buy {n : ℕ} (h : arm d n=true) : P n ↔ P 1 := by
    obtain ⟨j,pos,short⟩:=endpoint h
    apply (orbit inv j n).trans
    let x:=shortcutStep^[j] n
    apply EvenCoverCert.invariant_below_of_low0 inv x _ x pos le_rfl
    intro k inside
    exact below k ((((maximum pos).2 k).mp inside).trans_lt short)
  exact (buy one).trans (buy two).symm

/-- A secondary induction eliminates physically cheaper helper chains while
keeping one actual outer Below throughout. The remaining predicate is
finite, and every comparison in it still refers to its original source. -/
theorem close {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (bot : Bottom B) (outer : TriplingAgreementBelowWith W P B)
    (holes : ∀ d∈frontier B, P d ↔ P (9*d-1)) :
    ∀ d∈ScaledOuterWallet.outstanding B, P d ↔ P (9*d-1) := by
  let X:=196609*ScaledOuterTrajectories.top B
  have cap : X≤152*W B+2 := by
    have l:=ScaledOuterWallet.floor bot
    have h:=(ScaledOuterTrajectories.compact bot).2.2.2
    dsimp [X];omega
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro member
    by_cases paid : smaller d=true
    · apply by_size inv paid
      intro k earlier
      let e:=10+288*k
      change P e ↔ P (9*e-1)
      have bound : d<X := mem_range.mp (mem_filter.mp member).1
      have less : e<d := earlier
      by_cases cheap : W e<W B
      · exact outer e (by dsimp [e];omega) (by dsimp [e];omega) cheap
      by_cases old : Accepted e=true
      · exact ScaledOuterWallet.spend inv old (by omega) outer
      exact ih e less (mem_filter.mpr ⟨mem_range.mpr (less.trans bound),by dsimp [e];omega,
        Nat.le_of_not_gt cheap,old⟩)
    · exact holes d (mem_filter.mpr ⟨member,Bool.eq_false_iff.mpr paid⟩)

theorem count {B : ℕ} (large : WholeParentPowerBlocks.cutoff≤196609*ScaledOuterTrajectories.top B) :
    (frontier B).card^20≤ WholeParentPowerBlocks.constant*(196609*ScaledOuterTrajectories.top B)^19 :=
  (Nat.pow_le_pow_left (card_filter_le ..) 20).trans (ScaledOuterWallet.count large)

theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    (∀ B, Bottom B → TriplingAgreementBelowWith W P B → ∀ d∈frontier B, P d ↔ P (9*d-1)) := by
  constructor
  · intro agreement B bot outer d member
    exact (ScaledOuterWallet.criterion inv).mp agreement B bot outer d (mem_filter.mp member).1
  intro required
  apply (ScaledOuterWallet.criterion inv).mpr
  intro B bot outer
  exact close inv bot outer (required B bot outer)

/-- Actual Collatz convergence is equivalent to buying only these finite
helper lists at the original three-row rank. -/
theorem collatz_iff :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔
    (∀ B, Bottom B → TriplingAgreementBelowWith W ReachesOne B →
       ∀ d∈frontier B, ReachesOne d ↔ ReachesOne (9*d-1)) := by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  constructor
  · intro all
    apply (criterion inv).mp
    intro n pn _
    exact ⟨fun _ => all _ (by omega),fun _ => all n pn⟩
  intro cases n pos
  have agreement:=(criterion inv).mpr cases
  apply TriplingNineStackedThree.collatz_of _ n pos
  intro b pb unit _ _ _
  exact agreement b pb unit

#print axioms collatz_iff
#print axioms order
#print axioms close
#print axioms count
#print axioms criterion
end CollatzConjecture.ScaledResidualRecursion
