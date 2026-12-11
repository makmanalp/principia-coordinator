import Collatz.Community.Ledger.ScaledResidualRecursion
import Collatz.Community.Ledger.IndependentParentEndpoints

namespace CollatzConjecture.IndependentParentFrontier
open Function Finset TriplingNineStackedThree EvenCoverActualParent EvenCoverParentDensity
open IndependentParentEndpoints (horizon)
open private by_size from Collatz.Community.Ledger.ScaledResidualRecursion
open private minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
set_option maxHeartbeats 1200000

abbrev Menu := ℕ → Finset ℕ
abbrev Q (P : ℕ→Prop) (d : ℕ) := P d ↔ P (9*d-1)

/-- A pointwise purchase from the original caller. It can be applied before or
after an interval restriction, because it assumes only the same callback. -/
def Refines (F G : Menu) : Prop :=
  (∀ b, G b ⊆ F b) ∧
  (∀ {P : ℕ→Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ {b : ℕ}, TriplingAgreementBelowWith W P b → ∀ {d : ℕ}, d∈F b →
    (d∈G b → Q P d) → Q P d)

theorem refl (F : Menu) : Refines F F := by
  refine ⟨fun _ => Finset.Subset.rfl,?_⟩
  intro P inv b outer d mem callback
  exact callback mem

theorem trans {F G H : Menu} (a : Refines F G) (b : Refines G H) : Refines F H := by
  refine ⟨fun n => (b.1 n).trans (a.1 n),?_⟩
  intro P inv n outer d mem final
  exact a.2 inv outer mem (fun mid => b.2 inv outer mid final)

theorem filter_paid (F : Menu) (buy : ℕ → ℕ → Prop) [DecidableRel buy]
    (use : ∀ {P : ℕ→Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
      ∀ {b : ℕ}, TriplingAgreementBelowWith W P b → ∀ {d : ℕ}, buy b d → Q P d) :
    Refines F (fun b => (F b).filter fun d => ¬buy b d) := by
  refine ⟨fun _ => filter_subset ..,?_⟩
  intro P inv b outer d mem needed
  by_cases found : buy b d
  · exact use inv outer found
  exact needed (mem_filter.mpr ⟨mem,found⟩)

def frontier (F : Menu) (b : ℕ) := (F b).filter fun d => d<196609*IndependentParentEndpoints.cap b

theorem subset (F : Menu) (b : ℕ) : frontier F b ⊆ F b := filter_subset .. 

theorem cap_le_top {b : ℕ} (bot : Bottom b) : IndependentParentEndpoints.cap b ≤ ScaledOuterTrajectories.top b := by
  have clk : ScaledOuterTrajectories.clock b ≤ horizon b := by
    unfold ScaledOuterTrajectories.clock horizon;split <;> omega
  have h:=IndependentParentEndpoints.optimal (b:=b) (i:=0) (j:=ScaledOuterTrajectories.clock b)
    (Nat.zero_le _) clk
  change IndependentParentEndpoints.cap b ≤ max b (ScaledOuterTrajectories.top b) at h
  simpa only [max_eq_right (ScaledOuterTrajectories.compact bot).2.1] using h

private theorem label {P : ℕ→Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

theorem bottom {F : Menu} (paid : Refines ScaledResidualRecursion.frontier F)
    {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (bot : Bottom b)
    (outer : TriplingAgreementBelowWith W P b) (holes : ∀ d∈frontier F b, Q P d) : Q P b := by
  have capbound:=cap_le_top bot
  obtain ⟨pb,_,_,total⟩:=ScaledOuterTrajectories.compact bot
  have floor:=ScaledOuterWallet.floor bot
  have room : 196609*IndependentParentEndpoints.cap b ≤ 152*W b+2 := by omega
  have small (n : ℕ) (member : n∈HeightThreeOuterWallet.residual b (196609*IndependentParentEndpoints.cap b)) : Q P n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      obtain ⟨inside,row,dear,old⟩:=mem_filter.mp member
      have short:=mem_range.mp inside
      by_cases yes : ScaledResidualRecursion.smaller n=true
      · apply by_size inv yes
        intro k lt
        let e:=10+288*k
        change Q P e
        have before : e<n := lt
        by_cases cheap : W e<W b
        · exact outer e (by dsimp [e];omega) (by dsimp [e];omega) cheap
        by_cases direct : Accepted e=true
        · exact ScaledOuterWallet.spend inv direct (by omega) outer
        exact ih e before (mem_filter.mpr ⟨mem_range.mpr (before.trans short),by dsimp [e];omega,
          Nat.le_of_not_gt cheap,direct⟩)
      have previous : n∈ScaledResidualRecursion.frontier b :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),row,dear,old⟩,Bool.eq_false_iff.mpr yes⟩
      exact paid.2 inv outer previous (fun m => holes n (mem_filter.mpr ⟨m,short⟩))
  obtain ⟨i,_,j,_,lo,hi⟩:=IndependentParentEndpoints.clocks b
  have pos (k n : ℕ) (hn : 0<n) : 0<shortcutStep^[k] n := by
    have h:=minimum n k
    by_contra! zero
    rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at h
    omega
  have left:=ScaledOuterWallet.funded inv room outer small (pos i b pb) lo
  have right:=ScaledOuterWallet.funded inv room outer small (pos j (9*b-1) (by omega)) hi
  exact ((label inv i b).trans left).trans ((label inv j (9*b-1)).trans right).symm

theorem criterion {F : Menu} (paid : Refines ScaledResidualRecursion.frontier F)
    {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier F b,Q P d) := by
  constructor
  · intro all b _ _ d mem
    have base:=paid.1 b ((subset F b) mem)
    obtain ⟨_,row,_,_⟩:=mem_filter.mp (mem_filter.mp base).1
    exact all d (by omega) (by omega)
  intro all
  apply (SeparateWalletCriterion.criterion inv).mpr
  have cut (b : ℕ) (bot : Bottom b) (below : TriplingAgreementBelowWith W P b) :=
    bottom paid inv bot below (all b bot below)
  exact ⟨fun _ _ _ => cut _ (Or.inl (by omega)),
    fun _ _ _ => cut _ (Or.inr (Or.inl (by omega))),
    fun _ _ _ => cut _ (Or.inr (Or.inr (by omega)))⟩

#print axioms trans
#print axioms cap_le_top
#print axioms bottom
#print axioms criterion
end CollatzConjecture.IndependentParentFrontier
