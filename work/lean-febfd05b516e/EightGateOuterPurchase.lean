import Collatz.Community.Ledger.EightGateMixedRow
import Collatz.Community.Ledger.ScaledPersistentGates
import Collatz.Community.Ledger.TriplingProfile214Seven

namespace CollatzConjecture.EightGateOuterPurchase
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open EightGateMixedRow (source gates)
open TriplingAffineRoute (Form value)
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
open private helper5 from Collatz.Community.Ledger.TriplingNineStackedThree
open private not_old not_smaller from Collatz.Community.Ledger.ScaledPersistentGates
set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

theorem price (q : ℕ) : W (source q)=ExactEvenGatePrice.rate*source q := by
  have shape : source q=10+288*(1+12*q) := by unfold source;omega
  rw [shape,ExactEvenGatePrice.price]

/-- Every gate of the actual k=2 mod24 leaf is strictly below a 128th
of the nominal helper rank at the common successor W1. -/
theorem discount (q : ℕ) {f : Form} (mem : f∈gates) :
    128*W (value f q)<W (source q) := by
  let e:=value f q
  obtain ⟨positive,_,small⟩:=EightGateMixedRow.bounds q mem
  have cap:=cap_rank 1 e (by decide)
  change W e≤2097152000*rank e at cap
  have limit : rank e≤(weight 4*171)*source q := by
    rcases small with ⟨typ,sz⟩|⟨bottom,sz⟩
    · have tick : TriplingProfile214Seven.inS e=true := by
        rcases typ with l|r
        · unfold TriplingProfile214Seven.inS;simp [show e%144=46 from l]
        · unfold TriplingProfile214Seven.inS;simp [show e%288=118 from r]
      obtain ⟨free,_,light⟩:=helper5 e tick
      rw [rank,ite_eq_left free]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul light sz
    · rw [ThreeOriginalPrices.rank_bottom e bottom]
      exact sz.trans (Nat.mul_le_mul_right _ (by decide +kernel : 1369≤ weight 4*171))
  have rate : 128*(2097152000*(weight 4*171))<ExactEvenGatePrice.rate := by decide +kernel
  have p : 0<source q := by unfold source;omega
  have comparison:=Nat.mul_lt_mul_of_pos_right rate p
  rw [price]
  change 128*W e<_
  calc
    128*W e ≤ 128*(2097152000*((weight 4*171)*source q)) :=
      Nat.mul_le_mul_left _ (cap.trans (Nat.mul_le_mul_left _ limit))
    _ = (128*(2097152000*(weight 4*171)))*source q := by ring
    _ < _ := comparison

theorem pay {P : ℕ→Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) {B q : ℕ}
    (fit : W (source q)≤128*W B) (outer : TriplingAgreementBelowWith W P B) :
    P (source q) ↔ P (9*source q-1) := by
  apply EightGateMixedRow.cover inv q
  intro f mem
  obtain ⟨pos,unit,_⟩:=EightGateMixedRow.bounds q mem
  exact outer _ pos unit (Nat.lt_of_mul_lt_mul_left ((discount q mem).trans_le fit))

def frontier (B : ℕ) := (ScaledResidualRecursion.frontier B).filter fun d =>
  ¬(d%3456=298 ∧ W d≤128*W B)

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    (∀ B, Bottom B → TriplingAgreementBelowWith W P B → ∀ d∈frontier B,P d ↔ P (9*d-1)) := by
  constructor
  · intro all B bot outer d mem
    exact (ScaledResidualRecursion.criterion inv).mp all B bot outer d (mem_filter.mp mem).1
  intro all
  apply (ScaledResidualRecursion.criterion inv).mpr
  intro B bot outer d mem
  by_cases buy : d%3456=298 ∧ W d≤128*W B
  · have eq : d=source (d/3456) := by unfold source;omega
    rw [eq] at buy ⊢
    exact pay inv buy.2 outer
  exact all B bot outer d (mem_filter.mpr ⟨mem,buy⟩)

theorem count {B : ℕ} (large : WholeParentPowerBlocks.cutoff≤196609*ScaledOuterTrajectories.top B) :
    (frontier B).card^20≤ WholeParentPowerBlocks.constant*(196609*ScaledOuterTrajectories.top B)^19 :=
  (Nat.pow_le_pow_left (card_filter_le ..) 20).trans (ScaledResidualRecursion.count large)

private theorem progression (t : ℕ) : MixedNamedEvenHelper.c t%3456=298 := by
  have step (u : ℕ) : ((2:ℕ)^(MixedNamedEvenHelper.a u))%48=16 := by
    induction u with
    | zero => decide +kernel
    | succ u ih =>
      rw [show MixedNamedEvenHelper.a (u+1)=MixedNamedEvenHelper.a u+6 by unfold MixedNamedEvenHelper.a;omega,
        pow_add,Nat.mul_mod,ih]
      decide
  have pow:=step t
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 12≤MixedNamedEvenHelper.a t by unfold MixedNamedEvenHelper.a;omega)
  unfold MixedNamedEvenHelper.c;omega

private theorem named_price (t : ℕ) :
    W (MixedNamedEvenHelper.c t)=ExactEvenGatePrice.rate*MixedNamedEvenHelper.c t := by
  rw [MixedNamedEvenHelper.named,ExactEvenGatePrice.price]

private theorem next_price (t : ℕ) :
    W (MixedNamedEvenHelper.c (t+1))≤65*W (MixedNamedEvenHelper.c t) := by
  rw [named_price,named_price,Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 12≤MixedNamedEvenHelper.a t by unfold MixedNamedEvenHelper.a;omega)
  unfold MixedNamedEvenHelper.c
  rw [show MixedNamedEvenHelper.a (t+1)=MixedNamedEvenHelper.a t+6 by unfold MixedNamedEvenHelper.a;omega,pow_add]
  omega

/-- At each sufficiently large original caller, find a literal gate
which failed the previous finite classifier but is now purchased. -/
theorem strict {B : ℕ} (bot : Bottom B) (large : W (MixedNamedEvenHelper.c 0)<W B) :
    ∃ t, MixedNamedEvenHelper.c t∈ScaledResidualRecursion.frontier B ∧
         MixedNamedEvenHelper.c t∉frontier B := by
  let fee:=fun t => W (MixedNamedEvenHelper.c t)
  have any : ∃ t, W B≤ fee t := by
    refine ⟨W B,?_⟩
    have expo : W B+10≤MixedNamedEvenHelper.a (W B) := by unfold MixedNamedEvenHelper.a;omega
    have lt:=Nat.lt_two_pow_self (n:=MixedNamedEvenHelper.a (W B))
    have pos : 8192≤(2:ℕ)^(MixedNamedEvenHelper.a (W B)) :=
      Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 13≤MixedNamedEvenHelper.a (W B) by unfold MixedNamedEvenHelper.a;omega)
    have rpos : 1≤ ExactEvenGatePrice.rate := by decide +kernel
    have grow:=Nat.mul_le_mul_right (MixedNamedEvenHelper.c (W B)) rpos
    dsimp only [fee]
    rw [named_price]
    unfold MixedNamedEvenHelper.c at grow ⊢;omega
  let n:=Nat.find any
  have expensive : W B≤ fee n := Nat.find_spec any
  have pn : 0<n := by
    by_contra! zero
    have e : n=0 := by omega
    rw [e] at expensive;change W B≤ W (MixedNamedEvenHelper.c 0) at expensive
    omega
  have prev : fee (n-1)<W B := Nat.lt_of_not_ge (Nat.find_min any (show n-1<n by omega))
  have fit:=next_price (n-1)
  rw [Nat.sub_add_cancel pn] at fit
  change fee n≤65*fee (n-1) at fit
  have fits : fee n≤128*W B := by omega
  let d:=MixedNamedEvenHelper.c n
  have full : W B≤2097152000*B := by
    have h:=cap_rank 1 B (by decide)
    rw [ThreeOriginalPrices.rank_bottom B bot] at h;exact h
  have phys : d<B := by
    have r : 128*2097152000<ExactEvenGatePrice.rate := by decide +kernel
    have bpos:=(ScaledOuterTrajectories.compact bot).1
    have pr:=Nat.mul_lt_mul_of_pos_right r bpos
    have h : ExactEvenGatePrice.rate*d≤128*W B := by simpa only [fee,d,named_price] using fits
    have ub:=Nat.mul_le_mul_left 128 full
    rw [←Nat.mul_assoc] at ub
    exact Nat.lt_of_mul_lt_mul_left ((h.trans ub).trans_lt pr)
  have bounds:=(ScaledOuterTrajectories.compact bot).2.1
  have ph:=progression n
  have phase : d%288=10 := by dsimp [d];rw [MixedNamedEvenHelper.named];omega
  have old : d∈ScaledResidualRecursion.frontier B := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),phase,expensive,not_old n⟩,not_smaller n⟩
  refine ⟨n,old,?_⟩
  intro keep
  exact (mem_filter.mp keep).2 ⟨ph,fits⟩

#print axioms discount
#print axioms pay
#print axioms strict
#print axioms criterion
end CollatzConjecture.EightGateOuterPurchase
