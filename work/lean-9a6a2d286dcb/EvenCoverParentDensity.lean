import Collatz.Community.Ledger.EvenCoverStrictPrice
import Collatz.Community.Ledger.CommonRankLowRowSeed
import Collatz.Community.Ledger.CommonRankMixedCentre

namespace CollatzConjecture.EvenCoverParentDensity
open Function Finset EvenCoverActualParent CommonRankParentTail TriplingNineStackedThree

def test (B j : ℕ) : Bool :=
  let x:=shortcutStep^[j] B
  let y:=shortcutStep^[j] (9*B-1)
  decide (0<x ∧ 0<y ∧ budget*x<B ∧ budget*y<B)

def Ready (B : ℕ) : Bool := (List.range (max 768 B.log2+1)).any (test B)

theorem ready_of {B j : ℕ} (bound : j ≤ max 768 B.log2)
    (h : test B j=true) : Ready B=true :=
  List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by omega),h⟩

theorem ready_good {B : ℕ} (bot : Bottom B) (h : Ready B=true) : Good B := by
  obtain ⟨j,_,ok⟩:=List.any_eq_true.mp h
  have facts:=of_decide_eq_true ok
  obtain ⟨a,b,c,d⟩:=facts
  have eq : cost=budget := by decide +kernel
  exact ⟨j,j,a,b,by simpa only [eq] using c.le.trans (bottom_floor bot),
    by simpa only [eq] using d.le.trans (bottom_floor bot)⟩

/-- A common ordinary point, or either ordering of the terminal pair,
already certifies the invariant-label comparison directly. -/
def contact (B j : ℕ) : Bool :=
  let x:=shortcutStep^[j] B
  let y:=shortcutStep^[j] (9*B-1)
  decide (x=y ∨ (x=1 ∧ y=2) ∨ (x=2 ∧ y=1))

def Accepted (B : ℕ) : Bool :=
  Ready B || (List.range (max 768 B.log2+1)).any (contact B)

theorem accepts_of {B : ℕ} (h : Ready B=true) : Accepted B=true :=
  Bool.or_eq_true_iff.mpr (Or.inl h)

theorem direct {B j : ℕ} {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (hit : contact B j=true) : P B ↔ P (9*B-1) := by
  have path (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply'];exact ih.trans (inv _)
  have lo:=path j B
  have hi:=path j (9*B-1)
  have base : P 1 ↔ P 2 := inv 1
  apply lo.trans
  apply Iff.trans _ hi.symm
  rcases of_decide_eq_true hit with h|⟨a,b⟩|⟨a,b⟩
  · rw [h]
  · rwa [a,b]
  · rw [a,b];exact base.symm

theorem accepted_pay {B : ℕ} {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (bot : Bottom B) (below : TriplingAgreementBelowWith W P B) (h : Accepted B=true) :
    P B ↔ P (9*B-1) := by
  rcases Bool.or_eq_true_iff.mp h with paid|hit
  · exact EvenCoverActualParent.pay inv below (ready_good bot paid)
  obtain ⟨_,_,hj⟩:=List.any_eq_true.mp hit
  exact direct inv hj

def exceptional (X : ℕ) : Finset ℕ := (Icc 1 X).filter (fun B => Bottom B ∧ Accepted B ≠ true)

theorem parent {n B : ℕ} (depth : 32 ≤ n) (size : 2^(300*n) ≤ B)
    (_bot : Bottom B) (one : shortcutOddCount (100*n) B ≤ 60*n)
    (two : shortcutOddCount (100*n) (9*B-1) ≤ 60*n) : Ready B=true := by
  have bp : 0<B := lt_of_lt_of_le (Nat.two_pow_pos _) size
  obtain ⟨l,a⟩:=endpoint depth size bp (by omega : B ≤ 9*B) one
  obtain ⟨r,b⟩:=endpoint depth size (by omega : 0<9*B-1) (by omega : 9*B-1 ≤ 9*B) two
  have bound:= (Nat.le_log2 bp.ne').mpr size
  apply ready_of (j:=100*n) (le_trans (by omega : 100*n ≤ B.log2) (le_max_right _ _))
  exact decide_eq_true ⟨l,r,a,b⟩

/-- The counted objects are the actual bottom callers at the unchanged rank.
Previously paid high, companion and seed rows may be discarded as well. -/
theorem estimate (n X : ℕ) (depth : 32 ≤ n) :
    4^n*(exceptional X).card ≤ 4^n*2^(300*n)+2*(X+1+2^(100*n)) := by
  classical
  have sub : exceptional X ⊆ range (2^(300*n)) ∪ bad n X := by
    intro B hb
    obtain ⟨within,bot,nogood⟩:=mem_filter.mp hb
    by_cases size : 2^(300*n) ≤ B
    · apply mem_union_right _
      apply mem_filter.mpr
      refine ⟨within,?_⟩
      by_contra! both
      exact nogood (accepts_of (parent depth size bot both.1 both.2))
    · exact mem_union_left _ (mem_range.mpr (by omega))
  have h:=(card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at h
  have mul:=Nat.mul_le_mul_left (4^n) h
  rw [Nat.mul_add] at mul
  exact mul.trans (Nat.add_le_add_left (counts n X) _)

theorem scaled {n X : ℕ} (depth : 32 ≤ n) (room : 2^(600*n) ≤ X) :
    4^n*(exceptional X).card ≤ 7*X := by
  have e:=estimate n X depth
  have p : 4^n*2^(300*n) ≤ X := by
    have id : (4:ℕ)^n=2^(2*n) := by rw [pow_mul];rfl
    rw [id,←pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2*n+300*n ≤ 600*n)).trans room
  have q : 2^(100*n) ≤ X := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 100*n ≤ 600*n)).trans room
  have xp:= (Nat.two_pow_pos (600*n)).trans_le room
  omega

/-- Zero upper density of remaining parent obligations, uniformly across
the three complete callbacks. The exceptional parents still require proof. -/
theorem density_zero (K : ℕ) : ∃ X0 : ℕ, ∀ X ≥ X0, K*(exceptional X).card ≤ X := by
  let n:=32+7*K
  refine ⟨2^(600*n),fun X room => ?_⟩
  have h:=scaled (by dsimp [n];omega : 32 ≤ n) room
  have a : 7*K ≤ 4^n := by
    have p:=Nat.lt_two_pow_self (n:=n)
    have q:=Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 4) n
    have r : 7*K ≤ n := by dsimp [n];omega
    omega
  have mul:=(Nat.mul_le_mul_right (exceptional X).card a).trans h
  rw [Nat.mul_assoc] at mul
  exact Nat.le_of_mul_le_mul_left mul (by decide)

/-- Relative density zero also holds inside every fixed positive-stride
arithmetic progression, hence inside each row or fixed admissible height. -/
def progression (a d N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun k => Bottom (a+d*k) ∧ Accepted (a+d*k) ≠ true)

theorem progression_zero (a d : ℕ) (pd : 0<d) (K : ℕ) :
    ∃ N0 : ℕ, ∀ N ≥ N0, K*(progression a d N).card ≤ N := by
  classical
  obtain ⟨X0,bound⟩:=density_zero (K*(d+1))
  refine ⟨X0+a,fun N large => ?_⟩
  have inject : (progression a d N).card ≤ (exceptional (a+d*N)).card := by
    apply card_le_card_of_injOn (fun k => a+d*k) _
      (by intro i _ j _ e;exact Nat.eq_of_mul_eq_mul_left pd (Nat.add_left_cancel e))
    intro k hk
    obtain ⟨within,flags⟩:=mem_filter.mp hk
    obtain ⟨pos,small⟩:=mem_Icc.mp within
    change a+d*k ∈ exceptional (a+d*N)
    apply mem_filter.mpr
    have room:=Nat.mul_le_mul_left d small
    have pk : 0<d*k := Nat.mul_pos pd pos
    exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,flags⟩
  have room:=Nat.le_mul_of_pos_left N pd
  have h:=(Nat.mul_le_mul_left (K*(d+1)) inject).trans (bound (a+d*N) (by omega))
  have limit : a+d*N ≤ (d+1)*N := by rw [Nat.add_mul,one_mul];omega
  have final:=h.trans limit
  rw [show K*(d+1)*(progression a d N).card=(d+1)*(K*(progression a d N).card) by ring] at final
  exact Nat.le_of_mul_le_mul_left final (by omega)

theorem low224_progression (t : ℕ) (pos : 0<t) :
    let k:=2^768*t
    ¬2^19 ∣ 56+72*k ∧ Ready (244+288*k)=true := by
  dsimp only
  have eq : 244+288*(2^768*t)=244+2^768*(288*t) := by ring
  have bot : Bottom (244+288*(2^768*t)) := Or.inl (by omega)
  obtain ⟨l,r,a,b⟩:=CommonRankLowRowSeed.rail (288*t) (by omega)
  rw [←eq] at l r a b
  refine ⟨CommonRankLowRowSeed.old_guard t,ready_of (j:=768) (le_max_left _ _) ?_⟩
  exact decide_eq_true ⟨l,r,a,b⟩

/-- A full low224 family separates ordinary contact from the interval
purchase at *every* clock examined by the finite wallet-only algorithm. -/
theorem strict_family (t : ℕ) :
    let a:=CommonRankNegativeCentre.exponent t
    let B:=CommonRankNegativeCentre.source a
    ∃ k : ℕ, B=244+288*k ∧ ¬2^19 ∣ 56+72*k ∧ Ready B=false ∧ Accepted B=true := by
  dsimp only
  let B:=CommonRankNegativeCentre.source (CommonRankNegativeCentre.exponent t)
  obtain ⟨k,hk,openH,meet,all⟩:=CommonRankNegativeCentre.row t
  refine ⟨k,hk,openH,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro paid
    obtain ⟨j,mem,h⟩:=List.any_eq_true.mp paid
    have bound := List.mem_range.mp mem
    have data:=of_decide_eq_true h
    exact (Nat.not_lt_of_ge (all j (by omega))) data.2.2.1
  · apply Bool.or_eq_true_iff.mpr
    right
    apply List.any_eq_true.mpr
    refine ⟨21,List.mem_range.mpr (by omega),decide_eq_true (Or.inl meet)⟩

/-- The decidable residual is genuinely cofinal, even on low224. The
certified comparison does not depend on the later behavior of either arm. -/
theorem infinite_residual (N : ℕ) : ∃ k, N<244+288*k ∧ ¬2^19 ∣ 56+72*k ∧
    Accepted (244+288*k)=false := by
  let B:=CommonRankMixedCentre.B N
  obtain ⟨k,eq,old,all⟩:=CommonRankMixedCentre.previous_low N
  change B=244+288*k at eq
  have wide : N<B := by
    have h:=Nat.lt_two_pow_self (n:=CommonRankMixedCentre.a N)
    dsimp [B,CommonRankMixedCentre.B,CommonRankMixedCentre.a] at h ⊢
    omega
  refine ⟨k,eq ▸ wide,old,?_⟩
  rw [←eq]
  apply Bool.eq_false_iff.mpr
  intro ok
  rcases Bool.or_eq_true_iff.mp ok with affordable|hit
  · obtain ⟨j,mem,price⟩:=List.any_eq_true.mp affordable
    have limit:=List.mem_range.mp mem
    change j < max 768 (CommonRankMixedCentre.B N).log2+1 at limit
    exact (Nat.not_lt_of_ge (all j (by omega)).1) (of_decide_eq_true price).2.2.1
  · obtain ⟨j,mem,contactHit⟩:=List.any_eq_true.mp hit
    have limit:=List.mem_range.mp mem
    change j < max 768 (CommonRankMixedCentre.B N).log2+1 at limit
    obtain ⟨_,above,ne⟩:=all j (by omega)
    change 2<shortcutStep^[j] B at above
    change shortcutStep^[j] B ≠ shortcutStep^[j] (9*B-1) at ne
    rcases of_decide_eq_true contactHit with e|⟨e,_⟩|⟨e,_⟩
    · exact ne e
    · omega
    · omega

open CommonRankNegativeCentre (source)
open private minimum run forms from Collatz.Community.Ledger.CommonRankNegativeCentre

private theorem raw_floor {a j : ℕ} (large : 28 ≤ a) (limit : j ≤ a) :
    source a ≤ 2^28*shortcutStep^[j] (source a) := by
  by_cases early : j ≤ 28
  · exact (minimum _ j).trans (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) early).trans (by decide : (2:ℕ)^28 ≤ 2^28)))
  obtain ⟨k,e⟩:=Nat.exists_eq_add_of_le (show 28 ≤ j by omega)
  have rem : k ≤ a-28 := by omega
  let u:=3^11*2^(a-28-k)
  have up : 0<u := by dsimp [u];positivity
  have split : 3^11*2^(a-28)=2^k*u := by
    have pw : (2:ℕ)^k*2^(a-28-k)=2^(a-28) := by rw [←pow_add,Nat.add_sub_of_le rem]
    change 3^11*2^(a-28)=2^k*(3^11*2^(a-28-k))
    rw [←pw];ring
  have at28:=(forms a large).2
  have tail : shortcutStep^[j] (source a)=3^k*u-1 := by
    rw [show j=k+28 by omega,iterate_add_apply,at28,split,run _ _ up]
  have more:=Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) k)
  have monotone : shortcutStep^[28] (source a) ≤ shortcutStep^[j] (source a) := by
    rw [at28,split,tail];omega
  exact (minimum _ 28).trans (Nat.mul_le_mul (by decide : (2:ℕ)^28 ≤ 2^28) monotone)

/-- At every inspected lower-arm endpoint of the strict low224 family,
the specific even-index comparison 10+288*x fails at the actual caller. -/
theorem actual_helper_wall (t : ℕ) :
    let a:=CommonRankNegativeCentre.exponent t
    let B:=CommonRankNegativeCentre.source a
    ∀ j ≤ max 768 B.log2, let x:=shortcutStep^[j] B
      (10+288*x)<196609*x ∧ W B < W (10+288*x) := by
  dsimp only
  let a:=CommonRankNegativeCentre.exponent t
  let B:=CommonRankNegativeCentre.source a
  obtain ⟨k,eq,_,_,_⟩:=CommonRankNegativeCentre.row t
  have bot : Bottom B := Or.inl (by change B=244+288*k at eq;rw [eq];omega)
  have large : 774 ≤ a := by dsimp [a,CommonRankNegativeCentre.exponent];omega
  have pow:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 12 ≤ a)
  change 4096 ≤ 2^a at pow
  have bp : 0<B := by dsimp only [B,CommonRankNegativeCentre.source];omega
  have log : B.log2<a := (Nat.log2_lt bp.ne').mpr (by dsimp only [B,CommonRankNegativeCentre.source];omega)
  intro j hj
  change j ≤ max 768 B.log2 at hj
  have floor:=raw_floor (a:=a) (j:=j) (by omega) (hj.trans (max_le (by omega) log.le))
  change B ≤ 2^28*shortcutStep^[j] B at floor
  have positive : 0<shortcutStep^[j] B := by
    by_contra! h
    have zero:=Nat.eq_zero_of_le_zero h
    rw [zero,Nat.mul_zero] at floor
    omega
  exact (EvenCoverStrictPrice.blocked_helper bot positive floor).2.2

/-- The mixed-centre residual also fails the literal W-price check
at an identified compulsory even-index helper of each tested endpoint. -/
theorem mixed_helper_wall (t : ℕ) :
    let B:=CommonRankMixedCentre.B t
    ∀ j ≤ max 768 B.log2, let x:=shortcutStep^[j] B
      (10+288*x)<196609*x ∧ W B < W (10+288*x) := by
  dsimp only
  let B:=CommonRankMixedCentre.B t
  obtain ⟨k,eq,_,info⟩:=CommonRankMixedCentre.previous_low t
  have bot : Bottom B := Or.inl (by change B=244+288*k at eq;rw [eq];omega)
  have large : 812 ≤ CommonRankMixedCentre.a t := by unfold CommonRankMixedCentre.a;omega
  have pow:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 12 ≤ CommonRankMixedCentre.a t)
  change 4096 ≤ 2^(CommonRankMixedCentre.a t) at pow
  have bp : 0<B := by dsimp only [B,CommonRankMixedCentre.B];omega
  have log : B.log2 < CommonRankMixedCentre.a t :=
    (Nat.log2_lt bp.ne').mpr (by dsimp only [B,CommonRankMixedCentre.B];omega)
  intro j hj
  change j ≤ max 768 B.log2 at hj
  have le:=hj.trans (max_le (by omega : 768 ≤ CommonRankMixedCentre.a t) log.le)
  have low := (CommonRankMixedCentre.stubborn t j le).1
  have floor:=low.trans (Nat.mul_le_mul_right _ (by decide : (32:ℕ) ≤ 2^28))
  have pos:=(info j hj).2.1
  exact (EvenCoverStrictPrice.blocked_helper bot (by omega) floor).2.2

open private cap_rank off_rank from Collatz.Community.Ledger.ThreeLow224RankWindow

/-- Raising the scale L of this preserved rank cannot remedy this failed
even-index purchase: it makes the off-bottom helper more costly as well. -/
theorem all_scales_helper {B x : ℕ} (bot : Bottom B) (px : 0<x) (room : B ≤ 2^28*x)
    (L : ℕ) (positive : 1 ≤ L) :
    let c:=10+288*x
    c<196609*x ∧ ThreeLow224RankWindow.W L B < ThreeLow224RankWindow.W L c := by
  let c:=10+288*x
  have off : ¬Bottom c := by unfold Bottom;dsimp [c];omega
  have expensive : weight 5*c ≤ rank c := by
    unfold rank
    split
    · have row : c%144=10 := by dsimp [c];omega
      simp [tier,row]
    · exact Nat.mul_le_mul_left _ (by omega)
  have base:=Nat.mul_le_mul_right x (by decide +kernel : (2:ℕ)^28 ≤ weight 5)
  have strict : B < rank c := (room.trans base).trans_lt ((Nat.mul_lt_mul_of_pos_left
    (show x<c by dsimp [c];omega) (by decide : 0<weight 5)).trans_le expensive)
  have cap:=cap_rank L B positive
  rw [ThreeOriginalPrices.rank_bottom B bot] at cap
  refine ⟨by omega,?_⟩
  change ThreeLow224RankWindow.W L B < ThreeLow224RankWindow.W L c
  rw [off_rank L c off]
  exact cap.trans_lt (Nat.mul_lt_mul_of_pos_left strict (Nat.mul_pos (by decide) (by omega)))

def FiniteRemaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬Accepted (244+288*k) →
    TriplingAgreementBelowWith W P (244+288*k) → (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬Accepted (91+144*i) →
    TriplingAgreementBelowWith W P (91+144*i) → (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
  (∀ h, ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
    (∃ g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) → ¬Accepted (82+288*h) →
    TriplingAgreementBelowWith W P (82+288*h) → (P (82+288*h) ↔ P (9*(82+288*h)-1)))

theorem finite_criterion {P : ℕ→Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (∀ n : ℕ, 0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔ FiniteRemaining P := by
  rw [ThreeLow224RankWindow.residue_agreement_iff_remaining 1 (by decide) inv]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun k h _ => a k h,fun i h _ => b i h,fun k h _ => c k h⟩
  · rintro ⟨a,b,c⟩
    have cut (B : ℕ) (bot : Bottom B)
        (old : ¬Accepted B → TriplingAgreementBelowWith W P B → (P B ↔ P (9*B-1)))
        (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
      by_cases h : Accepted B=true
      · exact accepted_pay inv bot below h
      · exact old h below
    exact ⟨fun k h => cut _ (Or.inl (by omega)) (a k h),
      fun i h => cut _ (Or.inr (Or.inl (by omega))) (b i h),
      fun t h => cut _ (Or.inr (Or.inr (by omega))) (c t h)⟩

#print axioms all_scales_helper
#print axioms mixed_helper_wall
#print axioms actual_helper_wall
#print axioms infinite_residual
#print axioms strict_family
#print axioms finite_criterion
#print axioms parent
#print axioms density_zero
#print axioms progression_zero
#print axioms low224_progression
end CollatzConjecture.EvenCoverParentDensity
