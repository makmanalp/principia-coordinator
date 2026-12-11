import Collatz.Community.Ledger.SeparateWalletNoCommon
import Collatz.Community.Ledger.SeparateWalletCriterion

namespace CollatzConjecture.SeparateWalletStrict
open Function TriplingNineStackedThree EvenCoverActualParent CommonRankParentTail
open EvenCoverParentDensity (Accepted)
open SeparateWalletCriterion (arm passes arm_iff allowance224)
open SeparateWalletWitness (B a D)
open private cap_rank from Collatz.Community.Ledger.ThreeLow224RankWindow
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096

private theorem reject {x : ℕ} (info : ∀ j ≤ max 768 x.log2,
    x≤budget*shortcutStep^[j] x ∧ 2<shortcutStep^[j] x ∧
    shortcutStep^[j] x≠shortcutStep^[j] (9*x-1)) : Accepted x=false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  rcases Bool.or_eq_true_iff.mp ok with cheap|hit
  · obtain ⟨j,mem,ready⟩:=List.any_eq_true.mp cheap
    have bound:=List.mem_range.mp mem
    change j < max 768 x.log2+1 at bound
    exact (Nat.not_lt_of_ge (info j (by omega)).1) (of_decide_eq_true ready).2.2.1
  · obtain ⟨j,mem,contact⟩:=List.any_eq_true.mp hit
    have bound:=List.mem_range.mp mem
    change j < max 768 x.log2+1 at bound
    obtain ⟨_,above,ne⟩:=info j (by omega)
    rcases of_decide_eq_true contact with h|⟨h,_⟩|⟨h,_⟩
    · exact ne h
    · omega
    · omega

private theorem large (t : ℕ) : 2^111*2<B t := by
  have h:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 120≤a t by unfold a;omega)
  unfold B D;omega
private theorem limit (t : ℕ) : max 768 (B t).log2≤a t := by
  have h:=large t
  have pos:=Nat.two_pow_pos (a t)
  have log : (B t).log2<a t := (Nat.log2_lt (by omega : B t≠0)).mpr (by unfold B D;omega)
  exact max_le (by unfold a;omega) log.le

theorem strict (t : ℕ) : Accepted (B t)=false ∧ passes (B t)=true := by
  obtain ⟨row,_⟩:=SeparateWalletWitness.row t
  have room:=large t
  have bp : 0<B t := (Nat.zero_le _).trans_lt room
  have positive9 (x : ℕ) (hx : 0<x) : 0<9*x-1 := by omega
  constructor
  · apply reject
    intro j hj
    have lim:=hj.trans (limit t)
    have f:=SeparateWalletWitness.floor t j lim
    refine ⟨f.trans (Nat.mul_le_mul_right _ (by decide +kernel : (2:ℕ)^111 ≤ budget)),
      ?_,SeparateWalletWitness.no_meeting t j lim⟩
    by_contra! small
    exact (Nat.not_le_of_lt room) (f.trans (Nat.mul_le_mul_left _ small))
  · apply Bool.or_eq_true_iff.mpr
    right
    apply Bool.and_eq_true_iff.mpr
    have fee : 1000*B t ≤ W (B t) := by
      calc
        _ = 1000*(244+288*(B t/288)) := congrArg (1000*·) row
        _ ≤ W (244+288*(B t/288)) := allowance224 _
        _ = W (B t) := congrArg W row.symm
    have eq : cost=budget := by decide +kernel
    obtain ⟨l,r⟩:=SeparateWalletWitness.purchases t
    have pos (x j : ℕ) (p : 0<x) : 0<shortcutStep^[j] x := by
      obtain ⟨i,hi⟩:=exists_collatzIterate_eq_shortcutIterate j x
      rw [←hi];exact iterate_collatzStep_pos p i
    exact ⟨(arm_iff _ _).mpr ⟨111, (by decide : 111≤768).trans (le_max_left _ _),pos _ _ bp,by rw [eq];exact l.trans fee⟩,
      (arm_iff _ _).mpr ⟨668, (by decide : 668≤768).trans (le_max_left _ _),pos _ _ (positive9 _ bp),by rw [eq];exact r.trans fee⟩⟩

theorem genuine_independent (t j : ℕ) (bound : j ≤ max 768 (B t).log2) :
    W (B t)<cost*shortcutStep^[j] (B t) ∨ W (B t)<cost*shortcutStep^[j] (9*B t-1) := by
  obtain ⟨row,_⟩:=SeparateWalletWitness.row t
  have bot : Bottom (B t) := Or.inl (by omega)
  have cap:=cap_rank 1 (B t) (by decide)
  rw [ThreeOriginalPrices.rank_bottom _ bot] at cap
  change W (B t)≤2097152000*B t at cap
  rcases SeparateWalletNoCommon.no_common t j (bound.trans (limit t)) with h|h
  · exact Or.inl (cap.trans_lt (by simpa only [show cost=budget by decide +kernel] using h))
  · exact Or.inr (cap.trans_lt (by simpa only [show cost=budget by decide +kernel] using h))

/-- The new criterion removes a cofinal family of actual old callbacks. -/
theorem cofinal_gain (N : ℕ) : ∃ k, N<244+288*k ∧ (56+72*k)%32=16 ∧
    ¬2^19 ∣ 56+72*k ∧ Accepted (244+288*k)=false ∧ passes (244+288*k)=true := by
  let t:=D+N
  have bigger:=Nat.lt_two_pow_self (n:=a t)
  have sum_le : D+N ≤ a t := (Nat.le_mul_of_pos_left t (by decide : 0<6)).trans (Nat.le_add_left _ _)
  have sum_lt : D+N < 2^(a t) := sum_le.trans_lt bigger
  have wide : N<B t := by
    unfold B
    exact Nat.lt_sub_iff_add_lt'.mpr sum_lt
  obtain ⟨eq,h⟩:=SeparateWalletWitness.row t
  have miss : ¬2^19 ∣ 56+72*(B t/288) := by
    intro d
    have zero:=Nat.mod_eq_zero_of_dvd ((by decide : (32:ℕ)∣2^19).trans d)
    exact (by decide : (16:ℕ)≠0) (h.symm.trans zero)
  refine ⟨B t/288,?_,h,miss,?_,?_⟩
  · rw [←eq];exact wide
  · rw [←eq];exact (strict t).1
  · rw [←eq];exact (strict t).2

/-- The mixed minus-twelve family still fails even the independent actual-price scan. -/
theorem still_open (N : ℕ) : ∃ k, N<244+288*k ∧ ¬2^19 ∣ 56+72*k ∧ passes (244+288*k)=false := by
  let b:=CommonRankMixedCentre.B N
  obtain ⟨k,eq,miss,info⟩:=CommonRankMixedCentre.previous_low N
  change b=244+288*k at eq
  have wide : N<b := by
    have h:=Nat.lt_two_pow_self (n:=CommonRankMixedCentre.a N)
    dsimp [b,CommonRankMixedCentre.B,CommonRankMixedCentre.a] at h ⊢
    omega
  refine ⟨k,eq ▸ wide,miss,?_⟩
  rw [←eq]
  apply Bool.eq_false_iff.mpr
  intro ok
  rcases Bool.or_eq_true_iff.mp ok with previous|pair
  · have fail : Accepted b=false := reject info
    rw [fail] at previous;contradiction
  obtain ⟨low,_⟩:=Bool.and_eq_true_iff.mp pair
  obtain ⟨j,hj,px,price⟩:=(arm_iff _ _).mp low
  obtain ⟨within,wall⟩:=EvenCoverParentDensity.mixed_helper_wall N j hj
  let x:=shortcutStep^[j] b
  have cut : W (10+288*x) < W b := by
    calc
      _ ≤ multiplier*(10+288*x) := EvenCoverActualParent.cap _
      _ < multiplier*(196609*x) := Nat.mul_lt_mul_of_pos_left within (by decide)
      _ = cost*x := (Nat.mul_assoc multiplier 196609 x).symm
      _ ≤ _ := price
  exact (Nat.not_lt_of_ge wall.le) cut

#print axioms strict
#print axioms genuine_independent
#print axioms cofinal_gain
#print axioms still_open
end CollatzConjecture.SeparateWalletStrict
