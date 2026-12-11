import Collatz.Community.Ledger.MixedSecondPositivePurchase
import Collatz.Community.Ledger.EveryHeightThreeCut
import Collatz.Community.Ledger.HeightThreeNormalForm

/-!
# The second-gate purchase strictly removes a callback at the discounted rank

On the second mixed callback family `d = 243*2^m-1430` (`m = 769+6t`), the caller
`C = 6*2^m-524` is a row-224 caller (`C ≡ 244 mod 576`) with original price
`W C = 81000*C` and no discounted helper rank (`R C = W C`).  We show that `d` is a
genuine member of `ExactGateIndependentCriterion.frontier C`: it lies in the scaled
residual frontier by `EveryHeightThreeCut.old`, survives the three `298 mod 3456`
typed filters (its phase is `2026`), and lies below `196609*cap C` because the orbit of
`C` never falls below `6561*2^(m-16)-68` before the horizon `m+2`.  That orbit floor
comes from the signed orbit of `-524`, which reaches the negative cycle of `-17`
after sixteen steps with seven odd steps; each full turn of that cycle multiplies the
main term by `3^7/2^11 > 1`.

On the cofinal phase family of `MixedSecondCofinalPurchase`, the purchase
`MixedSecondCofinalPurchase.ofBudget` at rank `MixedThreeHelperRank.R` pays `d` from `C`,
so filtering the frontier by `MixedSecondGuardedCriterion.Buy W` removes `d` strictly.
The filtered menu keeps the whole `ExactGateIndependentCriterion.criterion`.
-/

namespace CollatzConjecture.SecondGateDiscountedRemoval
open Function Finset TriplingNineStackedThree
open MixedNamedEvenHelper (a B)
open MixedSecondTrajectory (m d)
open EvenCoverActualParent (W)
open MixedThreeHelperRank (R Discount Helpers Bundle)
open MixedThreeHelperTrajectory (c1 c2 c3)
open MixedSecondCofinalPurchase (Phase stride seed)
open MixedSecondGuardedCriterion (Buy index)
open IndependentParentFrontier (Q)
open ExactEvenGateCriterion (accepts)
open private Paid314 dom from Collatz.Community.Ledger.MixedHeightThreeRank

private theorem step_even {x : ℕ} (h : x%2=0) : shortcutStep x=x/2 := by
  simp only [shortcutStep,Nat.even_iff]; split <;> omega

private theorem step_odd {x : ℕ} (h : x%2=1) : shortcutStep x=(3*x+1)/2 := by
  simp only [shortcutStep,Nat.even_iff]; split <;> omega

private theorem half {x : ℕ} : x ≤ 2*shortcutStep x := by
  simp only [shortcutStep,Nat.even_iff]; split <;> omega

private theorem c17_0 (N : ℕ) (_ : 136 ≤ N) : shortcutStep^[0] (2^0*N-17)=1*N-17 := by simp

private theorem c17_1 (N : ℕ) (hN : 136 ≤ N) :
    shortcutStep^[1] (2^1*N-17)=3*N-25 := by
  rw [show (2:ℕ)^1*N=2^0*(2*N) by ring,iterate_succ_apply',c17_0 (2*N) (by omega),
    step_odd (x:=1*(2*N)-17) (by omega)]
  omega

private theorem c17_2 (N : ℕ) (hN : 136 ≤ N) :
    shortcutStep^[2] (2^2*N-17)=9*N-37 := by
  rw [show (2:ℕ)^2*N=2^1*(2*N) by ring,iterate_succ_apply',c17_1 (2*N) (by omega),
    step_odd (x:=3*(2*N)-25) (by omega)]
  omega

private theorem c17_3 (N : ℕ) (hN : 136 ≤ N) :
    shortcutStep^[3] (2^3*N-17)=27*N-55 := by
  rw [show (2:ℕ)^3*N=2^2*(2*N) by ring,iterate_succ_apply',c17_2 (2*N) (by omega),
    step_odd (x:=9*(2*N)-37) (by omega)]
  omega

private theorem c17_4 (N : ℕ) (hN : 136 ≤ N) :
    shortcutStep^[4] (2^4*N-17)=81*N-82 := by
  rw [show (2:ℕ)^4*N=2^3*(2*N) by ring,iterate_succ_apply',c17_3 (2*N) (by omega),
    step_odd (x:=27*(2*N)-55) (by omega)]
  omega

private theorem c17_5 (N : ℕ) (hN : 136 ≤ N) :
    shortcutStep^[5] (2^5*N-17)=81*N-41 := by
  rw [show (2:ℕ)^5*N=2^4*(2*N) by ring,iterate_succ_apply',c17_4 (2*N) (by omega),
    step_even (x:=81*(2*N)-82) (by omega)]
  omega

private theorem c17_6 (N : ℕ) (hN : 136 ≤ N) :
    shortcutStep^[6] (2^6*N-17)=243*N-61 := by
  rw [show (2:ℕ)^6*N=2^5*(2*N) by ring,iterate_succ_apply',c17_5 (2*N) (by omega),
    step_odd (x:=81*(2*N)-41) (by omega)]
  omega

private theorem c17_7 (N : ℕ) (hN : 136 ≤ N) :
    shortcutStep^[7] (2^7*N-17)=729*N-91 := by
  rw [show (2:ℕ)^7*N=2^6*(2*N) by ring,iterate_succ_apply',c17_6 (2*N) (by omega),
    step_odd (x:=243*(2*N)-61) (by omega)]
  omega

private theorem c17_8 (N : ℕ) (hN : 136 ≤ N) :
    shortcutStep^[8] (2^8*N-17)=2187*N-136 := by
  rw [show (2:ℕ)^8*N=2^7*(2*N) by ring,iterate_succ_apply',c17_7 (2*N) (by omega),
    step_odd (x:=729*(2*N)-91) (by omega)]
  omega

private theorem c17_9 (N : ℕ) (hN : 136 ≤ N) :
    shortcutStep^[9] (2^9*N-17)=2187*N-68 := by
  rw [show (2:ℕ)^9*N=2^8*(2*N) by ring,iterate_succ_apply',c17_8 (2*N) (by omega),
    step_even (x:=2187*(2*N)-136) (by omega)]
  omega

private theorem c17_10 (N : ℕ) (hN : 136 ≤ N) :
    shortcutStep^[10] (2^10*N-17)=2187*N-34 := by
  rw [show (2:ℕ)^10*N=2^9*(2*N) by ring,iterate_succ_apply',c17_9 (2*N) (by omega),
    step_even (x:=2187*(2*N)-68) (by omega)]
  omega

private theorem c17_11 (N : ℕ) (hN : 136 ≤ N) :
    shortcutStep^[11] (2^11*N-17)=2187*N-17 := by
  rw [show (2:ℕ)^11*N=2^10*(2*N) by ring,iterate_succ_apply',c17_10 (2*N) (by omega),
    step_even (x:=2187*(2*N)-34) (by omega)]
  omega

private theorem c524_0 (N : ℕ) (_ : 524 ≤ N) : shortcutStep^[0] (2^0*N-524)=1*N-524 := by simp

private theorem c524_1 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[1] (2^1*N-524)=1*N-262 := by
  rw [show (2:ℕ)^1*N=2^0*(2*N) by ring,iterate_succ_apply',c524_0 (2*N) (by omega),
    step_even (x:=1*(2*N)-524) (by omega)]
  omega

private theorem c524_2 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[2] (2^2*N-524)=1*N-131 := by
  rw [show (2:ℕ)^2*N=2^1*(2*N) by ring,iterate_succ_apply',c524_1 (2*N) (by omega),
    step_even (x:=1*(2*N)-262) (by omega)]
  omega

private theorem c524_3 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[3] (2^3*N-524)=3*N-196 := by
  rw [show (2:ℕ)^3*N=2^2*(2*N) by ring,iterate_succ_apply',c524_2 (2*N) (by omega),
    step_odd (x:=1*(2*N)-131) (by omega)]
  omega

private theorem c524_4 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[4] (2^4*N-524)=3*N-98 := by
  rw [show (2:ℕ)^4*N=2^3*(2*N) by ring,iterate_succ_apply',c524_3 (2*N) (by omega),
    step_even (x:=3*(2*N)-196) (by omega)]
  omega

private theorem c524_5 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[5] (2^5*N-524)=3*N-49 := by
  rw [show (2:ℕ)^5*N=2^4*(2*N) by ring,iterate_succ_apply',c524_4 (2*N) (by omega),
    step_even (x:=3*(2*N)-98) (by omega)]
  omega

private theorem c524_6 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[6] (2^6*N-524)=9*N-73 := by
  rw [show (2:ℕ)^6*N=2^5*(2*N) by ring,iterate_succ_apply',c524_5 (2*N) (by omega),
    step_odd (x:=3*(2*N)-49) (by omega)]
  omega

private theorem c524_7 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[7] (2^7*N-524)=27*N-109 := by
  rw [show (2:ℕ)^7*N=2^6*(2*N) by ring,iterate_succ_apply',c524_6 (2*N) (by omega),
    step_odd (x:=9*(2*N)-73) (by omega)]
  omega

private theorem c524_8 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[8] (2^8*N-524)=81*N-163 := by
  rw [show (2:ℕ)^8*N=2^7*(2*N) by ring,iterate_succ_apply',c524_7 (2*N) (by omega),
    step_odd (x:=27*(2*N)-109) (by omega)]
  omega

private theorem c524_9 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[9] (2^9*N-524)=243*N-244 := by
  rw [show (2:ℕ)^9*N=2^8*(2*N) by ring,iterate_succ_apply',c524_8 (2*N) (by omega),
    step_odd (x:=81*(2*N)-163) (by omega)]
  omega

private theorem c524_10 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[10] (2^10*N-524)=243*N-122 := by
  rw [show (2:ℕ)^10*N=2^9*(2*N) by ring,iterate_succ_apply',c524_9 (2*N) (by omega),
    step_even (x:=243*(2*N)-244) (by omega)]
  omega

private theorem c524_11 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[11] (2^11*N-524)=243*N-61 := by
  rw [show (2:ℕ)^11*N=2^10*(2*N) by ring,iterate_succ_apply',c524_10 (2*N) (by omega),
    step_even (x:=243*(2*N)-122) (by omega)]
  omega

private theorem c524_12 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[12] (2^12*N-524)=729*N-91 := by
  rw [show (2:ℕ)^12*N=2^11*(2*N) by ring,iterate_succ_apply',c524_11 (2*N) (by omega),
    step_odd (x:=243*(2*N)-61) (by omega)]
  omega

private theorem c524_13 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[13] (2^13*N-524)=2187*N-136 := by
  rw [show (2:ℕ)^13*N=2^12*(2*N) by ring,iterate_succ_apply',c524_12 (2*N) (by omega),
    step_odd (x:=729*(2*N)-91) (by omega)]
  omega

private theorem c524_14 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[14] (2^14*N-524)=2187*N-68 := by
  rw [show (2:ℕ)^14*N=2^13*(2*N) by ring,iterate_succ_apply',c524_13 (2*N) (by omega),
    step_even (x:=2187*(2*N)-136) (by omega)]
  omega

private theorem c524_15 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[15] (2^15*N-524)=2187*N-34 := by
  rw [show (2:ℕ)^15*N=2^14*(2*N) by ring,iterate_succ_apply',c524_14 (2*N) (by omega),
    step_even (x:=2187*(2*N)-68) (by omega)]
  omega

private theorem c524_16 (N : ℕ) (hN : 524 ≤ N) :
    shortcutStep^[16] (2^16*N-524)=2187*N-17 := by
  rw [show (2:ℕ)^16*N=2^15*(2*N) by ring,iterate_succ_apply',c524_15 (2*N) (by omega),
    step_even (x:=2187*(2*N)-34) (by omega)]
  omega


private theorem low17 (N i : ℕ) (hN : 136 ≤ N) (hi : i ≤ 11) :
    2^i*N-136 ≤ shortcutStep^[i] (2^i*N-17) := by
  interval_cases i <;>
    simp only [c17_0 N hN,c17_1 N hN,c17_2 N hN,c17_3 N hN,c17_4 N hN,c17_5 N hN,c17_6 N hN,
      c17_7 N hN,c17_8 N hN,c17_9 N hN,c17_10 N hN,c17_11 N hN] <;>
    (try simp only [Nat.reducePow]) <;> omega

/-- Along a start `2^L*K-17`, the shortcut orbit follows the negative cycle of `-17`
for `L` steps and never drops below `2^L*K-136`. -/
theorem cycle_tail (L : ℕ) : ∀ K j : ℕ, 136 ≤ K → j ≤ L →
    2^L*K-136 ≤ shortcutStep^[j] (2^L*K-17) := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro K j hK hj
  by_cases small : j ≤ 11
  · have split : (2:ℕ)^L*K=2^j*(2^(L-j)*K) := by
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hj]
    have big : K ≤ 2^(L-j)*K := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [split]
    exact low17 _ j (hK.trans big) small
  · have hL : 11 ≤ L := by omega
    have split : (2:ℕ)^L*K=2^11*(2^(L-11)*K) := by
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hL]
    have big : K ≤ 2^(L-11)*K := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have clock : j=(j-11)+11 := by omega
    rw [split,clock,iterate_add_apply,c17_11 _ (hK.trans big),
      show 2187*(2^(L-11)*K)=2^(L-11)*(2187*K) by ring]
    have step := ih (L-11) (by omega) (2187*K) (j-11) (by omega) (by omega)
    have grow : 2^11*(2^(L-11)*K) ≤ 2^(L-11)*(2187*K) := by
      have e : 2^(L-11)*(2187*K)=2187*(2^(L-11)*K) := by ring
      rw [e]; exact Nat.mul_le_mul_right _ (by norm_num)
    exact (Nat.sub_le_sub_right grow 136).trans step

def C (t : ℕ) := 6*2^(m t)-524

private theorem C_form (t : ℕ) : C t=2^16*(6*2^(m t-16))-524 := by
  unfold C
  rw [show (2:ℕ)^16*(6*2^(m t-16))=6*(2^16*2^(m t-16)) by ring,←pow_add,
    show 16+(m t-16)=m t by unfold m; omega]

private theorem prefix_floor (M j : ℕ) (hM : 524 ≤ M) (hj : j ≤ 16) :
    6561*M-68 ≤ shortcutStep^[j] (2^16*(6*M)-524) := by
  interval_cases j
  · rw [show (2:ℕ)^16*(6*M)=2^0*(393216*M) by ring,c524_0 (393216*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^1*(196608*M) by ring,c524_1 (196608*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^2*(98304*M) by ring,c524_2 (98304*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^3*(49152*M) by ring,c524_3 (49152*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^4*(24576*M) by ring,c524_4 (24576*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^5*(12288*M) by ring,c524_5 (12288*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^6*(6144*M) by ring,c524_6 (6144*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^7*(3072*M) by ring,c524_7 (3072*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^8*(1536*M) by ring,c524_8 (1536*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^9*(768*M) by ring,c524_9 (768*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^10*(384*M) by ring,c524_10 (384*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^11*(192*M) by ring,c524_11 (192*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^12*(96*M) by ring,c524_12 (96*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^13*(48*M) by ring,c524_13 (48*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^14*(24*M) by ring,c524_14 (24*M) (by omega)]; omega
  · rw [show (2:ℕ)^16*(6*M)=2^15*(12*M) by ring,c524_15 (12*M) (by omega)]; omega
  · rw [c524_16 (6*M) (by omega)]; omega

/-- The orbit floor of the caller up to clock `m+2`. -/
theorem orbit_floor (t j : ℕ) (hj : j ≤ m t+2) :
    6561*2^(m t-16)-68 ≤ shortcutStep^[j] (C t) := by
  have hm : 769 ≤ m t := by unfold m; omega
  have hM : 524 ≤ 2^(m t-16) :=
    (by decide : 524 ≤ 2^10).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [C_form]
  generalize hMd : 2^(m t-16)=M at hM ⊢
  have pow : (2:ℕ)^(m t-15)=2*M := by
    rw [←hMd,show m t-15=(m t-16)+1 by omega,pow_succ]; ring
  by_cases early : j ≤ 16
  · exact prefix_floor M j hM early
  have mid (i : ℕ) (hi : 16 ≤ i) (hi' : i ≤ m t+1) :
      13122*M-136 ≤ shortcutStep^[i] (2^16*(6*M)-524) := by
    have clock : i=(i-16)+16 := by omega
    rw [clock,iterate_add_apply,c524_16 (6*M) (by omega),
      show 2187*(6*M)=2^(m t-15)*6561 by rw [pow]; ring]
    have h := cycle_tail (m t-15) 6561 (i-16) (by decide) (by omega)
    rw [pow] at h ⊢
    omega
  by_cases last : j ≤ m t+1
  · have h := mid j (by omega) last
    omega
  · have e : j=(m t+1)+1 := by omega
    have h := mid (m t+1) (by omega) le_rfl
    rw [e,iterate_succ_apply']
    have hh := half (x:=shortcutStep^[m t+1] (2^16*(6*M)-524))
    omega

theorem horizon_le (t : ℕ) : IndependentParentEndpoints.horizon (C t) ≤ m t+2 := by
  have hm : 769 ≤ m t := by unfold m; omega
  have p : 65536 ≤ 2^(m t) :=
    (by norm_num : (65536:ℕ) ≤ 2^16).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have e3 : (2:ℕ)^(m t+3)=8*2^(m t) := by rw [pow_add]; ring
  have high : C t<2^(m t+3) := by
    unfold C; rw [e3]; omega
  have pos : 0<C t := by unfold C; omega
  have lg := (Nat.log2_lt pos.ne').mpr high
  unfold IndependentParentEndpoints.horizon
  exact max_le (by omega) (by omega)

theorem cap_floor (t : ℕ) : 6561*2^(m t-16)-68 ≤ IndependentParentEndpoints.cap (C t) := by
  obtain ⟨j,hj,e⟩ := IndependentParentEndpoints.attains (C t) (IndependentParentEndpoints.horizon (C t))
  have h := orbit_floor t j (hj.trans (horizon_le t))
  rw [e] at h
  exact h.trans (le_max_left _ _)

private theorem m_ge (t : ℕ) : 769 ≤ m t := by unfold m; omega

private theorem big_pow (t : ℕ) : 65536 ≤ 2^(m t) :=
  (by norm_num : (65536:ℕ) ≤ 2^16).trans (Nat.pow_le_pow_right (by decide) (by have := m_ge t; omega))

private theorem pow_mod (t : ℕ) : (2:ℕ)^(m t)%576=128 := by
  have e : (2:ℕ)^(m t)=128*64^(127+t) := by
    rw [show (64:ℕ)=2^6 by norm_num,←pow_mul,show (128:ℕ)=2^7 by norm_num,←pow_add]
    congr 1; unfold m; omega
  have h : (64:ℕ)^(127+t)%9=1 := by
    rw [Nat.pow_mod]; norm_num
  rw [e]; omega

/-- The caller is a row-224 caller: `C ≡ 244 mod 576`. -/
theorem C_mod (t : ℕ) : C t%576=244 := by
  have h := pow_mod t
  have p := big_pow t
  unfold C; omega

theorem C_source (t : ℕ) : C t=HeightThreeNormalForm.source (C t/576) := by
  have := C_mod t
  unfold HeightThreeNormalForm.source; omega

theorem C_price (t : ℕ) : W (C t)=81000*C t := by
  simpa only [←C_source t] using HeightThreeNormalForm.price (C t/576)

theorem C_bottom (t : ℕ) : Bottom (C t) := by
  have h := C_source t
  unfold HeightThreeNormalForm.source at h
  exact Or.inl (by omega)

private theorem four {e X : ℕ} (h : 2 ≤ e) : 2^e*X=4*(2^(e-2)*X) := by
  rw [←mul_assoc,show (4:ℕ)=2^2 by norm_num,←pow_add,Nat.add_sub_of_le h]

/-- No three-helper discount sits at the caller (`C ≡ 0 mod 4`, `C+206 ≡ 2 mod 4`). -/
theorem not_helpers (t : ℕ) : ¬Helpers (C t) := by
  have hc := C_mod t
  rintro ⟨s,i,-,h|h|h⟩
  · change C t=2^(11*MixedBundleHeight.grade s+11)*(3^2*(1+9*i))-53 at h
    rw [four (e:=11*MixedBundleHeight.grade s+11) (by omega)] at h
    omega
  · have g := (dom s i).1
    change C t=2^(11*MixedBundleHeight.grade s)*(3^9*(1+9*i))-53 at h
    rw [four (e:=11*MixedBundleHeight.grade s) (by omega)] at h
    omega
  · change C t=2^(11*MixedBundleHeight.grade s+7)*(3^4*(1+9*i))-206 at h
    rw [four (e:=11*MixedBundleHeight.grade s+7) (by omega)] at h
    omega

theorem not_discount (t : ℕ) : ¬Discount (C t) := fun h => not_helpers t h.1

theorem R_eq (t : ℕ) : R (C t)=W (C t) := MixedThreeHelperRank.unchanged (not_discount t)

/-- The second physical gate is a genuine member of the newest independently
minimized typed frontier at the caller `C`. -/
theorem member (t : ℕ) : d t∈ExactGateIndependentCriterion.frontier (C t) := by
  have hm := m_ge t
  have p := big_pow t
  have bot := C_bottom t
  have cap := cap_floor t
  have M16 : (2:ℕ)^(m t)=65536*2^(m t-16) := by
    rw [show (65536:ℕ)=2^16 by norm_num,←pow_add]; congr 1; omega
  have below : d t<196609*IndependentParentEndpoints.cap (C t) := by
    have hM : 1 ≤ 2^(m t-16) := Nat.one_le_two_pow
    unfold MixedSecondTrajectory.d
    rw [M16]
    omega
  have top : d t<196609*ScaledOuterTrajectories.top (C t) :=
    below.trans_le (Nat.mul_le_mul_left _ (IndependentParentFrontier.cap_le_top bot))
  have fee : W (C t)≤ExactEvenGatePrice.rate*d t := by
    rw [C_price]
    have lt : C t ≤ d t := by unfold C MixedSecondTrajectory.d; omega
    exact (Nat.mul_le_mul_left _ lt).trans (Nat.mul_le_mul_right _ (by decide +kernel))
  have old := EveryHeightThreeCut.old (b:=C t) (p:=m t) hm
    (show W (C t)≤ExactEvenGatePrice.rate*AllDyadicPhysicalGates.gate (m t) from fee)
    (show AllDyadicPhysicalGates.gate (m t)<196609*ScaledOuterTrajectories.top (C t) from top)
  have ph := MixedSecondPhysical.phase t
  have e1 : d t∈EightGateOuterPurchase.frontier (C t) :=
    mem_filter.mpr ⟨old,fun h => absurd (ph.symm.trans h.1) (by decide)⟩
  have e2 : d t∈DeepTypedPurchase.frontier (C t) :=
    mem_filter.mpr ⟨e1,fun h => absurd (ph.symm.trans h.1) (by decide)⟩
  have e3 : d t∈ThirdTypedPurchase.frontier (C t) :=
    mem_filter.mpr ⟨e2,fun h => absurd (ph.symm.trans h.1) (by decide)⟩
  exact mem_filter.mpr ⟨e3,below⟩

theorem B_le (t : ℕ) : B t ≤ C t := by
  have p := big_pow t
  have e : a t=m t+1 := by unfold a m; omega
  unfold B C; rw [e,pow_succ]; omega

/-- On the cofinal phase family, `d` is paid from `C` at the discounted rank `R`. -/
theorem purchase {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith R P (C (seed+stride*k))) :
    Q P (d (seed+stride*k)) := by
  have purse : W (B (seed+stride*k)) ≤ R (C (seed+stride*k)) := by
    rw [R_eq,C_price,MixedPhysicalMember.price]
    exact Nat.mul_le_mul_left _ (B_le _)
  exact MixedSecondCofinalPurchase.ofBudget MixedThreeHelperRank.domination inv
    (MixedSecondCofinalPurchase.phase k) purse below

/-- The newest frontier after paying the second physical gate. -/
abbrev menu := MixedSecondGuardedCriterion.filter W ExactGateIndependentCriterion.frontier

/-- Strict cofinal menu removal: on every phase caller the callback `d` leaves. -/
theorem strict (k : ℕ) :
    menu (C (seed+stride*k)) ⊂ ExactGateIndependentCriterion.frontier (C (seed+stride*k)) := by
  let t := seed+stride*k
  apply (Finset.ssubset_iff_of_subset ((MixedSecondGuardedCriterion.refines _).1 _)).mpr
  refine ⟨d t,member t,?_⟩
  have covered : Buy W (C t) (d t) := by
    unfold Buy
    rw [MixedSecondGuardedCriterion.index_d]
    refine ⟨rfl,MixedSecondCofinalPurchase.phase k,?_⟩
    rw [C_price,MixedPhysicalMember.price]
    exact Nat.mul_le_mul_left _ (B_le t)
  intro mem
  exact (mem_filter.mp mem).2 covered

def Obligation (P : ℕ→Prop) (b : ℕ) : Prop :=
  (Discount b → Q P b) ∧ (¬Discount b → ∀ n∈menu b, Q P n)

theorem obligation_iff {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (below : TriplingAgreementBelowWith R P b) :
    Obligation P b ↔ ExactGateIndependentCriterion.Obligation P b := by
  constructor
  · rintro ⟨hd,hn⟩
    refine ⟨hd,fun nd n mem => ?_⟩
    by_cases buy : Buy W b n
    · exact MixedSecondGuardedCriterion.paid (fun _ => le_rfl) inv
        (MixedThreeHelperRank.below_at_unchanged nd below) buy
    · exact hn nd n (mem_filter.mpr ⟨mem,buy⟩)
  · rintro ⟨hd,hn⟩
    exact ⟨hd,fun nd n mem => hn nd n ((MixedSecondGuardedCriterion.refines _).1 b mem)⟩

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) →
    ¬HeightThreeTernaryTrade.Bought (244+288*k) → ¬Bundle (244+288*k) →
    TriplingAgreementBelowWith R P (244+288*k) → Obligation P (244+288*k)) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith R P (91+144*i) → Obligation P (91+144*i)) ∧
  (∀ h, ¬Paid314 h → ¬accepts (82+288*h) →
    TriplingAgreementBelowWith R P (82+288*h) → Obligation P (82+288*h))

theorem remaining_iff {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Remaining P ↔ ExactGateIndependentCriterion.Remaining P := by
  constructor
  · rintro ⟨p1,p2,p3⟩
    exact ⟨fun k h1 h2 h3 h4 bl => (obligation_iff inv bl).mp (p1 k h1 h2 h3 h4 bl),
      fun i h1 h2 bl => (obligation_iff inv bl).mp (p2 i h1 h2 bl),
      fun j h1 h2 bl => (obligation_iff inv bl).mp (p3 j h1 h2 bl)⟩
  · rintro ⟨p1,p2,p3⟩
    exact ⟨fun k h1 h2 h3 h4 bl => (obligation_iff inv bl).mpr (p1 k h1 h2 h3 h4 bl),
      fun i h1 h2 bl => (obligation_iff inv bl).mpr (p2 i h1 h2 bl),
      fun j h1 h2 bl => (obligation_iff inv bl).mpr (p3 j h1 h2 bl)⟩

/-- All previous coverage is kept: the filtered menu gives the same criterion. -/
theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P :=
  (ExactGateIndependentCriterion.criterion inv).trans (remaining_iff inv).symm

#print axioms cycle_tail
#print axioms orbit_floor
#print axioms cap_floor
#print axioms member
#print axioms purchase
#print axioms strict
#print axioms criterion
end CollatzConjecture.SecondGateDiscountedRemoval
