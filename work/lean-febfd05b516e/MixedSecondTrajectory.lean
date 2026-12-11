import Collatz.Community.Ledger.ExactGateReflection
import Collatz.Community.Ledger.MixedNamedEvenHelper

namespace CollatzConjecture.MixedSecondTrajectory
open Function
open MixedNamedEvenHelper (a B c)
open private minimum from Collatz.Community.Ledger.CommonRankNegativeCentre
open private upper_bound from Collatz.Community.Ledger.CommonRankIndependentWall
open private triple from Collatz.Community.Ledger.SeparateWalletWitness
open private blocks from Collatz.Community.Ledger.CommonRankMixedCentre
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

def m (t : ℕ) := 769+6*t
def d (t : ℕ) := 243*2^(m t)-1430

private theorem splitpow (t k : ℕ) (h : k≤ m t) :
    (2:ℕ)^(m t)=2^k*2^(m t-k) := by rw [←pow_add,Nat.add_sub_of_le h]

theorem named (t : ℕ) : d t=10+288*(shortcutStep^[9] (c t)) := by
  rw [MixedNamedEvenHelper.lower9]
  have f:=splitpow t 5 (by unfold m;omega)
  have eq : a t-6=m t-5 := by unfold a m;omega
  have p:=Nat.two_pow_pos (m t-5)
  rw [eq];unfold d;omega

theorem lower19 (t : ℕ) : shortcutStep^[19] (d t)=1594323*2^(m t-19)-17 := by
  let u:=(2:ℕ)^(m t-19)
  have p : 0<u := Nat.two_pow_pos _
  have f:=splitpow t 19 (by unfold m;omega)
  change 2^(m t)=524288*u at f
  have eq : d t=522858+2^19*(243*u-1) := by unfold d;omega
  rw [eq,shortcutIterate_add_pow,show shortcutStep^[19] 522858=6544 by decide +kernel,
    show shortcutSlope 19 522858=6561 by decide +kernel]
  change 6544+6561*(243*u-1)=1594323*u-17;omega

theorem upper24 (t : ℕ) : shortcutStep^[24] (9*d t-1)=14348907*2^(m t-24)-5 := by
  let u:=(2:ℕ)^(m t-24)
  have p : 0<u := Nat.two_pow_pos _
  have f:=splitpow t 24 (by unfold m;omega)
  change 2^(m t)=16777216*u at f
  have eq : 9*d t-1=16764345+2^24*(2187*u-1) := by unfold d;omega
  rw [eq,shortcutIterate_add_pow,show shortcutStep^[24] 16764345=6556 by decide +kernel,
    show shortcutSlope 24 16764345=6561 by decide +kernel]
  change 6556+6561*(2187*u-1)=14348907*u-5;omega

theorem lower_floor (t j : ℕ) (lim : j≤ m t+7) :
    d t≤183040*shortcutStep^[j] (d t) := by
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤ m t by unfold m;omega)
  have atprec (k : ℕ) (hk : k≤ m t) : d t≤1430*shortcutStep^[k] (d t) := by
    apply ExactGateReflection.bound (by decide)
    refine ⟨243*2^(m t-k),?_⟩
    rw [show d t+1430=243*2^(m t) by unfold d;omega,splitpow t k hk];ring
  by_cases early : j≤ m t
  · have:=atprec j early;omega
  let r:=j-m t
  have rem : r≤7 := by dsimp [r];omega
  have f:=minimum (shortcutStep^[m t] (d t)) r
  have eq : r+m t=j := by dsimp [r];omega
  rw [←iterate_add_apply,eq] at f
  have cap:=Nat.mul_le_mul_right (shortcutStep^[j] (d t)) (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) rem)
  have:=atprec (m t) le_rfl
  omega

private theorem low_at_m (t : ℕ) :
    shortcutStep^[m t] (d t)+1≤3^(23+7*((m t-19)/11)) := by
  let q:=(m t-19)/11
  let r:=(m t-19)%11
  have decomp : m t=r+(11*q+19) := by dsimp [q,r,m];omega
  have rem : r≤10 := by dsimp [r];omega
  let u:=1594323*2^r
  have up : 17≤u := by have:=Nat.two_pow_pos r;dsimp [u];omega
  have scale : 1594323*(2:ℕ)^(m t-19)=2^(11*q)*u := by
    rw [show m t-19=11*q+r by omega,pow_add];dsimp [u];ring
  let base:=shortcutStep^[11*q+19] (d t)
  have start : base=2187^q*u-17 := by change shortcutStep^[11*q+19] (d t)=_;rw [iterate_add_apply,lower19,scale,blocks q u up]
  have ub:=upper_bound base r
  have inst : shortcutStep^[r] base=shortcutStep^[m t] (d t) := by
    change shortcutStep^[r] (shortcutStep^[11*q+19] (d t))=_;rw [←iterate_add_apply,←decomp]
  rw [inst] at ub
  have pre : base+1≤2^r*(1594323*2187^q) := by
    rw [start];have pu:=Nat.pow_pos (by decide : 0<(2187:ℕ)) (n:=q)
    have hu : 2187^q*u=2^r*(1594323*2187^q) := by dsimp [u];ring
    rw [←hu];have hp:=Nat.mul_pos pu (show 0<u by omega);omega
  have bound:=ub.trans (Nat.mul_le_mul_left (3^r) pre)
  rw [show 3^r*(2^r*(1594323*2187^q))=2^r*(3^r*(1594323*2187^q)) by ring] at bound
  have cut:=Nat.le_of_mul_le_mul_left bound (Nat.two_pow_pos r)
  have rate:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) rem
  have scaled:=cut.trans (Nat.mul_le_mul_right (1594323*2187^q) rate)
  change shortcutStep^[m t] (d t)+1≤3^(23+7*q)
  rw [pow_add,pow_mul,show (3:ℕ)^7=2187 by decide]
  exact scaled.trans_eq (by ring)

private theorem high_at_m (t : ℕ) :
    shortcutStep^[m t] (9*d t-1)=3^(16+2*(248+2*t))-7 := by
  let k:=248+2*t
  have decomp : m t=1+(3*k+24) := by dsimp [k,m];omega
  have e : m t-24=3*k+1 := by omega
  have pre : shortcutStep^[3*k+24] (9*d t-1)=9^k*28697814-5 := by
    rw [iterate_add_apply,upper24,e,pow_add,
      show 14348907*(2^(3*k)*2^1)=2^(3*k)*28697814 by ring,triple k _ (by decide)]
  have p:=Nat.pow_pos (by decide : 0<(9:ℕ)) (n:=k)
  rw [decomp,iterate_add_apply,pre]
  have form : 9^k*28697814-5=1+2^1*(14348907*9^k-3) := by omega
  rw [form,shortcutIterate_add_pow,show shortcutStep^[1] 1=2 by decide,
    show shortcutSlope 1 1=3 by decide, pow_add (3:ℕ) 16, pow_mul (3:ℕ) 2,show (3:ℕ)^2=9 by decide]
  change 2+3*(14348907*9^k-3)=43046721*9^k-7;omega

theorem no_contact (t j : ℕ) (lim : j≤ m t+7) :
    shortcutStep^[j] (d t)≠shortcutStep^[j] (9*d t-1) := by
  let l:=shortcutStep^[m t] (d t)
  let u:=shortcutStep^[m t] (9*d t-1)
  have lo : l+1≤3^(23+7*((m t-19)/11)) := low_at_m t
  have hi : u=3^(16+2*(248+2*t))-7 := high_at_m t
  have ex : 7+(23+7*((m t-19)/11))+1≤16+2*(248+2*t) := by unfold m;omega
  have pw:=Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) ex
  let i:=23+7*((m t-19)/11)
  change 3^(7+i+1)≤3^(16+2*(248+2*t)) at pw
  rw [pow_succ,pow_add] at pw
  have scaled:=Nat.mul_le_mul_left (3^7) lo
  change 3^7*(l+1)≤3^7*3^i at scaled
  have h:=Nat.pow_pos (by decide : 0<(3:ℕ)) (n:=i)
  have room : 3^7*(l+1)<u := by omega
  have wall:=(upper_bound l 7).trans_lt (room.trans_le (minimum u 7))
  have ne : shortcutStep^[m t+7] (d t)≠shortcutStep^[m t+7] (9*d t-1) := by
    rw [Nat.add_comm (m t) 7,iterate_add_apply _ 7 (m t) (d t),iterate_add_apply _ 7 (m t) (9*d t-1)]
    change shortcutStep^[7] l≠shortcutStep^[7] u;omega
  intro eq;apply ne
  rw [show m t+7=(m t+7-j)+j by omega,iterate_add_apply _ (m t+7-j) j (d t),
    iterate_add_apply _ (m t+7-j) j (9*d t-1),eq]

theorem residual (t j : ℕ) (lim : j≤ max 768 (d t).log2) :
    2<shortcutStep^[j] (d t) ∧ d t<196609*shortcutStep^[j] (d t) ∧
    shortcutStep^[j] (d t)≠shortcutStep^[j] (9*d t-1) := by
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤ m t by unfold m;omega)
  have large : 500000<d t := by unfold d;omega
  have log : (d t).log2< m t+8 := by
    apply (Nat.log2_lt (by omega : d t≠0)).mpr
    rw [pow_add];unfold d;omega
  have jlim : j≤ m t+7 := by
    have h : 769≤ m t := by unfold m;omega
    omega
  have f:=lower_floor t j jlim
  exact ⟨by omega,by omega,no_contact t j jlim⟩

#print axioms named
#print axioms lower19
#print axioms upper24
#print axioms lower_floor
#print axioms no_contact
#print axioms residual
end CollatzConjecture.MixedSecondTrajectory
