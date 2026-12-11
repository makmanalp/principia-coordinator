import Collatz.Community.Ledger.HeightThreeTernaryTrade
import Collatz.Community.Ledger.HeightThreeSurvivors
import Collatz.Community.Ledger.ExactGateReflection
import Collatz.Community.Ledger.MixedBundleTrajectory

namespace CollatzConjecture.MixedThreeHelperTrajectory
open Function
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre
open private blocks from Collatz.Community.Ledger.CommonRankMixedCentre

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def c1 (k v : ℕ) := 2^(11*k+11)*(3^2*v)-53
def c2 (k v : ℕ) := 2^(11*k)*(3^9*v)-53
def c3 (k v : ℕ) := 2^(11*k+7)*(3^4*v)-206

def L (k v : ℕ) := 3^(11*k+5)*v-1
def S (k v : ℕ) := 3^(7*k+9)*v-55
def M (k v : ℕ) := 3^(11*k+1)*v-1
def U (k v : ℕ) := 3^(7*k+6)*v-17

private theorem split_mul (p z : ℕ) (pos : 0 < z) :
    p*z=p+p*(z-1) := by
  calc
    _ = p*(1+(z-1)) := congrArg (p*·) (by omega)
    _ = _ := by ring

private theorem affineHead {j c p m z : ℕ} (pos : 0 < z)
    (size : c ≤ 2^j) (fit : m ≤ p)
    (at_rep : shortcutStep^[j] (2^j-c)=p-m)
    (slope : shortcutSlope j (2^j-c)=p) :
    shortcutStep^[j] (2^j*z-c)=p*z-m := by
  have shape : 2^j*z-c=(2^j-c)+2^j*(z-1) := by
    have h:=split_mul (2^j) z pos
    omega
  rw [shape,shortcutIterate_add_pow,at_rep,slope]
  have h:=split_mul p z pos
  omega

private theorem low {j c p n z : ℕ} (pos : 0 < z)
    (size : c ≤ 2^j) (pp : 0 < p)
    (at_rep : shortcutStep^[j] (2^j-c)=p-1)
    (slope : shortcutSlope j (2^j-c)=p) :
    shortcutStep^[n+j] (2^(n+j)*z-c)=3^n*(p*z)-1 := by
  have zpos : 0 < 2^n*z := by positivity
  have head := affineHead (m:=1) zpos size (by omega) at_rep slope
  have shape : 2^(n+j)*z=2^j*(2^n*z) := by rw [pow_add];ring
  rw [shape,iterate_add_apply,head,show p*(2^n*z)=2^n*(p*z) by ring,
    run _ _ (by positivity)]

private theorem upperEnter {j c p : ℕ} (hc : 9*c+1 ≤ 2^j)
    (at_rep : shortcutStep^[j] (2^j-(9*c+1))=p-17)
    (slope : shortcutSlope j (2^j-(9*c+1))=p) (fits : 17 ≤ p)
    (k z : ℕ) (zp : 0 < z) :
    shortcutStep^[11*k+j] (9*(2^(11*k+j)*z-c)-1)=2187^k*(p*9*z)-17 := by
  let x := 2^(11*k)*z
  have xp : 0 < x := by dsimp [x];positivity
  have size := hc.trans (Nat.le_mul_of_pos_right (2^j) xp)
  have shape : 2^(11*k+j)*z=2^j*x := by rw [pow_add];unfold x;ring
  have input : 9*(2^(11*k+j)*z-c)-1=2^j*(9*x)-(9*c+1) := by
    rw [shape]
    have equ : 2^j*(9*x)=9*(2^j*x) := by ring
    rw [equ]
    omega
  rw [input,iterate_add_apply,affineHead (m:=17) (by omega : 0 < 9*x) hc fits at_rep slope]
  have coeff : p*(9*x)=2^(11*k)*(p*9*z) := by unfold x;ring
  have width : 17 ≤ p*9*z := fits.trans
    ((Nat.le_mul_of_pos_right p (by decide : 0 < (9:ℕ))).trans
      (Nat.le_mul_of_pos_right (p*9) zp))
  rw [coeff,blocks k (p*9*z) width]

private theorem phase55 (x : ℕ) (large : 3 ≤ x) :
    shortcutStep^[3] (8*x-17)=27*x-55 := by
  have form : 8*x-17=7+2^3*(x-3) := by change 8*x-17=7+8*(x-3);omega
  rw [form,shortcutIterate_add_pow,
    show shortcutStep^[3] 7=26 by decide,
    show shortcutSlope 3 7=27 by decide]
  omega

private theorem lower53 (n z : ℕ) (pos : 0 < z) :
    shortcutStep^[n+12] (2^(n+12)*z-53)=3^(n+4)*z-1 := calc
  _ = 3^n*(81*z)-1 := low (j:=12) (c:=53) (p:=81) (n:=n) pos
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  _ = _ := by rw [pow_add, Nat.mul_assoc,show (3:ℕ)^4=81 by decide]

private theorem lower206 (n z : ℕ) (pos : 0 < z) :
    shortcutStep^[n+14] (2^(n+14)*z-206)=3^(n+4)*z-1 := calc
  _ = 3^n*(81*z)-1 := low (j:=14) (c:=206) (p:=81) (n:=n) pos
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  _ = _ := by rw [pow_add, Nat.mul_assoc,show (3:ℕ)^4=81 by decide]

private theorem upper53 (m z : ℕ) (pos : 0 < z) :
    shortcutStep^[11*m+22] (9*(2^(11*m+22)*z-53)-1)=3^(7*m+14)*z-55 := by
  have tail := upperEnter (j:=19) (c:=53) (p:=3^9) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) m (8*z) (by positivity)
  have fact : 2^(11*m+22)*z=2^(11*m+19)*(8*z) := by
    rw [show 11*m+22=11*m+19+3 by omega,pow_add];ring
  let x := 2187^m*(3^9*9*z)
  have xp : 3 ≤ x := by
    have q : 0 < 2187^m*z := by positivity
    have value : x=177147*(2187^m*z) := by dsimp [x];ring
    omega
  have hcoeff : 2187^m*(3^9*9*(8*z))=8*x := by dsimp [x];ring
  have head : shortcutStep^[11*m+19] (9*(2^(11*m+22)*z-53)-1)=8*x-17 := by
    rw [fact,tail,hcoeff]
  let input := 9*(2^(11*m+22)*z-53)-1
  change shortcutStep^[11*m+22] input=_
  rw [show 11*m+22=3+(11*m+19) by omega,iterate_add_apply]
  rw [show shortcutStep^[11*m+19] input=8*x-17 from head,phase55 x xp]
  apply congrArg (fun p : ℕ => p-55)
  unfold x
  rw [pow_add,pow_mul]
  ring

private theorem upper206 (m z : ℕ) (pos : 0 < z) :
    shortcutStep^[11*m+40] (9*(2^(11*m+40)*z-206)-1)=3^(7*m+23)*z-17 := calc
  _ = 2187^m*(3^21*9*z)-17 := upperEnter (j:=40) (c:=206) (p:=3^21) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) m z pos
  _ = _ := by rw [pow_add,pow_mul];congr 1;ring

theorem snapshots (k v : ℕ) (grade : 3 ≤ k) (pos : 0 < v) :
    (shortcutStep^[11*k+11] (c1 k v)=L k v ∧
      shortcutStep^[11*k+11] (9*c1 k v-1)=S k v) ∧
    (shortcutStep^[11*k] (c2 k v)=M k v ∧
      shortcutStep^[11*k] (9*c2 k v-1)=S k v) ∧
    (shortcutStep^[11*k+7] (c3 k v)=M k v ∧
      shortcutStep^[11*k+7] (9*c3 k v-1)=U k v) := by
  have h1 := lower53 (11*k-1) (3^2*v) (by positivity)
  have h2 := lower53 (11*k-12) (3^9*v) (by positivity)
  have h3 := lower206 (11*k-7) (3^4*v) (by positivity)
  have g1 := upper53 (k-1) (3^2*v) (by positivity)
  have g2 := upper53 (k-2) (3^9*v) (by positivity)
  have g3 := upper206 (k-3) (3^4*v) (by positivity)
  simp only [show 11*k-1+12=11*k+11 by omega,show 11*k-12+12=11*k by omega,
    show 11*k-7+14=11*k+7 by omega,show 11*(k-1)+22=11*k+11 by omega,
    show 11*(k-2)+22=11*k by omega,show 11*(k-3)+40=11*k+7 by omega] at h1 h2 h3 g1 g2 g3
  have join (n r v : ℕ) : 3^n*(3^r*v)=3^(n+r)*v := by rw [pow_add];ring
  rw [join,show 11*k-1+4+2=11*k+5 by omega] at h1
  rw [join,show 11*k-12+4+9=11*k+1 by omega] at h2
  rw [join,show 11*k-7+4+4=11*k+1 by omega] at h3
  rw [join,show 7*(k-1)+14+2=7*k+9 by omega] at g1
  rw [join,show 7*(k-2)+14+9=7*k+9 by omega] at g2
  rw [join,show 7*(k-3)+23+4=7*k+6 by omega] at g3
  simpa only [c1,c2,c3,L,S,M,U,Nat.mul_assoc] using
    (And.intro (And.intro h1 g1) (And.intro (And.intro h2 g2) (And.intro h3 g3)))

#print axioms snapshots
end CollatzConjecture.MixedThreeHelperTrajectory


namespace CollatzConjecture.MixedThreeHelperRank
open Function TriplingNineStackedThree MixedThreeHelperTrajectory
open MixedBundleHeight (parent limitV)
open EvenCoverActualParent (W cost multiplier)
open EvenCoverParentDensity (Accepted Ready)
open SeparateWalletCriterion (passes)
open HeightThreeTernaryTrade (Bought)
open private minimum from Collatz.Community.Ledger.CommonRankNegativeCentre

set_option maxRecDepth 17000
set_option maxHeartbeats 2000000

def Bundle (b : ℕ) : Prop := ∃ t i, 1+9*i ≤ limitV t ∧ parent t i=b

def Helpers (c : ℕ) : Prop :=
  ∃ t i, 1+9*i ≤ limitV t ∧
    (c=c1 (MixedBundleHeight.grade t) (1+9*i) ∨ c=c2 (MixedBundleHeight.grade t) (1+9*i) ∨ c=c3 (MixedBundleHeight.grade t) (1+9*i))

def Discount (c : ℕ) : Prop := Helpers c ∧ passes c=false

noncomputable def R (c : ℕ) : ℕ :=
  @ite _ (Discount c) (Classical.propDecidable _) (min (W c) (2000*c)) (W c)

private theorem dom (t i : ℕ) : 73 ≤ MixedBundleHeight.grade t ∧ 0 < 1+9*i := by
  unfold MixedBundleHeight.grade
  omega

private theorem shapes (k v : ℕ) :
    MixedBundleTrajectory.B k v=512*(2^(11*k)*v)-12 ∧
    c1 k v=18432*(2^(11*k)*v)-53 ∧
    c2 k v=19683*(2^(11*k)*v)-53 ∧
    c3 k v=10368*(2^(11*k)*v)-206 := by
  unfold MixedBundleTrajectory.B MixedBundleTrajectory.a c1 c2 c3
  refine ⟨?_,?_,?_,?_⟩
  · rw [pow_add]; norm_num; congr 1; ring
  · rw [pow_add (2:ℕ) (11*k) 11]; norm_num; congr 1; ring
  · norm_num; congr 1; ring
  · rw [pow_add (2:ℕ) (11*k) 7]; norm_num; congr 1; ring

private theorem helper_row (k v : ℕ) (g : 73 ≤ k) (p : 0 < v) :
    c1 k v%2304=2251 ∧ c2 k v%2304=2251 ∧ c3 k v%2304=2098 := by
  have ar : 11*k=8+(11*k-8) := by omega
  have h : 2^(11*k)*v=256*(2^(11*k-8)*v) := by
    nth_rw 1 [ar]
    rw [pow_add]
    norm_num
    ring
  have p0 : 0 < 2^(11*k-8)*v := by positivity
  obtain ⟨_,x,y,z⟩ := shapes k v
  rw [h] at x y z
  omega

private theorem helper_size (k v : ℕ) (g : 73 ≤ k) (p : 0 < v) :
    let b := MixedBundleTrajectory.B k v
    (1000 < c1 k v ∧ c1 k v ≤ 39*(b+12)) ∧
    (1000 < c2 k v ∧ c2 k v ≤ 39*(b+12)) ∧
    (1000 < c3 k v ∧ c3 k v ≤ 39*(b+12)) := by
  have ar : 2 ≤ 11*k := by omega
  have xp := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ar).trans
    (Nat.le_mul_of_pos_right (2^(11*k)) p)
  obtain ⟨b,l,m,u⟩:=shapes k v
  dsimp
  omega

private theorem reflected {d v z c j : ℕ} (shape : c=2^d*v-z) (cp : 0 < c)
    (zp : 0 < z) (small : z ≤ 206) (time : j ≤ d) :
    c ≤ 206*shortcutStep^[j] c := by
  have div : (2:ℕ)^d ∣ c+z := ⟨v,by omega⟩
  have lo:=ExactGateReflection.bound zp ((Nat.pow_dvd_pow 2 time).trans div)
  exact lo.trans (Nat.mul_le_mul_right _ small)

private theorem retained_floor {x k v d j : ℕ} (g : 73 ≤ k) (p : 0 < v)
    (limv : v ≤ 2^(4*k-2)) (xp : 0 < x) (size : x ≤ 2^(11*k+15)*v)
    (dlim : 11*k ≤ d) (rise : 3^(11*k+1)*v-1 ≤ shortcutStep^[d] x)
    (first : ∀ r ≤ d, x ≤ 206*shortcutStep^[r] x)
    (scan : j ≤ max 768 x.log2) :
    x ≤ 206*shortcutStep^[j] x := by
  by_cases e : j ≤ d
  · exact first j e
  have box : x ≤ 2^(15*k+13) := calc
    _ ≤ 2^(11*k+15)*v := size
    _ ≤ 2^(11*k+15)*2^(4*k-2) := Nat.mul_le_mul_left _ limv
    _ = _ := by rw [←pow_add,show 11*k+15+(4*k-2)=15*k+13 by omega]
  have just : x < 2^(15*k+13+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos (15*k+13)
    omega
  have log := (Nat.log2_lt xp.ne').mpr just
  have endj : j ≤ 15*k+13 := scan.trans (max_le (by omega) (by omega))
  let r := j-d
  have jr : j=r+d := by dsimp [r];omega
  have pw : (2:ℕ)^(r+(11*k+15)) ≤ 2^(17*k) := by
    apply Nat.pow_le_pow_right (by decide)
    dsimp [r];omega
  have rate:=Nat.pow_le_pow_left (by decide : (2:ℕ)^17 ≤ 3^11) k
  rw [←pow_mul,←pow_mul] at rate
  have large : 0 < 3^(11*k)*v := by positivity
  have tail : 2^r*x ≤ shortcutStep^[d] x := calc
    _ ≤ 2^r*(2^(11*k+15)*v) := Nat.mul_le_mul_left _ size
    _ = 2^(r+(11*k+15))*v := by rw [pow_add];ring
    _ ≤ 3^(11*k)*v := Nat.mul_le_mul_right v (pw.trans rate)
    _ ≤ 3^(11*k+1)*v-1 := by
      rw [pow_succ]
      have h : 3^(11*k)*3*v=3*(3^(11*k)*v) := by ring
      rw [h]
      omega
    _ ≤ _ := rise
  rw [jr,iterate_add_apply]
  exact (Nat.le_of_mul_le_mul_left (tail.trans (minimum _ r)) (Nat.two_pow_pos r)).trans
    (Nat.le_mul_of_pos_left _ (by decide))

private theorem floors (k v j : ℕ) (g : 73 ≤ k) (p : 0 < v) (limv : v ≤ 2^(4*k-2)) :
    (j ≤ max 768 (c1 k v).log2 → c1 k v ≤ 206*shortcutStep^[j] (c1 k v)) ∧
    (j ≤ max 768 (c2 k v).log2 → c2 k v ≤ 206*shortcutStep^[j] (c2 k v)) ∧
    (j ≤ max 768 (c3 k v).log2 → c3 k v ≤ 206*shortcutStep^[j] (c3 k v)) := by
  obtain ⟨h1,h2,h3⟩:=snapshots k v (by omega) p
  obtain ⟨s1,s2,s3⟩:=helper_size k v g p
  have wp : 0 < 2^(11*k)*v := by positivity
  obtain ⟨b,_,_,_⟩ := shapes k v
  have room : 39*(MixedBundleTrajectory.B k v+12) ≤ 2^(11*k+15)*v := by
    rw [b,pow_add]
    norm_num
    have h : 2^(11*k)*32768*v=32768*(2^(11*k)*v) := by ring
    rw [h]
    omega
  have up : M k v ≤ L k v := by
    unfold M L
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right v
      (Nat.pow_le_pow_right (by decide) (by omega : 11*k+1 ≤ 11*k+5))) 1
  refine ⟨retained_floor (d:=11*k+11) g p limv (by omega) (s1.2.trans room) (by omega)
      (by rw [h1.1]; exact up) ?_,
    retained_floor (d:=11*k) g p limv (by omega) (s2.2.trans room) le_rfl
      (by rw [h2.1]; rfl) ?_,
    retained_floor (d:=11*k+7) g p limv (by omega) (s3.2.trans room) (by omega)
      (by rw [h3.1]; rfl) ?_⟩
  · intro r hr
    exact reflected (by rfl : c1 k v=2^(11*k+11)*(3^2*v)-53) (by omega)
      (by decide) (by decide) hr
  · intro r hr
    exact reflected (by rfl : c2 k v=2^(11*k)*(3^9*v)-53) (by omega)
      (by decide) (by decide) hr
  · intro r hr
    exact reflected (by rfl : c3 k v=2^(11*k+7)*(3^4*v)-206) (by omega)
      (by decide) (by decide) hr

private def Paid314 (h : ℕ) : Prop :=
  (2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
    (∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)

private theorem helper_open {c : ℕ} (pick : Helpers c) :
    (∃ i, c=91+144*i ∧ ¬2^23 ∣ 272+432*i) ∨
    (∃ h, c=82+288*h ∧ ¬Paid314 h) := by
  obtain ⟨t,i,_,pick⟩:=pick
  let k:=MixedBundleHeight.grade t
  let v:=1+9*i
  obtain ⟨g,p⟩:=dom t i
  obtain ⟨a,b,d⟩:=helper_row k v g p
  change c=c1 k v ∨ c=c2 k v ∨ c=c3 k v at pick
  have row303 (h : c%2304=2251) :
      ∃ i, c=91+144*i ∧ ¬2^23 ∣ 272+432*i := by
    refine ⟨c/144,by omega,?_⟩
    intro bad
    obtain ⟨q,hq⟩ := (by norm_num : (64:ℕ)∣2^23).trans bad
    omega
  rcases pick with h|h|r
  · exact Or.inl (row303 (by simpa only [h] using a))
  · exact Or.inl (row303 (by simpa only [h] using b))
  · have val : c%2304=2098 := by simpa only [r] using d
    clear a b d r
    refine Or.inr ⟨c/288,by omega,?_⟩
    rintro (bad|bad|⟨m,w,bad,_⟩)
    · obtain ⟨q,hq⟩ := (by norm_num : (8:ℕ)∣2^22).trans bad
      omega
    · obtain ⟨q,hq⟩ := (by norm_num : (64:ℕ)∣2^61).trans bad
      clear bad
      omega
    · have prod : 4^(m+11)*w=256*(4^m*16384*w) := by
        rw [pow_add (4:ℕ) m 11]
        norm_num
        ring
      have z : (256:ℕ)∣4^(m+11)*w := ⟨4^m*16384*w,prod⟩
      obtain ⟨q,hq⟩:=z
      rw [hq] at bad
      omega

private theorem helper_bottom {c : ℕ} (pick : Helpers c) : Bottom c := by
  rcases helper_open pick with ⟨i,rfl,_⟩|⟨h,rfl,_⟩
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

theorem domination (c : ℕ) : R c ≤ W c := by
  unfold R
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem unchanged {c : ℕ} (out : ¬Discount c) : R c=W c := by rw [R,ite_eq_right out]

theorem below_at_unchanged {c : ℕ} {P : ℕ→Prop} (out : ¬Discount c)
    (below : TriplingAgreementBelowWith R P c) :
    TriplingAgreementBelowWith W P c := by
  intro d pos unit fee
  apply below d pos unit
  rw [unchanged out]
  exact (domination d).trans_lt fee

private theorem helper_cap {c : ℕ} (hit : Discount c) : R c ≤ 2000*c := by
  rw [R,ite_eq_left hit]
  exact min_le_right _ _

private theorem gate_is_contact {P : ℕ→Prop} {c : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (floor : ∀ j ≤ max 768 c.log2, c ≤ 206*shortcutStep^[j] c)
    (scan : passes c=true) : P c ↔ P (9*c-1) := by
  rcases Bool.or_eq_true_iff.mp scan with old|independent
  · rcases Bool.or_eq_true_iff.mp old with ready|contact
    · obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp ready
      have lim := List.mem_range.mp mem
      change j < max 768 c.log2+1 at lim
      obtain ⟨_,_,fee,_⟩ := of_decide_eq_true ok
      have base := floor j (by omega)
      have tail := Nat.mul_le_mul_right (shortcutStep^[j] c)
        (by decide +kernel : (206:ℕ) ≤ CommonRankParentTail.budget)
      exact False.elim (Nat.not_lt_of_ge (base.trans tail) fee)
    · obtain ⟨_,_,hit⟩:=List.any_eq_true.mp contact
      exact EvenCoverParentDensity.direct inv hit
  · obtain ⟨j,lim,hp,fee⟩:=(SeparateWalletCriterion.arm_iff c c).mp
      (Bool.and_eq_true_iff.mp independent).1
    have side := Nat.mul_le_mul_left multiplier (floor j lim)
    have lt := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right (by decide : (206:ℕ) < 196609) hp)
      (by decide +kernel : 0 < multiplier)
    have bad : W c < cost*shortcutStep^[j] c := calc
      _ ≤ multiplier*c := EvenCoverActualParent.cap c
      _ ≤ multiplier*(206*shortcutStep^[j] c) := side
      _ < multiplier*(196609*shortcutStep^[j] c) := lt
      _ = _ := by unfold cost;ring
    exact False.elim ((Nat.not_lt_of_ge fee) bad)

private theorem original_price (t i : ℕ) : W (parent t i)=81000*parent t i := by
  have row:=MixedBundleHeight.row t i
  have eq : parent t i=HeightThreeNormalForm.source (parent t i/576) := by
    unfold HeightThreeNormalForm.source
    omega
  rw [eq,HeightThreeNormalForm.price]

private theorem buy {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {c : ℕ} (t i : ℕ) (large : 1000 < c) (size : c ≤ 39*(parent t i+12))
    (pick : Helpers c) (floor : ∀ j ≤ max 768 c.log2, c ≤ 206*shortcutStep^[j] c)
    (below : TriplingAgreementBelowWith R P (parent t i)) : P c ↔ P (9*c-1) := by
  cases sc : passes c
  · have bot:=helper_bottom pick
    have phase : c%9=1 := by
      rcases bot with h|h|h <;> omega
    have row:=MixedBundleHeight.row t i
    have note : ¬Discount (parent t i) := by
      intro h
      rcases helper_open h.1 with ⟨j,e,_⟩|⟨j,e,_⟩ <;> omega
    have priced := helper_cap (show Discount c from ⟨pick,sc⟩)
    have bp := MixedBundleHeight.positive t i
    apply below c (by omega) phase
    rw [unchanged note,original_price]
    omega
  · exact gate_is_contact inv floor sc

private theorem label {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j x : ℕ) :
    P x ↔ P (shortcutStep^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

private theorem hop {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {c j p q : ℕ} (lo : shortcutStep^[j] c=p) (hi : shortcutStep^[j] (9*c-1)=q)
    (agreement : P c ↔ P (9*c-1)) : P p ↔ P q := by
  have l := label inv j c
  have h := label inv j (9*c-1)
  rw [lo] at l
  rw [hi] at h
  exact l.symm.trans (agreement.trans h)

theorem family {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t i : ℕ) (lim : 1+9*i ≤ limitV t)
    (below : TriplingAgreementBelowWith R P (parent t i)) :
    P (parent t i) ↔ P (9*parent t i-1) := by
  let k:=MixedBundleHeight.grade t
  let v:=1+9*i
  obtain ⟨g,p⟩:=dom t i
  have limit : v ≤ 2^(4*k-2) := lim
  obtain ⟨s1,s2,s3⟩:=snapshots k v (by omega) p
  obtain ⟨a,b,c⟩:=helper_size k v g p
  have pay1 := buy inv t i a.1 a.2 ⟨t,i,lim,Or.inl rfl⟩
    (fun j hj => (floors k v j g p limit).1 hj) below
  have pay2 := buy inv t i b.1 b.2 ⟨t,i,lim,Or.inr (Or.inl rfl)⟩
    (fun j hj => (floors k v j g p limit).2.1 hj) below
  have pay3 := buy inv t i c.1 c.2 ⟨t,i,lim,Or.inr (Or.inr rfl)⟩
    (fun j hj => (floors k v j g p limit).2.2 hj) below
  obtain ⟨first,last⟩:=MixedBundleTrajectory.endpoints k v p
  have l := label inv (MixedBundleTrajectory.a k) (parent t i)
  have u := label inv (MixedBundleTrajectory.a k) (9*parent t i-1)
  change P (parent t i) ↔ P (shortcutStep^[MixedBundleTrajectory.a k]
    (MixedBundleTrajectory.B k v)) at l
  change P (9*parent t i-1) ↔ P (shortcutStep^[MixedBundleTrajectory.a k]
    (9*MixedBundleTrajectory.B k v-1)) at u
  rw [first] at l
  rw [last] at u
  exact l.trans ((hop inv s1.1 s1.2 pay1).trans
    ((hop inv s2.1 s2.2 pay2).symm.trans ((hop inv s3.1 s3.2 pay3).trans u.symm)))

/-- The entire new bundle was outside both previous row-224 purchases. -/
theorem previously_open (t i : ℕ) (lim : 1+9*i ≤ limitV t) :
    passes (parent t i)=false ∧ ¬Bought (parent t i) := by
  refine ⟨(HeightThreeSurvivors.fails t i lim).1,?_⟩
  intro paid
  have to2 : (2:ℕ)^51 ∣ (2:ℕ)^51*3^3 := dvd_mul_right _ _
  obtain ⟨m,em⟩ := to2.trans paid
  let d := MixedBundleTrajectory.a (MixedBundleHeight.grade t)
  let v := 1+9*i
  have dl : 51 ≤ d := by unfold d MixedBundleTrajectory.a MixedBundleHeight.grade;omega
  have div : (2:ℕ)^51 ∣ 2^d*v := (Nat.pow_dvd_pow 2 dl).trans (dvd_mul_right _ _)
  obtain ⟨n,en⟩ := div
  have mass : parent t i+12=2^d*v := by
    have large := MixedBundleHeight.positive t i
    change 1000 < 2^d*v-12 at large
    change 2^d*v-12+12=2^d*v
    omega
  rw [←mass] at en
  change parent t i+908=2251799813685248*m at em
  change parent t i+12=2251799813685248*n at en
  omega

open private cap_rank off_rank special_paid old224_paid old_below scaled224 scaled303
  scaled314 companion_phase seed_phase from Collatz.Community.Ledger.ThreeLow224RankWindow
open private q303_all23 q314_all22 companion_paid seed_paid
  from Collatz.Community.Ledger.ThreeExtendedSkipRank

theorem rank_cap (c : ℕ) : R c ≤ 2097152000*rank c := by
  exact (domination c).trans (by simpa using cap_rank 1 c (by decide))

theorem rank_off_bottom {c : ℕ} (off : ¬Bottom c) : R c=2097152000*rank c := by
  rw [unchanged (fun h => off (helper_bottom h.1))]
  simpa using off_rank 1 c off

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬passes (244+288*k) → ¬Bought (244+288*k) →
    ¬Bundle (244+288*k) → TriplingAgreementBelowWith R P (244+288*k) →
    (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬passes (91+144*i) →
    TriplingAgreementBelowWith R P (91+144*i) → (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
  (∀ h, ¬Paid314 h → ¬passes (82+288*h) →
    TriplingAgreementBelowWith R P (82+288*h) → (P (82+288*h) ↔ P (9*(82+288*h)-1)))

/-- Preserve the prior paid families and add the entire mixed-height-three
bundle. The only reduced prices belong to helpers that were already
among the old open callbacks. -/
theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  constructor
  · intro ag
    exact ⟨fun k _ _ _ _ _=>ag _ (by omega) (by omega),
      fun i _ _ _=>ag _ (by omega) (by omega),
      fun h _ _ _=>ag _ (by omega) (by omega)⟩
  · rintro ⟨row224,row303,row314⟩ n pos unit
    apply agreement_of_rank_change inv (W:=R) (M:=2097152000) (by decide)
      (fun c _ _=>rank_cap c) (fun _ _ _ off=>rank_off_bottom off) ?_ pos unit
    intro c _ _ _ bottom below
    by_cases cut : Discount c
    · rcases helper_open cut.1 with ⟨i,rfl,h⟩|⟨i,rfl,h⟩
      · exact row303 i h (by simp [cut.2]) below
      · exact row314 i h (by simp [cut.2]) below
    have old := below_at_unchanged cut below
    by_cases scan : passes c=true
    · exact SeparateWalletCriterion.pay_pass inv bottom old scan
    rcases bottom with r|r|r
    · obtain ⟨k,rfl⟩ : ∃ k,c=244+288*k := ⟨c/288,by omega⟩
      by_cases hi39 : 2^39 ∣ 56+72*k
      · exact special_paid inv 1 k hi39 old
      by_cases hi19 : 2^19 ∣ 56+72*k
      · exact old224_paid inv k hi19 (old_below 1 _ (by decide) (scaled224 1 k hi39) old)
      by_cases paid : Bought (244+288*k)
      · exact HeightThreeTernaryTrade.bought inv paid old
      by_cases new : Bundle (244+288*k)
      · obtain ⟨t,i,good,e⟩ := new
        rw [←e] at below ⊢
        exact family inv t i good below
      exact row224 k hi19 scan paid new below
    · obtain ⟨i,rfl⟩ : ∃ i,c=91+144*i := ⟨c/144,by omega⟩
      by_cases high : 2^23 ∣ 272+432*i
      · have prior := old_below 1 _ (by decide) (scaled303 1 i high) old
        obtain ⟨m,eqn⟩ := high
        exact q303_all23 inv i 23 m (by decide) eqn prior
      exact row303 i high scan below
    · obtain ⟨h,rfl⟩ : ∃ h,c=82+288*h := ⟨c/288,by omega⟩
      by_cases high : 2^22 ∣ 46+162*h
      · have prior := old_below 1 _ (by decide) (scaled314 1 h (Or.inl high)) old
        obtain ⟨m,eqn⟩ := high
        exact q314_all22 inv h 22 m (by decide) eqn prior
      by_cases aligned : 2^61 ∣ 56+216*h
      · have prior := old_below 1 _ (by decide)
          (scaled314 1 h (Or.inr (companion_phase h aligned))) old
        obtain ⟨m,eqn⟩ := aligned
        exact companion_paid inv h 61 m (by decide) eqn prior
      by_cases seed : ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19
      · obtain ⟨g,w,eqn,phase⟩ := seed
        have prior := old_below 1 _ (by decide)
          (scaled314 1 h (Or.inr (seed_phase h g w eqn))) old
        exact seed_paid inv h g w eqn phase prior
      exact row314 h (by rintro (a|a|a); exact high a; exact aligned a; exact seed a) scan below

#print axioms family
#print axioms below_at_unchanged
#print axioms previously_open
#print axioms criterion
end CollatzConjecture.MixedThreeHelperRank
