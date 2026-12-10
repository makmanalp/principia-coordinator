import Collatz.Community.Ledger.TriplingOriginalSymmetricResidual
import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords

namespace CollatzConjecture.TriplingInverseWordFirstAddress
open TriplingPhysicalBitHorizonWords

/-- Address of a forward-time parity word at the given endpoint. Dropping
a forward prefix retains the part of the inverse path adjacent to that endpoint. -/
def Address (w : List Bool) (Z : ℕ) : Prop :=
  2^w.length*Z ≡ offset w [MOD 3^(odds w)]

def Good (R : ℕ) (w : List Bool) : Prop := R*2^w.length ≤ 3^(odds w)

def First (R : ℕ) (w : List Bool) : Prop :=
  Good R w ∧ ∀ u v : List Bool, w=u++v → u≠[] → ¬Good R v

private theorem cancel_two {X C o : ℕ} (h : 2*X ≡ 2*C [MOD 3^o]) : X ≡ C [MOD 3^o] :=
  Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow_left o) h

theorem tail_address {w : List Bool} {Z : ℕ} (b : Bool) (h : Address (b::w) Z) : Address w Z := by
  unfold Address at *
  cases b with
  | false =>
    simp only [List.length_cons,pow_succ,offset,odds] at h
    exact cancel_two (by convert h using 1; ring)
  | true =>
    simp only [List.length_cons,offset,odds] at h
    have sm := h.of_dvd (pow_dvd_pow 3 (Nat.le_succ (odds w)))
    have rem : 3^(odds w)+2*offset w ≡ 2*offset w [MOD 3^(odds w)] := by simp [Nat.ModEq]
    apply cancel_two
    convert sm.trans rem using 1; ring

theorem substring_address (u v : List Bool) {Z : ℕ} (full : Address (u++v) Z) : Address v Z := by
  induction u with
  | nil => exact full
  | cons b u ih => exact ih (tail_address b full)

theorem first_suffix (R : ℕ) (w : List Bool) (g : Good R w) :
    ∃ u v : List Bool, w=u++v ∧ First R v := by
  classical
  by_cases shorter : ∃ u v : List Bool, w=u++v ∧ u≠[] ∧ Good R v
  · obtain ⟨u,v,eqn,nonempty,good⟩ := shorter
    have hp : 0 < u.length := List.length_pos_iff.mpr nonempty
    have shorterLength : v.length < w.length := by rw [eqn,List.length_append];omega
    obtain ⟨pre,actual,addr,valid⟩ := first_suffix R v good
    exact ⟨u++pre,actual,by rw [eqn,addr,List.append_assoc],valid⟩
  · exact ⟨[],w,rfl,g,fun u v e ne gv => shorter ⟨u,v,e,ne,gv⟩⟩
termination_by w.length

theorem address_iff_first (R L Z : ℕ) :
    (∃ w : List Bool, w.length ≤ L ∧ Good R w ∧ Address w Z) ↔
    ∃ w : List Bool, w.length ≤ L ∧ First R w ∧ Address w Z := by
  constructor
  · rintro ⟨w,len,good,addr⟩
    obtain ⟨u,v,eqn,f⟩ := first_suffix R w good
    subst w
    exact ⟨v,by simp only [List.length_append] at len;omega,f,substring_address u v addr⟩
  · rintro ⟨w,length,first,addr⟩
    exact ⟨w,length,first.1,addr⟩

/-- Every integral inverse word at a positive endpoint has a genuinely
positive starting point, including small physical representatives. -/
theorem positive_source (w : List Bool) {Z : ℕ} (zp : 0<Z) (addr : Address w Z) :
    ∃ y, 0 < y ∧ Route w y Z := by
  induction w with
  | nil => exact ⟨Z,zp,rfl⟩
  | cons b w ih =>
    obtain ⟨x,xp,tail⟩ := ih (tail_address b addr)
    cases b with
    | false => exact ⟨2*x,by omega,x,rfl,tail⟩
    | true =>
      have aff := (route_iff w x Z).mp tail
      have h : 3^(odds w)*(2*x)+2*offset w ≡ 3^(odds w)*1+2*offset w
          [MOD 3^(odds w)*3] := by
        unfold Address at addr
        simp only [List.length_cons,odds,offset,pow_succ] at addr
        rw [show 2^w.length*2*Z=2*(2^w.length*Z) by ring,aff] at addr
        convert addr using 1 <;> ring
      have residue := Nat.ModEq.mul_left_cancel' (by positivity : 3^(odds w)≠0)
        (Nat.ModEq.add_right_cancel' (2*offset w) h)
      change (2*x)%3=1%3 at residue
      exact ⟨(2*x)/3,by omega,x,by omega,tail⟩

theorem address_iff_source (w : List Bool) {Z : ℕ} (zp : 0<Z) :
    Address w Z ↔ ∃ y, 0 < y ∧ Route w y Z := by
  refine ⟨positive_source w zp,?_⟩
  rintro ⟨_,_,route⟩
  unfold Address
  rw [(route_iff ..).mp route,Nat.ModEq,Nat.add_mod]
  simp

/-- Any economically good word pays strictly at each positive physical
representative. The endpoint may lie below a general aB by any slack. -/
theorem strict_payment {a B K Z : ℕ} {w : List Bool} (kp : 0<K) (ap : 0<a) (zp : 0<Z)
    (target : Z+1 ≤ a*B) (gain : Good (a*K) w) (addr : Address w Z) :
    ∃ y, 0<y ∧ K*y<B ∧ Route w y Z := by
  obtain ⟨y,yp,route⟩ := positive_source w zp addr
  obtain ⟨hit,odd⟩ := itinerary route
  have lo := (shortcutIterate_add_one_bounds w.length y).1
  rw [hit,shortcutSlope_eq_three_pow,odd] at lo
  have pay := Nat.mul_le_mul_right (y+1) gain
  have dest := Nat.mul_le_mul_left (2^w.length) target
  have price : a*2^w.length*(K*(y+1))≤a*2^w.length*B := by
    nlinarith only [pay,lo,dest]
  have out := Nat.le_of_mul_le_mul_left price (Nat.mul_pos ap (by positivity))
  exact ⟨y,yp,by rw [Nat.mul_add,Nat.mul_one] at out;omega,route⟩

/-- Covers both actual ranked endpoints B and 9B-1, with the exact
coefficient threshold for the chosen endpoint and no lower size threshold. -/
theorem strict_payment_at_most {a B K Z : ℕ} {w : List Bool} (cost : 2≤a*K) (zp : 0<Z)
    (target : Z≤a*B) (gain : Good (a*K) w) (addr : Address w Z) :
    ∃ y, 0<y ∧ K*y<B ∧ Route w y Z := by
  obtain ⟨y,yp,route⟩ := positive_source w zp addr
  obtain ⟨hit,odd⟩ := itinerary route
  have lo := (shortcutIterate_add_one_bounds w.length y).1
  rw [hit,shortcutSlope_eq_three_pow,odd] at lo
  have pay := Nat.mul_le_mul_right (y+1) gain
  have dest := Nat.mul_le_mul_left (2^w.length) (Nat.succ_le_succ target)
  have cmp : 2^w.length*(a*K*(y+1)) ≤ 2^w.length*(a*B+1) := by
    nlinarith only [pay,lo,dest]
  have price := Nat.le_of_mul_le_mul_left cmp (by positivity : 0<2^w.length)
  rw [Nat.mul_add,Nat.mul_one] at price
  have strict : a*(K*y)<a*B := by rw [←Nat.mul_assoc];omega
  exact ⟨y,yp,Nat.lt_of_mul_lt_mul_left strict,route⟩

end CollatzConjecture.TriplingInverseWordFirstAddress

namespace CollatzConjecture.TriplingUniformTernaryWord
open TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress

/-- At every unit endpoint, at most three even inverses suffice for a legal
odd inverse whose positive source remains a ternary unit. -/
theorem unit_step {x : ℕ} (unit : x%3≠0) :
    ∃ j y : ℕ, j≤3 ∧ y%3≠0 ∧ 3*y+1=2^(j+1)*x := by
  have res : x%9<9 := Nat.mod_lt _ (by decide)
  have rem := Nat.mod_add_div x 9
  interval_cases h : x%9
  all_goals first
    | omega
    | exact ⟨0,(2*x-1)/3,by decide,by omega,by norm_num;omega⟩
    | exact ⟨1,(4*x-1)/3,by decide,by omega,by norm_num;omega⟩
    | exact ⟨2,(8*x-1)/3,by decide,by omega,by norm_num;omega⟩
    | exact ⟨3,(16*x-1)/3,by decide,by omega,by norm_num;omega⟩

private theorem even_route (j x : ℕ) :
    Route (List.replicate j false) (2^j*x) x := by
  induction j with
  | zero => simp [Route]
  | succ j ih =>
    rw [List.replicate_succ,pow_succ]
    exact ⟨_,by ring,ih⟩

private theorem append_route {w v : List Bool} {x y z : ℕ}
    (wx : Route w x y) (vz : Route v y z) : Route (w++v) x z := by
  induction w generalizing x with
  | nil => exact wx ▸ vz
  | cons b w ih =>
    cases b <;> obtain ⟨h,eqn,r⟩ := wx <;> exact ⟨h,eqn,ih r⟩

private theorem odds_append (w v : List Bool) : odds (w++v)=odds w+odds v := by
  induction w with
  | nil => simp [odds]
  | cons b w ih => cases b <;> simp [odds,ih,Nat.add_right_comm]

private theorem odds_replicate (n : ℕ) (b : Bool) :
    odds (List.replicate n b) = if b then n else 0 := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih => cases b <;> simp_all [List.replicate_succ,odds]

theorem controlled_prefix (d x : ℕ) (unit : x%3≠0) :
    ∃ w : List Bool, ∃ y : ℕ, odds w=d ∧ w.length≤4*d ∧ y%3≠0 ∧ Route w y x := by
  induction d generalizing x with
  | zero => exact ⟨[],x,rfl,by simp,unit,rfl⟩
  | succ d ih =>
    obtain ⟨j,y,jb,yu,step⟩ := unit_step unit
    obtain ⟨w,z,oc,len,zu,route⟩ := ih y yu
    let v := true::List.replicate j false
    have rv : Route v y x := ⟨2^j*x,by rw [step,pow_succ];ring,even_route j x⟩
    refine ⟨w++v,z,?_,?_,zu,append_route route rv⟩
    · simp [odds_append,oc,v,odds,odds_replicate]
    · simp only [v,List.length_append,List.length_cons,List.length_replicate]
      omega

theorem mul_class {u q : ℕ} (qp : 0<q) (co : q.Coprime u) (b : ℕ) :
    ∃ r, u*r ≡ b [MOD q] := by
  let f (r : Fin q) : Fin q := ⟨u*r.val%q,Nat.mod_lt _ qp⟩
  have inj : Function.Injective f := by
    intro i j eqn
    have same : u*i.val ≡ u*j.val [MOD q] := congrArg Fin.val eqn
    have h := Nat.ModEq.cancel_left_of_coprime co same
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using h)
  obtain ⟨r,eqn⟩ := Finite.surjective_of_injective inj (⟨b%q,Nat.mod_lt _ qp⟩ : Fin q)
  exact ⟨r,congrArg Fin.val eqn⟩

private theorem two_unit (d m : ℕ) : (3^d).Coprime (2^m) :=
  ((by decide : Nat.Coprime 3 2).pow_left d).pow_right m

theorem unique_word_address (w : List Bool) : ∃ c, ∀ x,
    Address w x ↔ x ≡ c [MOD 3^(odds w)] := by
  obtain ⟨c,hc⟩ := mul_class (by positivity) (two_unit (odds w) w.length) (offset w)
  refine ⟨c,fun x => ⟨fun h => Nat.ModEq.cancel_left_of_coprime (two_unit ..) (h.trans hc.symm),
    fun h => (h.mul_left _).trans hc⟩⟩

/-- Universal gain for the two paper wallet thresholds 196609 and 9·196609. -/
theorem gain_budget (d : ℕ) :
    1769481*2^(9*d+36) ≤ 3^(6*d+36) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [show 9*(d+1)+36=(9*d+36)+9 by omega,show 6*(d+1)+36=(6*d+36)+6 by omega,
      pow_add 2 (9*d+36) 9,pow_add 3 (6*d+36) 6,←Nat.mul_assoc]
    exact Nat.mul_le_mul ih (by norm_num : (2:ℕ)^9≤3^6)

/-- An actual unit center at depth d admits a compatible profitable word of
odd depth 6d+36 and physical clock at most 9d+36 on a refined cylinder. -/
theorem uniform_word (d x : ℕ) (unit : x%3≠0) :
    ∃ w : List Bool, ∃ c : ℕ, odds w=6*d+36 ∧ w.length≤9*d+36 ∧
      Good 1769481 w ∧ c ≡ x [MOD 3^d] ∧
      ∀ z, Address w z ↔ z ≡ c [MOD 3^(6*d+36)] := by
  obtain ⟨v,y,oc,len,yu,route⟩ := controlled_prefix d x unit
  have yp : 0<y := by by_contra! hy; simp [Nat.eq_zero_of_le_zero hy] at yu
  have xp : 0<x := by by_contra! hx; simp [Nat.eq_zero_of_le_zero hx] at unit
  have vx := (address_iff_source v xp).mpr ⟨y,yp,route⟩
  let a := List.replicate (5*d+36) true
  let w := a++v
  have count : odds w=6*d+36 := by simp [w,a,odds_append,odds_replicate,oc];omega
  have lenw : w.length≤9*d+36 := by simp [w,a];omega
  obtain ⟨c,cl⟩ := unique_word_address w
  have vc := substring_address a v ((cl c).mpr .rfl)
  have same : c ≡ x [MOD 3^d] := by
    rw [←oc]
    exact Nat.ModEq.cancel_left_of_coprime (two_unit ..) (vc.trans vx.symm)
  refine ⟨w,c,count,lenw,?_,same,by simpa [count] using cl⟩
  unfold Good
  rw [count]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) lenw)).trans (gain_budget d)

end CollatzConjecture.TriplingUniformTernaryWord

namespace CollatzConjecture.TriplingUniformOriginalArms
open TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress
open TriplingUniformTernaryWord

private abbrev B (k : ℕ) := 10+144*k
private abbrev U (k : ℕ) := 9*(10+144*k)-1

/-- Transfer a compatible word cylinder to the literal affine operand
a + 3^v·16k, preserving the selected low digits of the parameter. -/
theorem affine_refinement (a v s c : ℕ) (unit : (a+3^v*(16*c))%3≠0) :
    ∃ r : ℕ, ∃ w : List Bool, r ≡ c [MOD 3^s] ∧ odds w=6*(s+v)+36 ∧
      w.length≤9*(s+v)+36 ∧ Good 1769481 w ∧
      ∀ k, k ≡ r [MOD 3^(6*s+5*v+36)] → Address w (a+3^v*(16*k)) := by
  let d := s+v
  let t := 5*d+36
  let x := a+3^v*(16*c)
  obtain ⟨w,b,oc,len,good,coarse,addr⟩ := uniform_word d x unit
  have split : 6*d+36=d+t := by dsimp [t];omega
  rw [split] at addr
  let b' := b+3^(d+t)*(x+1)
  have lift : b' ≡ b [MOD 3^(d+t)] := Nat.add_modulus_mul_modEq_iff.mpr .rfl
  have enough : x≤b' := by
    have h := Nat.mul_le_mul_right (x+1) (show 1≤(3:ℕ)^(d+t) from Nat.succ_le_of_lt (by positivity))
    dsimp [b']
    omega
  have h0 : x ≡ b' [MOD 3^d] := (coarse.symm.trans
    (lift.of_dvd (pow_dvd_pow 3 (by omega))).symm)
  obtain ⟨h,eqn⟩ := (Nat.modEq_iff_exists_eq_add enough).mp h0
  have cop : (3^t).Coprime 16 := (by decide : Nat.Coprime 3 16).pow_left t
  obtain ⟨u,choice⟩ := mul_class (by positivity) cop h
  let r := c+3^s*u
  have sp : r ≡ c [MOD 3^s] := Nat.add_modulus_mul_modEq_iff.mpr .rfl
  have physical : a+3^v*(16*r) ≡ b [MOD 3^(d+t)] := by
    apply Nat.ModEq.trans _ lift
    rw [eqn,pow_add]
    have lin : a+3^v*(16*r)=x+3^d*(16*u) := by dsimp [r,x,d]; rw [pow_add];ring
    rw [lin]
    exact (choice.mul_left' (3^d)).add_left x
  refine ⟨r,w,sp,oc,len,good,?_⟩
  intro k hk
  apply (addr _).mpr
  apply Nat.ModEq.trans _ physical
  have digits : d+t=v+(6*s+5*v+36) := by dsimp [d,t];omega
  rw [digits,pow_add]
  exact ((hk.mul_left 16).mul_left' (3^v)).add_left a

/-- Fixed words fund both original operands strictly on every member of
one child parameter cylinder of depth 36s+332 in every parent cylinder. -/
theorem uniform_joint (s c : ℕ) :
    ∃ r : ℕ, ∃ l u : List Bool, r ≡ c [MOD 3^s] ∧
      l.length≤9*(s+2)+36 ∧ u.length≤9*(6*s+50)+36 ∧
      ∀ k, k ≡ r [MOD 3^(36*s+332)] →
        (∃ y, 0<y ∧ 196609*y<10+144*k ∧ Route l y (10+144*k)) ∧
        (∃ z, 0<z ∧ 196609*z<10+144*k ∧ Route u z (9*(10+144*k)-1)) := by
  have low (k : ℕ) : 10+3^2*(16*k)=B k := by unfold B;ring
  have high (k : ℕ) : 89+3^4*(16*k)=U k := by unfold U;omega
  obtain ⟨r₁,l,p₁,_,llen,lgood,addr₁⟩ := affine_refinement 10 2 s c (by omega)
  obtain ⟨r,u,p₂,_,ulen,ugood,addr₂⟩ := affine_refinement 89 4 (6*s+46) r₁ (by omega)
  have p₂' : r ≡ r₁ [MOD 3^(6*s+46)] := p₂
  have final : 6*(6*s+46)+5*4+36=36*s+332 := by omega
  rw [final] at addr₂
  refine ⟨r,l,u,(p₂.of_dvd (pow_dvd_pow 3 (by omega))).trans p₁,llen,by simpa [Nat.add_assoc] using ulen,?_⟩
  intro k hk
  have h₁ : k ≡ r₁ [MOD 3^(6*s+46)] := (hk.of_dvd (pow_dvd_pow 3 (by omega))).trans p₂'
  have addrL := addr₁ k (by simpa using h₁)
  rw [low] at addrL
  have addrU := addr₂ k hk
  rw [high] at addrU
  have gainL : Good (1*196609) l := (Nat.mul_le_mul_right (2^l.length)
    (by decide : 1*196609≤1769481)).trans lgood
  have bp : 0<B k := by unfold B;omega
  have up : 0<U k := by unfold U;omega
  exact ⟨strict_payment_at_most (by decide : 2≤1*196609) bp (by simp) gainL addrL,
    strict_payment_at_most (by decide : 2≤9*196609) up (by omega) ugood addrU⟩

end CollatzConjecture.TriplingUniformOriginalArms

namespace CollatzConjecture.TriplingSparseSymmetricSelection
set_option maxRecDepth 12000
open TriplingSymmetricResidual TriplingUniformTernaryWord TriplingUniformOriginalArms
open TriplingShortAncestorResidual TriplingPhysicalBitHorizonWords

theorem negative_class (s : ℕ) : ∃ c, 3^s ∣ 8*c+1 := by
  have bp : 0<(3:ℕ)^s := by positivity
  obtain ⟨c,h⟩ := mul_class bp ((by decide : Nat.Coprime 3 8).pow_left s) (3^s-1)
  have a := h.add_right 1
  rw [Nat.sub_add_cancel bp] at a
  exact ⟨c,Nat.modEq_zero_iff_dvd.mp (a.trans (by simp [Nat.ModEq]))⟩

/-- Convert any refined ternary k cylinder to a positive cofactor imposing
the high dyadic pole, keeping the exact cofactor size. -/
theorem bounded_lift (D H r : ℕ) : ∃ k v : ℕ, 0<v ∧ v<3^(D+2) ∧
    2^H*v=1+9*k ∧ k≡r [MOD 3^D] := by
  let N := 3^(D+2)
  have np : 0<N := by dsimp [N];positivity
  obtain ⟨w,hw⟩ := mul_class np
    (((by decide : Nat.Coprime 3 2).pow_left (D+2)).pow_right H) (1+9*r)
  let v:=w%N
  have hv : 2^H*v ≡ 1+9*r [MOD N] := ((Nat.mod_modEq w N).mul_left _).trans hw
  have nf : N=9*3^D := by dsimp [N];rw [pow_add];ring
  have co := hv.of_dvd (show 9∣N by rw [nf];exact dvd_mul_right ..)
  have rem : (2^H*v)%9=1 := by simpa [Nat.ModEq] using co
  have vp : 0<v := by
    by_contra! no
    have vz : v=0 := by omega
    simp [vz] at rem
  let k:=(2^H*v)/9
  have eqn : 2^H*v=1+9*k := by
    have id := Nat.mod_add_div (2^H*v) 9
    rw [rem] at id
    exact id.symm
  rw [eqn,nf] at hv
  exact ⟨k,v,vp,Nat.mod_lt _ np,eqn,
    Nat.ModEq.mul_left_cancel' (by decide : 9≠0) (Nat.ModEq.add_left_cancel' 1 hv)⟩

private theorem reserve (s : ℕ) (hs : 8≤ s) : 4*(36*s+334)+18≤3^s := by
  induction s,hs using Nat.le_induction with
  | base => decide
  | succ n lo ih => rw [pow_succ]; omega

/-- These parents retain the negative ternary phase and dyadic Mersenne
source, while both original inputs have strict short affordable ancestors. -/
theorem select_pair (s : ℕ) (hs : 8≤ s) :
    ∃ k v : ℕ, let B:=10+144*k
      0<v ∧ v<3^(36*s+334) ∧ B+6=2^(3^s+4)*v ∧ 3^(s+2)∣B+8 ∧
      4*(36*s+334)≤3^s ∧ 3^s≤B.log2 ∧ B+1<2^(2*3^s) ∧
      pairSearch k=true := by
  obtain ⟨c,hc⟩ := negative_class s
  obtain ⟨r,l,u,rc,ll,ul,pay⟩ := uniform_joint s c
  obtain ⟨k,v,vp,vs,eqn,kr⟩ := bounded_lift (36*s+332) (3^s) r
  let B:=10+144*k
  have bp : 0<B := by dsimp [B];omega
  have B6 : B+6=2^(3^s+4)*v := by
    rw [pow_add,show (2:ℕ)^4=16 by decide]
    calc B+6 = 16*(1+9*k) := by dsimp [B];ring
         _ = _ := by rw [←eqn];ring
  have kr0 := (kr.of_dvd (pow_dvd_pow 3 (show s≤36*s+332 by omega))).trans rc
  have eq8 := (kr0.mul_left 8).add_right 1
  have dv := Nat.modEq_zero_iff_dvd.mp (eq8.trans (Nat.modEq_zero_iff_dvd.mpr hc))
  obtain ⟨a,ha⟩ := dv
  have cls : 3^(s+2)∣B+8 := by
    use 2*a
    rw [pow_add]
    calc B+8 = 18*(8*k+1) := by dsimp [B];ring
         _ = _ := by rw [ha];ring
  have res := reserve s hs
  have floor : (2:ℕ)^(3^s)≤B := by
    have h := Nat.le_mul_of_pos_right ((2:ℕ)^(3^s)) vp
    rw [eqn] at h
    dsimp [B];omega
  have lg := (Nat.le_log2 bp.ne').mpr floor
  have vss : v < 2^(2*(36*s+334)) := by
    have h : (3:ℕ)^(36*s+334)≤(2^2)^(36*s+334) := Nat.pow_le_pow_left (by decide) _
    rw [←pow_mul] at h
    exact vs.trans_le h
  have big : B+1<2^(2*3^s) := calc
    _ < 2^(3^s+4)*v := by omega
    _ < 2^(3^s+4)*2^(2*(36*s+334)) := Nat.mul_lt_mul_of_pos_left vss (by positivity)
    _ ≤ 2^(2*3^s) := by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have pw : (2:ℕ)^s≤3^s := Nat.pow_le_pow_left (by decide) _
  have lpos : 0<B.log2 := lt_of_lt_of_le (by positivity : 0<(3:ℕ)^s) lg
  have llg : s≤B.log2.log2 := (Nat.le_log2 lpos.ne').mpr (pw.trans lg)
  obtain ⟨⟨y,yp,yfee,ly⟩,⟨z,zp,zfee,uz⟩⟩ := pay k kr
  have both : pairSearch k=true := by
    apply Bool.and_eq_true_iff.mpr
    constructor
    · have cl : l.length≤clock B := by
        unfold clock
        exact le_min (by clear * - ll res lg;omega) (by clear * - ll llg;omega)
      exact (search_iff ..).mpr ⟨y,l.length,yp,yfee.le,cl,(itinerary ly).1⟩
    · have cl : u.length≤clock B := by
        unfold clock
        exact le_min (by clear * - ul res lg;omega) (by clear * - ul llg;omega)
      exact (search_iff ..).mpr ⟨z,u.length,zp,zfee.le,cl,(itinerary uz).1⟩
  exact ⟨k,v,vp,vs,B6,cls,by omega,lg,big,both⟩

end CollatzConjecture.TriplingSparseSymmetricSelection
