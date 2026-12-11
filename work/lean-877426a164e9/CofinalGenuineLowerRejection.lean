import Collatz.Community.Ledger.TriplingOriginalSymmetricResidual
import Collatz.Community.Ledger.LowerArmSparseMembership
import Collatz.Community.Ledger.TriplingForwardEndpointResidual
import Collatz.Community.Ledger.TriplingResistantTwoBlockNative

/-! Cofinal genuine parents outside the full old lower-arm tests.
The row and its inclusive source survival are due to @polarisli, following
@JulianJuan's lower-arm strategy. The bank uses the accepted native
order-of-two lemma of the two-block return. The last theorem specializes
the result to the canonical old Boolean at the original rank. -/
namespace CollatzConjecture.CofinalGenuineLowerRejection
open TriplingOneFamilySparseRequests TriplingMersenneSupport
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private theorem phase_lift (q H : ℕ) (q6 : 6≤q) :
    ∃ v : ℕ, 0<v ∧ v<3^q ∧ 3^q ∣ 2^(H+4)*v+2 := by
  let M := 3^q
  let u := 2^(H+4)
  have wide : 729≤M := Nat.pow_le_pow_right (n:=3) (by decide) q6
  have pos : 0<M := by omega
  have unit : Nat.Coprime M u := ((by decide : Nat.Coprime 3 2).pow_left q).pow_right (H+4)
  let f (r : Fin M) : Fin M := ⟨u*r.val%M,Nat.mod_lt _ pos⟩
  have inj : Function.Injective f := by
    intro i j eqn
    have same : u*i.val ≡ u*j.val [MOD M] := congrArg Fin.val eqn
    have h := Nat.ModEq.cancel_left_of_coprime unit same
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using h)
  obtain ⟨v,hit⟩ := Finite.surjective_of_injective inj (⟨M-2,by omega⟩ : Fin M)
  have eqn : u*v.val%M=M-2 := congrArg Fin.val hit
  have vp : 0<v.val := by
    by_contra! no
    have vz : v.val=0 := by omega
    simp [vz] at eqn
    omega
  have rem : u*v.val ≡ M-2 [MOD M] := by
    change u*v.val%M=(M-2)%M
    rwa [Nat.mod_eq_of_lt (by omega : M-2<M)]
  have add := rem.add_right 2
  rw [Nat.sub_add_cancel (by omega : 2≤M)] at add
  exact ⟨v.val,vp,v.isLt,Nat.modEq_zero_iff_dvd.mp (add.trans (by simp [Nat.ModEq]))⟩

private theorem exp_room {q : ℕ} (hq : 6≤q) : 6*q+8 < 3^(q-1) := by
  induction q,hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [show q+1-1=(q-1)+1 by omega,pow_succ]
    omega

private theorem linear_lt_pow (q : ℕ) : q<2^q := by
  induction q with
  | zero => decide
  | succ q ih => rw [pow_succ];omega

/-- The CRT phase and the actual full-horizon row are simultaneous. -/
theorem witnesses (N : ℕ) : ∃ q k n : ℕ, N<k ∧ 0<n ∧ n%2=1 ∧
    10+144*k=8*n+2 ∧ TriplingMersenneSupport.S (10+144*k) ∧
    drops n n.size n=false ∧ 3^q ∣ (10+144*k)+8 ∧
    ((10+144*k)+1).log2+3 < 3^(q-1) := by
  let q := 144*N+32
  let H := 4*q
  have q6 : 6≤q := by dsimp [q];omega
  obtain ⟨v,vp,vc,phase⟩ := phase_lift q H q6
  let a := 2^(H+4)*v
  let B := a-6
  let n := 2^(H+1)*v-1
  have aq : 2^q≤a := (Nat.pow_le_pow_right (n:=2) (by decide) (show q≤H+4 by dsimp [H];omega)).trans
    (Nat.le_mul_of_pos_right _ vp)
  have big := linear_lt_pow q
  have ap : 6≤a := by omega
  have more : a+2=B+8 := by dsimp [B];omega
  change 3^q ∣ a+2 at phase
  rw [more] at phase
  have smallphase : 729∣B+8 := (pow_dvd_pow 3 q6).trans phase
  have mod : B%729=721 := by omega
  obtain ⟨t,coords,_⟩ := LowerArmSparseMembership.request_coordinates q H v q6 (le_refl _) vp mod
  change 34865146+23887872*t=B at coords
  let k := B/144
  have idk : 10+144*k=B := by dsimp [k];omega
  have nk : N<k := by
    have biga : 144*N+32 < a := big.trans_le aq
    dsimp [B] at idk
    omega
  have sparse := LowerArmSparseMembership.sparse_member q H v q6 (le_refl _) vp vc mod
  have live := LowerArmSparseMembership.source_survives q H v (le_refl _) vp vc
  have pow2v : 0<2^H*v := by positivity
  have nn : n+1=2*(2^H*v) := by
    dsimp [n]
    rw [pow_succ,show 2^H*2*v = 2*(2^H*v) by ring];omega
  have n_id : B=8*n+2 := by
    have ar : a=16*(2^H*v) := by dsimp [a];rw [pow_add];norm_num;ring
    dsimp [B];omega
  have tern_le_bin : (3:ℕ)^q ≤ 2^(2*q) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3≤2^2) q
  have headroom : a<2^(H+4+2*q) := by
    dsimp [a]
    rw [pow_add 2 (H+4) (2*q)]
    exact Nat.mul_lt_mul_of_pos_left (vc.trans_le tern_le_bin) (by positivity)
  have bp : 0<B+1 := by omega
  have lg : (B+1).log2<H+4+2*q := (Nat.log2_lt bp.ne').mpr (by dsimp [B];omega)
  have room := exp_room q6
  refine ⟨q,k,n,nk,by omega,by omega,?_,?_,live,?_,?_⟩
  · rw [idk,n_id]
  · rw [idk];exact sparse
  · exact (congrArg (fun b : ℕ => 3^q ∣ b+8) idk).mpr phase
  · rw [idk];dsimp [H] at lg;omega


private theorem height_gap {j : ℕ} (large : 4 ≤ j) : j+3 ≤ 3^(j-1) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le large
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 4+(t+1)-1=(4+t-1)+1 by omega,pow_succ]
    omega

/-- At the negative-eight center the exact lower one-block price equation
cannot hold anywhere below the stated displacement ceiling. -/
theorem equation_miss {q B : ℕ} (phase : 3^q ∣ B+8)
    (ceiling : (B+1).log2+3 < 3^(q-1)) :
    ¬∃ d j y : ℕ, 0<y ∧ 196609*y≤B ∧ 3^j*(y+1)=2^j*(2^d*B+1) := by
  rintro ⟨d,j,y,yp,cash,eqn⟩
  have cop := ((by decide : Nat.Coprime 2 3).pow_left j).pow_right j
  have dy : 2^j ∣ y+1 := cop.dvd_of_dvd_mul_left ⟨_,eqn⟩
  have ter : 3^j ∣ 2^d*B+1 := cop.symm.dvd_of_dvd_mul_left ⟨_,eqn.symm⟩
  have bound := Nat.le_of_dvd (by omega : 0<y+1) dy
  have cap : j ≤ (B+1).log2 := (Nat.le_log2 (by omega : B+1 ≠ 0)).mpr (by omega)
  have dlow : B ≤ 2^d*B := Nat.le_mul_of_pos_left B (by positivity)
  have jlow : 2^d*B+1 ≤ 2^j*(2^d*B+1) := Nat.le_mul_of_pos_left _ (by positivity)
  have j4 : 4 ≤ j := by
    by_contra! small
    have h := Nat.mul_le_mul_right (y+1) (Nat.pow_le_pow_right
      (by decide : 0 < (3:ℕ)) (show j≤3 by omega))
    have budget : B < 27*(y+1) := calc
      B < 2^d*B+1 := by omega
      _ ≤ 2^j*(2^d*B+1) := jlow
      _ = 3^j*(y+1) := eqn.symm
      _ ≤ 27*(y+1) := h
    omega
  have dj : d<j := by
    by_contra! jd
    have den : 3^j ≤ 2^j*2^d := calc
      3^j ≤ (2*2)^j := Nat.pow_le_pow_left (by decide) _
      _ = 2^j*2^j := mul_pow .. 
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) jd)
    have cmp : 3^j*B ≤ 3^j*(y+1) := calc
      3^j*B ≤ (2^j*2^d)*B := Nat.mul_le_mul_right B den
      _ ≤ 2^j*(2^d*B+1) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
      _ = _ := eqn.symm
    have := Nat.le_of_mul_le_mul_left cmp (by positivity)
    omega
  have ord := ResistantTwoBlockNative.Single.order_constraint (c:=3) phase ter
  have bound' := Nat.le_of_dvd (by omega : 0<d+3) ord
  by_cases qj : q≤j
  · rw [Nat.min_eq_left qj] at bound'
    omega
  · rw [Nat.min_eq_right (by omega : j≤q)] at bound'
    have := height_gap j4
    omega

open Function

private theorem row17311_drop_of_visit {n f x i : ℕ} (hi : i≤f)
    (pos : 0<shortcutStep^[i] x) (lt : shortcutStep^[i] x<n) :
    TriplingOneFamilySparseRequests.drops n f x=true := by
  induction i generalizing f x with
  | zero =>
    change 0<x at pos
    change x<n at lt
    cases f <;> simp [TriplingOneFamilySparseRequests.drops,pos,lt]
  | succ i ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [Function.iterate_succ_apply] at pos lt
      simp only [TriplingOneFamilySparseRequests.drops,Bool.or_eq_true]
      exact Or.inr (ih (by omega) pos lt)

/-- For row 17311 the parent is eight times the odd source plus two. The two
ordinary orbits agree at parent clock four and source clock one. Source
survival through its inclusive binary length excludes every tested lower
forward payment at the parent, even on its final allowed clock. -/
theorem row17311_forward_rejected {B n : ℕ} (base : B=8*n+2)
    (odd : Odd n) (survives : TriplingOneFamilySparseRequests.drops n n.size n=false) :
    ¬TriplingForwardEndpointResidual.forwardTest B B := by
  obtain ⟨t,nt⟩ := odd
  have bp : 0<B := by omega
  have window : B.log2<n.size+3 := by
    apply (Nat.log2_lt bp.ne').mpr
    rw [pow_add]
    have q := Nat.lt_size_self n
    omega
  have h1 : shortcutStep B=8*t+5 := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega)]
    omega
  have h2 : shortcutStep (8*t+5)=12*t+8 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
    omega
  have h3 : shortcutStep (12*t+8)=6*t+4 := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega)]
    omega
  have h4 : shortcutStep (6*t+4)=3*t+2 := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega)]
    omega
  have hn : shortcutStep n=3*t+2 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
    omega
  have link : shortcutStep^[4] B=shortcutStep n := by
    change shortcutStep (shortcutStep (shortcutStep (shortcutStep B))) = shortcutStep n
    rw [h1,h2,h3,h4,hn]
  rintro ⟨i,cap,pos,fee⟩
  by_cases early : i<4
  · interval_cases i
    · change 196609*B≤B at fee
      omega
    · change 196609*shortcutStep B≤B at fee
      rw [h1] at fee
      omega
    · change 196609*shortcutStep (shortcutStep B)≤B at fee
      rw [h1,h2] at fee
      omega
    · change 196609*shortcutStep (shortcutStep (shortcutStep B))≤B at fee
      rw [h1,h2,h3] at fee
      omega
  · let j := i-4
    have index : i=j+4 := by dsimp [j];omega
    have eqn : shortcutStep^[i] B=shortcutStep^[j+1] n := by
      rw [index,Function.iterate_add_apply,link]
      rfl
    rw [eqn] at pos fee
    have inside : j+1≤n.size := by omega
    have cheap : shortcutStep^[j+1] n<n := by omega
    have drop := row17311_drop_of_visit inside pos cheap
    rw [survives] at drop
    contradiction

/-- The two literal failures hold simultaneously on unbounded original indices. -/
theorem cofinal_lower_rejection (N : ℕ) :
    ∃ k>N, TriplingMersenneSupport.S (10+144*k) ∧
      ¬TriplingForwardEndpointResidual.forwardTest (10+144*k) (10+144*k) ∧
      ¬(∃ d j y : ℕ, 0<y ∧ 196609*y≤10+144*k ∧
        3^j*(y+1)=2^j*(2^d*(10+144*k)+1)) := by
  obtain ⟨q,k,n,nk,_,odd,b,sparse,live,phase,ceiling⟩ := witnesses N
  have nof := row17311_forward_rejected b (show Odd n from ⟨n/2,by omega⟩) live
  exact ⟨k,nk,sparse,nof,equation_miss phase ceiling⟩

/-- Any recognizer with the original necessary lower-arm condition must miss
cofinally many actual sparse parents. -/
theorem cofinal_predicate_rejection (A : ℕ→Prop)
    (needs : ∀ k, A k → TriplingForwardEndpointResidual.forwardTest (10+144*k) (10+144*k) ∨
      (∃ d j y : ℕ, 0<y ∧ 196609*y≤10+144*k ∧ 3^j*(y+1)=2^j*(2^d*(10+144*k)+1)))
    (N : ℕ) : ∃ k>N, TriplingMersenneSupport.S (10+144*k) ∧ ¬A k := by
  obtain ⟨k,kn,sparse,f,b⟩ := cofinal_lower_rejection N
  exact ⟨k,kn,sparse,fun ak => (needs k ak).elim f b⟩

/-- Cofinal genuine members of the literal old residual. -/
theorem cofinal_R2 (N : ℕ) :
    ∃ k>N, TriplingMersenneSupport.S (10+144*k) ∧
      TriplingShortAncestorResidual.extended k=false := by
  obtain ⟨k,kn,sparse,f,b⟩ := cofinal_lower_rejection N
  let B:=10+144*k
  have fw : ResistantTwoBlockNative.forwardCheck B B=false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    exact f ((ResistantTwoBlockNative.forwardCheck_true B B).mp ok)
  have bank : TriplingExactWordDecision.bank B B=false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨d,j,u,y,_,yp,dy,ter,fee⟩ := (TriplingExactWordDecision.bank_iff le_rfl).mp ok
    apply b
    refine ⟨d,j,y,yp,fee,?_⟩
    change 3^j*(y+1)=2^j*(2^d*B+1)
    rw [dy,←ter]
    ring
  refine ⟨k,kn,sparse,?_⟩
  change (((ResistantTwoBlockNative.forwardCheck B B || TriplingExactWordDecision.bank B B) && _) ||
      (ResistantTwoBlockNative.forwardCheck B B && _))=false
  simp [fw,bank]

#print axioms witnesses
#print axioms cofinal_lower_rejection
#print axioms cofinal_predicate_rejection
#print axioms cofinal_R2
end CollatzConjecture.CofinalGenuineLowerRejection
