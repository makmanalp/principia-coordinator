import Collatz.Community.Ledger.TriplingOriginalSymmetricSelection
import Collatz.Community.Ledger.OneFamilyResidual
import Collatz.Community.Ledger.TriplingSparsePivotWallet
import Collatz.Community.Ledger.TriplingSpectrumPhaseGaps
import Collatz.Community.Ledger.CofinalGenuineLowerRejection
import Collatz.Community.Ledger.TriplingGenuineSparseSymmetricResidual

/-! The full two-endpoint binary horizon strictly reduces the original sparse residual.
Part lean-44e1d4797050, from findings n-404ef3178f. The proof preserves the
canonical symmetric test and uses the original wallet for every comparison.
The strictly larger acceptance set is witnessed cofinally on canonical row 17311.
The residual callback remains open. -/

namespace CollatzConjecture.TriplingFullHorizonResidual
open Function TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress

private theorem center_excludes_paid_word {B C q y : ℕ} {w : List Bool}
    (hC : 0 < C) (cap : C < 196609) (hle : C ≤ B)
    (cong : B ≡ C [MOD 3^q]) (hd : odds w ≤ q)
    (yp : 0 < y) (paid : 196609*y ≤ B) (route : Route w y B) : False := by
  have ha := (address_iff_source w (hC.trans_le hle)).mpr ⟨y, yp, route⟩
  have hc : Address w C := by
    unfold Address at ha ⊢
    exact ((cong.of_dvd (pow_dvd_pow 3 hd)).mul_left (2^w.length)).symm.trans ha
  obtain ⟨x,xp,rx⟩ := positive_source w hC hc
  have eB := (route_iff w y B).mp route
  have eC := (route_iff w x C).mp rx
  have mono := Nat.mul_le_mul_right (offset w) hle
  have ee : 3^(odds w)*(B*x) ≤ 3^(odds w)*(C*y) := by
    nlinarith only [congrArg (B*·) eC, congrArg (C*·) eB, mono]
  have cross := Nat.le_of_mul_le_mul_left ee (by positivity)
  have cash : 196609 * (B*x) ≤ C*B := by
    calc
      _ ≤ 196609 * (C*y) := Nat.mul_le_mul_left _ cross
      _ = C*(196609*y) := by ring
      _ ≤ C*B := Nat.mul_le_mul_left _ paid
  have large : C < 196609*x := cap.trans_le (by omega)
  have bad : C*B < 196609*(B*x) := by
    calc
      C*B < (196609*x)*B := Nat.mul_lt_mul_of_pos_right large (hC.trans_le hle)
      _ = 196609*(B*x) := by ring
  exact (not_lt_of_ge cash) bad

private theorem step_at_sparse_of_wallet_labels {P : ℕ → Prop} {B y z : ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hit : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (yp : 0 < y) (zp : 0 < z) (payy : 196609*y ≤ B) (payz : 196609*z ≤ B)
    (lo : P B ↔ P y) (hi : P (9*B-1) ↔ P z) :
    TriplingOneFamilySparseRequests.Q P B := by
  have rankEq : TriplingOneFamilySparseRequests.rank Nat.size TriplingMersenneSupport.paperRequests 196609 B = B :=
    TriplingOneFamilySparseRequests.rank_at_sparse hit
  have Ly : P y ↔ P 1 := TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    hp below yp (by rw [rankEq]; exact payy)
  have Lz : P z ↔ P 1 := TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    hp below zp (by rw [rankEq]; exact payz)
  exact (lo.trans Ly).trans (hi.trans Lz).symm

private theorem word_of_iterate (j y : ℕ) :
    ∃ w : List Bool, w.length=j ∧ Route w y (shortcutStep^[j] y) := by
  induction j generalizing y with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨w,hlen,hw⟩ := ih (shortcutStep y)
    by_cases he : Even y
    · refine ⟨false::w, by simp [hlen], shortcutStep y, ?_, hw⟩
      rw [shortcutStep, ite_eq_left he]
      rw [Nat.even_iff] at he
      omega
    · refine ⟨true::w, by simp [hlen], shortcutStep y, ?_, hw⟩
      rw [shortcutStep, ite_eq_right he]
      rw [Nat.even_iff] at he
      omega

open TriplingR3NativeAdapter

private theorem clock_miss {B q : ℕ} (hB : 721 ≤ B)
    (center : B ≡ 721 [MOD 3^q]) (clk : TriplingSymmetricResidual.clock B ≤ q) :
    TriplingShortAncestorResidual.search B (TriplingSymmetricResidual.clock B) B = false := by
  cases flag : TriplingShortAncestorResidual.search B (TriplingSymmetricResidual.clock B) B with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨y,j,yp,pay,jq,hy⟩ := (TriplingShortAncestorResidual.search_iff ..).mp flag
    obtain ⟨w,hw,route⟩ := word_of_iterate j y
    rw [hy] at route
    exact center_excludes_paid_word (by decide) (by decide) hB center
      ((odds_le w).trans (hw ▸ jq.trans clk)) yp pay route

private def HasWalletLabel (P : ℕ → Prop) (B x : ℕ) : Prop :=
  ∃ y : ℕ, 0 < y ∧ 196609*y ≤ B ∧ (P x ↔ P y)

private theorem label_of_search {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B d x : ℕ} (hit : TriplingShortAncestorResidual.search B d x = true) :
    HasWalletLabel P B x := by
  obtain ⟨y,i,yp,pay,_,orbit⟩ := (TriplingShortAncestorResidual.search_iff ..).mp hit
  exact ⟨y,yp,pay,orbit ▸ (labels hp i y).symm⟩

private theorem label_of_forward {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B x : ℕ} (h : ResistantTwoBlockNative.forwardCheck B x = true) :
    HasWalletLabel P B x := by
  simp only [ResistantTwoBlockNative.forwardCheck, List.any_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨j,_,p,c⟩ := h
  exact ⟨_,p,c,labels hp j x⟩

private theorem label_of_bank {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B x : ℕ} (b : B ≤ x) (h : TriplingExactWordDecision.bank B x = true) :
    HasWalletLabel P B x := by
  obtain ⟨y,j,p,c,orb⟩ := TriplingExactWordDecision.bank_orbit
    ((TriplingExactWordDecision.bank_iff b).mp h)
  exact ⟨y,p,c,orb ▸ (labels hp j y).symm⟩

private theorem labels_of_old {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k : ℕ} (yes : TriplingSymmetricResidual.test k = true) :
    let B := 10+144*k
    HasWalletLabel P B B ∧ HasWalletLabel P B (9*B-1) := by
  let B := 10+144*k
  obtain old|pair := Bool.or_eq_true_iff.mp yes
  · obtain both|extra := Bool.or_eq_true_iff.mp old
    · obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp both
      have L : HasWalletLabel P B B := by
        obtain f|b := Bool.or_eq_true_iff.mp lo
        · exact label_of_forward hp f
        · exact label_of_bank hp (le_refl B) b
      have H : HasWalletLabel P B (9*B-1) := by
        obtain f|b := Bool.or_eq_true_iff.mp hi
        · exact label_of_forward hp f
        · obtain ⟨y,yp,pay,h⟩ := label_of_bank hp (by dsimp [B]; omega : B ≤ 6*B-1) b
          have eq : shortcutStep (6*B-1) = 9*B-1 := by
            rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; dsimp [B]; omega)]
            dsimp [B]
            omega
          exact ⟨y,yp,pay, (eq ▸ (hp (6*B-1)).symm).trans h⟩
      exact ⟨L,H⟩
    · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp extra
      have h := (TriplingShortAncestorResidual.shortAncestor_iff B (9*B-1)).mp hi
      exact ⟨label_of_forward hp lo, label_of_search hp
        ((TriplingShortAncestorResidual.search_iff B (B.log2+1) (9*B-1)).mpr h)⟩
  · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp pair
    exact ⟨label_of_search hp lo, label_of_search hp hi⟩

def fullPair (k : ℕ) : Bool :=
  let B := 10+144*k
  TriplingShortAncestorResidual.search B (B.log2+1) B &&
    TriplingShortAncestorResidual.search B (B.log2+1) (9*B-1)

def test4 (k : ℕ) : Bool := TriplingSymmetricResidual.test k || fullPair k

def Residual4 (B : ℕ) : Prop := test4 (B/144) = false

theorem outside_r4_step : OneFamilyResidual.StepOn (fun B => ¬ Residual4 B) := by
  intro P hp B _ hit outside below
  let k := B/144
  have eq : B = 10+144*k := TriplingSparsePivotWallet.sparse_index hit
  have accept : test4 k = true := by
    cases test : test4 k with
    | true => rfl
    | false => exact False.elim (outside test)
  have labelsBoth : HasWalletLabel P B B ∧ HasWalletLabel P B (9*B-1) := by
    rw [eq]
    obtain old|full := Bool.or_eq_true_iff.mp accept
    · exact labels_of_old hp old
    · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp full
      exact ⟨label_of_search hp lo, label_of_search hp hi⟩
  obtain ⟨⟨y,yp,py,lo⟩,⟨z,zp,pz,hi⟩⟩ := labelsBoth
  exact step_at_sparse_of_wallet_labels hp hit below yp zp py pz lo hi

theorem r4_iff_collatz :
    (∀ n, 0<n → ReachesOne n) ↔ OneFamilyResidual.StepOn Residual4 :=
  OneFamilyResidual.collatz_iff_stepOn_residual outside_r4_step

private theorem scale_separation (q : ℕ) (hq : 9 ≤ q) :
    216*(q+1)+1575 < 2*3^(q-1) := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [show q+1-1=(q-1)+1 by omega, pow_succ]
    omega

private theorem last_phase_eq {q a b : ℕ} (hq : 9 ≤ q) (ab : a ≤ b)
    (bcap : b ≤ 216*(q+1)+1575)
    (ha : 3^q ∣ 2^a*721+1) (hb : 3^q ∣ 2^b*721+1) : a=b := by
  by_contra hh
  have per := TriplingSpectrumAudit.common_phase_period ab (by omega : 0 < q) ha hb
  have price := Nat.le_of_dvd (by omega : 0<b-a) per
  have gap := scale_separation q hq
  omega

theorem unbounded_no_phase (Q : ℕ) :
    ∃ q ≥ max Q 2048, ∀ d ≤ 216*q+1575, ¬ 3^q ∣ 2^d*721+1 := by
  classical
  by_contra! no
  let q0 := max Q 2048
  have exists_phase (i : ℕ) :
      ∃ d ≤ 216*(q0+i)+1575, 3^(q0+i) ∣ 2^d*721+1 :=
    no (q0+i) (by change q0 ≤ q0+i; omega)
  choose d hd ph using exists_phase
  have eq_step (i : ℕ) : d i = d (i+1) := by
    have ph2 : 3^(q0+i) ∣ 2^(d (i+1))*721+1 :=
      (Nat.pow_dvd_pow 3 (by omega : q0+i ≤ q0+(i+1))).trans (ph (i+1))
    have qlo : 9 ≤ q0+i := by
      have h : 2048 ≤ q0 := le_max_right _ _
      omega
    rcases le_total (d i) (d (i+1)) with ab|ba
    · exact last_phase_eq qlo ab (by have h := hd (i+1); omega) (ph i) ph2
    · exact (last_phase_eq qlo ba (by have h := hd i; omega) ph2 (ph i)).symm
  have fixed (i : ℕ) : d i = d 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (eq_step i).symm.trans ih
  let M := 2^(d 0)*721+1
  have dvd : 3^(q0+M) ∣ M := by
    simpa only [fixed M, M] using ph M
  have pos : 0 < M := by dsimp [M]; positivity
  have upper := Nat.le_of_dvd pos dvd
  have lower := Nat.lt_pow_self (n:=q0+M) (by decide : 1<3)
  omega

private theorem clock_exp_bound (t : ℕ) (ht : 32 ≤ t) :
    216*64*(t+1)+1575 < 2^(t-8) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [show t+1-8=(t-8)+1 by omega, pow_succ]
    omega

private theorem short_clock_le {B q : ℕ} (hq : 2048 ≤ q)
    (size : B.log2 ≤ 216*q+1575) :
    TriplingSymmetricResidual.clock B ≤ q := by
  let t := q / 64
  have ht : 32 ≤ t := by dsimp [t]; omega
  have line : B.log2 < 2^(t-8) := by
    have h := clock_exp_bound t ht
    dsimp [t] at *
    omega
  have p : 0 < t-8 := by omega
  have lg : B.log2.log2 < t-8 := by
    by_cases nz : B.log2 = 0
    · simpa [nz] using p
    · exact (Nat.log2_lt nz).mpr line
  unfold TriplingSymmetricResidual.clock
  refine (Nat.min_le_right _ _).trans ?_
  dsimp [t] at *
  omega


private theorem even_word (B d : ℕ) :
    Route (List.replicate d false) (2^d*B) B := by
  induction d with
  | zero => simp [Route]
  | succ d ih =>
    rw [List.replicate_succ, pow_succ]
    exact ⟨2^d*B,by ring,ih⟩

private theorem odd_prefix (h u : ℕ) (up : 0<u) {w : List Bool} {B : ℕ}
    (route : Route w (3^h*u-1) B) :
    Route (List.replicate h true ++ w) (2^h*u-1) B := by
  induction h generalizing u with
  | zero => simpa using route
  | succ h ih =>
    have r : Route w (3^h*(3*u)-1) B := by
      convert route using 2
      rw [pow_succ]
      ring
    have lower : 0<2^h*u := by positivity
    rw [List.replicate_succ, List.cons_append]
    refine ⟨2^h*(3*u)-1, ?_, ih (3*u) (by positivity) r⟩
    rw [pow_succ, show 2^h*2*u=2*(2^h*u) by ring,
      show 2^h*(3*u)=3*(2^h*u) by ring]
    omega

private theorem bank_odds (h d : ℕ) :
    odds (List.replicate h true ++ List.replicate d false) = h := by
  have zero : ∀ j, odds (List.replicate j false)=0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simpa only [List.replicate_succ,odds] using ih
  induction h with
  | zero => simpa using zero d
  | succ h ih => simp only [List.replicate_succ,List.cons_append,odds,ih]

private theorem lower_bank_miss {B q : ℕ} (hB : 721≤B)
    (center : B ≡ 721 [MOD 3^q]) (size : B.log2 ≤ 216*q+1575)
    (miss : ∀ d≤216*q+1575, ¬ 3^q ∣ 2^d*721+1) :
    ¬TriplingExactWordDecision.Buys B B := by
  rintro ⟨d,h,u,y,up,yp,dy,ter,pay⟩
  by_cases small : h≤q
  · have source : y=2^h*u-1 := by omega
    have endp : 3^h*u-1=2^d*B := by omega
    have tail : Route (List.replicate d false) (3^h*u-1) B := by
      rw [endp]
      exact even_word B d
    have route := odd_prefix h u up tail
    rw [←source] at route
    exact center_excludes_paid_word (by decide) (by decide) hB center
      (by rw [bank_odds]; exact small) yp pay route
  · have db : 2^h ≤ B := by
      have h0 := Nat.le_mul_of_pos_right (2^h) up
      rw [←dy] at h0
      omega
    have hb := (Nat.le_log2 (show B ≠ 0 by omega)).mpr db
    have dh := (TriplingExactWordDecision.bounds (le_refl B) up yp dy ter pay).1
    have dvd : 3^q ∣ 2^d*B+1 :=
      (Nat.pow_dvd_pow 3 (by omega : q≤h)).trans ⟨u,ter.symm⟩
    have transfer := ((center.mul_left (2^d)).add_right 1).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr dvd)
    exact miss d (by omega) (Nat.modEq_zero_iff_dvd.mp transfer)

private theorem row_center_class (s : ℕ) :
    ∃ c, 16*c ≡ 79 [MOD 3^s] :=
  TriplingUniformTernaryWord.mul_class (by positivity)
    ((by decide : Nat.Coprime 3 16).pow_left s) 79

theorem cofinal_difference (N : ℕ) :
    ∃ k > N, TriplingMersenneSupport.S (10+144*k) ∧
      TriplingSymmetricResidual.test k=false ∧ fullPair k=true := by
  obtain ⟨q,hq,miss⟩ := unbounded_no_phase (144*N+10)
  have qbig : 2048≤q := (le_max_right _ _).trans hq
  have qN : 144*N+10≤q := (le_max_left _ _).trans hq
  let s := q-2
  let D := 36*s+332
  let Q := D+2
  let H := 4*Q
  obtain ⟨c,hc⟩ := row_center_class s
  obtain ⟨r,l,w,rc,ll,ul,paths⟩ := TriplingUniformOriginalArms.uniform_joint s c
  obtain ⟨k,v,vp,vc,eq,kr⟩ := TriplingSparseSymmetricSelection.bounded_lift D H r
  let B := 10+144*k
  have Bp : 0<B := by dsimp [B];omega
  have B6 : B+6=2^(H+4)*v := by
    rw [pow_add,show (2:ℕ)^4=16 by decide]
    calc B+6 = 16*(1+9*k) := by dsimp [B];ring
         _ = 16*(2^H*v) := congrArg (fun n => 16*n) eq.symm
         _ = 2^H*16*v := (Nat.mul_left_comm 16 (2^H) v).trans (Nat.mul_assoc _ _ _).symm
  have cls := (kr.of_dvd (Nat.pow_dvd_pow 3
    (show s≤D by dsimp [D];omega))).trans rc
  have cent : B ≡ 721 [MOD 3^q] := by
    have e : q=s+2 := by dsimp [s]; omega
    have modulus : (3:ℕ)^q = 9*3^s := by
      rw [e,pow_add,show (3:ℕ)^2=9 by decide]
      exact Nat.mul_comm _ _
    rw [modulus]
    have hh := ((((cls.mul_left 16).trans hc).mul_left' 9).add_left 10)
    change 10+144*k ≡ 721 [MOD 9*3^s]
    rw [show 10+144*k=10+9*(16*k) by ring]
    exact hh
  have lowmod : B%729=721 := by
    have dvd : 729 ∣ 3^q := by
      change 3^6 ∣ 3^q
      exact Nat.pow_dvd_pow 3 (by omega)
    have h := cent.of_dvd dvd
    exact (show B%729=721%729 from h).trans (by decide)
  have hv2 : v < 2^(2*Q) := by
    rw [pow_mul]
    exact vc.trans_le (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  have ub : B < 2^(H+4+2*Q) := calc
    _ < 2^(H+4)*v := by omega
    _ < 2^(H+4)*2^(2*Q) := Nat.mul_lt_mul_of_pos_left hv2 (by positivity)
    _ = _ := (pow_add 2 (H+4) (2*Q)).symm
  have rawSize := (Nat.log2_lt Bp.ne').mpr ub
  have size : B.log2 ≤ 216*q+1575 := by
    dsimp [H,Q,D,s] at rawSize
    omega
  have lp : (2:ℕ)^(H+3)≤B := by
    have large : 6≤(2:ℕ)^(H+3) := by
      have h := Nat.pow_le_pow_right (n:=2) (by decide) (show 3≤H+3 by omega)
      norm_num at h
      omega
    have fac := Nat.le_mul_of_pos_right ((2:ℕ)^(H+4)) vp
    rw [B6.symm,show H+4=H+3+1 by omega,pow_succ] at fac
    omega
  have lg := (Nat.le_log2 Bp.ne').mpr lp
  have huge := Nat.lt_pow_self (n:=H+3) (by decide : 1<2)
  have hQ : 6≤Q := by dsimp [Q,D];omega
  have Bcenter : 721≤B := by
    dsimp [H,Q,D,s] at huge
    omega
  have kN : N<k := by
    have h : H+3 < 10+144*k := huge.trans_le lp
    dsimp [H,Q,D,s] at h
    omega
  have physical : 2^(H+4)*v-6=B := by omega
  have sparse := LowerArmSparseMembership.sparse_member Q H v hQ le_rfl vp vc
    (by rw [physical]; exact lowmod)
  rw [physical] at sparse
  have live := LowerArmSparseMembership.source_survives Q H v le_rfl vp vc
  let n := 2^(H+1)*v-1
  have coord : B=8*n+2 := by
    have fact : 2^(H+4)*v=16*(2^H*v) := by
      rw [pow_add, show (2:ℕ)^4=16 by decide, Nat.mul_comm (2^H) 16, Nat.mul_assoc]
    have p : 0<2^H*v := by positivity
    dsimp [n]
    rw [pow_succ,show 2^H*2*v=2*(2^H*v) by ring]
    omega
  have nOdd : Odd n := by
    refine ⟨2^H*v-1,?_⟩
    have p : 0<2^H*v := by positivity
    dsimp [n]
    rw [pow_succ,show 2^H*2*v=2*(2^H*v) by ring]
    omega
  have fw := CofinalGenuineLowerRejection.row17311_forward_rejected coord nOdd live
  have old := TriplingGenuineSparseSymmetricResidual.old_rejects_of_lower_exclusions
    fw (lower_bank_miss Bcenter cent size miss)
  have lowmiss := clock_miss Bcenter cent (short_clock_le qbig size)
  have oldmiss : TriplingSymmetricResidual.test k=false := by
    change (TriplingShortAncestorResidual.extended k ||
      (TriplingShortAncestorResidual.search B (TriplingSymmetricResidual.clock B) B &&
        TriplingShortAncestorResidual.search B (TriplingSymmetricResidual.clock B) (9*B-1)))=false
    simp only [old,lowmiss,Bool.false_and,Bool.false_or]
  obtain ⟨⟨y,yp,py,lo⟩,⟨z,zp,pz,hi⟩⟩ := paths k kr
  have lenL : l.length≤B.log2+1 := by dsimp [H,Q,D,s] at lg;omega
  have lenU : w.length≤B.log2+1 := by dsimp [H,Q,D,s] at lg;omega
  refine ⟨k,kN,sparse,oldmiss,?_⟩
  apply Bool.and_eq_true_iff.mpr
  exact ⟨(TriplingShortAncestorResidual.search_iff ..).mpr
    ⟨y,l.length,yp,py.le,lenL,(itinerary lo).1⟩,
    (TriplingShortAncestorResidual.search_iff ..).mpr
    ⟨z,w.length,zp,pz.le,lenU,(itinerary hi).1⟩⟩

#print axioms cofinal_difference
#print axioms unbounded_no_phase

#print axioms clock_miss
#print axioms r4_iff_collatz

#print axioms center_excludes_paid_word
#print axioms step_at_sparse_of_wallet_labels
#print axioms word_of_iterate
end CollatzConjecture.TriplingFullHorizonResidual
