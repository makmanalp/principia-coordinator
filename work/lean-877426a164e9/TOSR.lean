import Collatz.Community.Ledger.TriplingResistantTwoBlockNative
import Collatz.Community.Ledger.OneFamilyReduction
import Collatz.Community.Ledger.OneFamilyBoundedRank

namespace CollatzConjecture.TriplingR3NativeAdapter
open Function
theorem labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (i x : ℕ) :
    P x ↔ P (shortcutStep^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
end CollatzConjecture.TriplingR3NativeAdapter

/-! Decide the full D^d I^h inverse bank at the original wallet, retaining
the actual natural endpoint and every admissible pair of clocks. -/
namespace CollatzConjecture.TriplingExactWordDecision
open Function

def Buys (B Z : ℕ) : Prop := ∃ (d h u y : ℕ), 0<u ∧ 0<y ∧
  y+1=2^h*u ∧ 3^h*u=2^d*Z+1 ∧ 196609*y≤B

/-- The price and the exact address force a finite search rectangle. -/
theorem bounds {B Z d h u y : ℕ} (base : B≤Z) (up : 0<u) (yp : 0<y)
    (dy : y+1=2^h*u) (ter : 3^h*u=2^d*Z+1) (fee : 196609*y≤B) :
    d<h ∧ h≤(B+1).log2 := by
  have low : y<B := by omega
  have wr : 2^h≤B+1 := by
    calc 2^h=2^h*1 := by simp
         _ ≤ 2^h*u := Nat.mul_le_mul_left _ up
         _ = y+1 := dy.symm
         _ ≤ _ := by omega
  have height : h≤(B+1).log2 := by
    by_contra! bad
    have back := (Nat.log2_lt (by omega : B+1≠0)).mp bad
    omega
  refine ⟨?_,height⟩
  by_contra! bad
  have growth : (4:ℕ)^h*Z < 4^h*(y+1) := calc
    _ = 2^h*(2^h*Z) := by rw [show (4:ℕ)=2*2 by decide,mul_pow];ring
    _ ≤ 2^h*(2^d*Z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bad))
    _ < 2^h*(2^d*Z+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 3^h*(y+1) := by rw [←ter,dy];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have := Nat.lt_of_mul_lt_mul_left growth
  omega

private def atPair (B Z d h : ℕ) : Bool :=
  let u := (2^d*Z+1)/3^h
  let y := 2^h*u-1
  decide (0<u ∧ 0<y ∧ y+1=2^h*u ∧ 3^h*u=2^d*Z+1 ∧ 196609*y≤B)

def bank (B Z : ℕ) : Bool :=
  (List.range ((B+1).log2+1)).any (fun d =>
    (List.range ((B+1).log2+1)).any (fun h => atPair B Z d h))

theorem bank_iff {B Z : ℕ} (base : B≤Z) : bank B Z=true ↔ Buys B Z := by
  simp only [bank,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨d,_,h,_,p⟩
    exact ⟨d,h,_,_,by simpa only [atPair,decide_eq_true_eq] using p⟩
  · rintro ⟨d,h,u,y,up,yp,dy,ter,fee⟩
    obtain ⟨dh,hb⟩ := bounds base up yp dy ter fee
    refine ⟨d,by omega,h,by omega,?_⟩
    have q : (2^d*Z+1)/3^h=u := by rw [←ter,Nat.mul_div_cancel_left _ (by positivity)]
    simp only [atPair,q,←dy,Nat.add_sub_cancel,decide_eq_true_eq]
    exact ⟨up,yp,trivial,ter,fee⟩

private theorem halves (d Z : ℕ) : shortcutStep^[d] (2^d*Z)=Z := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,iterate_succ_apply,show 2^d*2*Z=2*(2^d*Z) by ring]
    simpa [shortcutStep] using ih

theorem bank_orbit {B Z : ℕ} (p : Buys B Z) :
    ∃ y j : ℕ, 0<y ∧ 196609*y≤B ∧ shortcutStep^[j] y=Z := by
  obtain ⟨d,h,u,y,up,yp,dy,ter,fee⟩ := p
  have yi : y=2^h*u-1 := by omega
  have run := (ResistantTwoBlockNative.Price.odd_run_exact h u up).2
  change shortcutStep^[h] (2^h*u-1)=3^h*u-1 at run
  rw [←yi,ter,Nat.add_sub_cancel] at run
  exact ⟨y,d+h,yp,fee,by rw [iterate_add_apply,run,halves]⟩

def improved (k : ℕ) : Bool :=
  let B:=10+144*k
  (ResistantTwoBlockNative.forwardCheck B B || bank B B) &&
  (ResistantTwoBlockNative.forwardCheck B (9*B-1) || bank B (6*B-1))

private theorem pays_forward {B x : ℕ} (f : ResistantTwoBlockNative.forwardCheck B x=true) :
    ∃ u j, 0<u ∧ 196609*u≤B ∧ shortcutStep^[j] x=u := by
  simp only [ResistantTwoBlockNative.forwardCheck,List.any_eq_true,List.mem_range,decide_eq_true_eq] at f
  obtain ⟨j,_,u,b⟩:=f
  exact ⟨_,j,u,b,rfl⟩

theorem pays {k : ℕ} {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x))
    (earlier : ∀ j<k, P (10+144*j) ↔ P (9*(10+144*j)-1))
    (yes : improved k=true) : P (10+144*k) ↔ P (9*(10+144*k)-1) := by
  let B := 10+144*k
  have bp : 0<B := by dsimp [B];omega
  have budget {u : ℕ} (pu : 0<u) (fee : 196609*u≤B) : P u ↔ P 1 := by
    apply OneFamilyReduction.invariant_below_of_profile214 hp u _ u pu le_rfl
    exact fun j bound => earlier j (by dsimp [B] at fee;omega)
  have fwd {x : ℕ} (h : ResistantTwoBlockNative.forwardCheck B x=true) : P x↔P 1 := by
    obtain ⟨u,j,up,pay,orbit⟩ := pays_forward h
    exact (orbit ▸ TriplingR3NativeAdapter.labels hp j x).trans (budget up pay)
  have inv {x : ℕ} (b : B≤x) (h : bank B x=true) : P x↔P 1 := by
    obtain ⟨u,j,up,pay,orbit⟩ := bank_orbit ((bank_iff b).mp h)
    exact (orbit ▸ TriplingR3NativeAdapter.labels hp j u).symm.trans (budget up pay)
  change (_ && _)=true at yes
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp yes
  have l : P B↔P 1 := (Bool.or_eq_true_iff.mp lo).elim fwd (inv le_rfl)
  have r : P (9*B-1)↔P 1 := by
    rcases Bool.or_eq_true_iff.mp hi with f|b
    · exact fwd f
    · have last : shortcutStep (6*B-1)=9*B-1 := by
        rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega : ¬Even (6*B-1))];omega
      have eq := hp (6*B-1)
      rw [last] at eq
      exact eq.symm.trans (inv (by omega) b)
  exact l.trans r.symm

theorem collatz_iff_exact_residual : (∀ n,0<n→ReachesOne n) ↔
    ∀ k, improved k=false → (ReachesOne (10+144*k) ↔ ReachesOne (9*(10+144*k)-1)) := by
  rw [OneFamilyReduction.collatz_iff_profile214]
  refine ⟨fun all k _ => all k,?_⟩
  intro missed k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases flag : improved k with
    | false => exact missed k flag
    | true =>
      apply pays (earlier:=ih) (yes:=flag)
      intro n
      rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
      exact (shortcutReachesOne_step_iff n).symm

end CollatzConjecture.TriplingExactWordDecision

/-! Compare the lower forward orbit and arbitrary upper ancestors using the
same binary-length clock and the original wallet. Exact one-block successes
are retained. -/
namespace CollatzConjecture.TriplingShortAncestorResidual
open Function ResistantTwoBlockNative TriplingExactWordDecision

/-- A bounded search across every affordable starting value and every clock
through the original inclusive horizon; intermediate iterates have no
artificial bound. -/
def shortAncestor (B x : ℕ) : Bool :=
  (List.range (B/196609+1)).any (fun y =>
    (List.range (B.log2+2)).any (fun j => decide (0<y ∧ shortcutStep^[j] y=x)))

theorem shortAncestor_iff (B x : ℕ) : shortAncestor B x=true ↔
    ∃ y j : ℕ, 0<y ∧ 196609*y≤B ∧ j≤B.log2+1 ∧ shortcutStep^[j] y=x := by
  simp only [shortAncestor,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨y,cap,j,clock,yp,orbit⟩
    exact ⟨y,j,yp,by omega,by omega,orbit⟩
  · rintro ⟨y,j,yp,cap,clock,orbit⟩
    exact ⟨y,by omega,j,by omega,yp,orbit⟩

def extended (k : ℕ) : Bool :=
  let B := 10+144*k
  improved k || (forwardCheck B B && shortAncestor B (9*B-1))

theorem retains_original {k : ℕ} (old : improved k=true) : extended k=true := by
  simp [extended,old]

theorem pays {P : ℕ→Prop} {k : ℕ} (hp : ∀ n,P n↔P (shortcutStep n))
    (earlier : ∀ j<k,P (10+144*j)↔P (9*(10+144*j)-1)) (ok : extended k=true) :
    P (10+144*k)↔P (9*(10+144*k)-1) := by
  let B:=10+144*k
  change (_ || (forwardCheck B B && shortAncestor B (9*B-1)))=true at ok
  rcases Bool.or_eq_true_iff.mp ok with old|both
  · exact TriplingExactWordDecision.pays hp earlier old
  obtain ⟨fw,bw⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨j,_,pos,price⟩ := (by
    simpa only [forwardCheck,List.any_eq_true,List.mem_range,decide_eq_true_eq] using fw :
    ∃ j< B.log2+2, 0<shortcutStep^[j] B ∧ 196609*shortcutStep^[j] B≤B)
  obtain ⟨y,i,yp,cost,_,orbit⟩ := (shortAncestor_iff _ _).mp bw
  have budget {v : ℕ} (vp : 0<v) (cash : 196609*v≤B) : P v↔P 1 := by
    apply OneFamilyReduction.invariant_below_of_profile214 hp v _ v vp le_rfl
    exact fun t h => earlier t (by dsimp [B] at cash;omega)
  have lo := (TriplingR3NativeAdapter.labels hp j B).trans (budget pos price)
  have back := TriplingR3NativeAdapter.labels hp i y
  rw [orbit] at back
  exact lo.trans ((budget yp cost).symm.trans back)

theorem collatz_iff_extended_residual : (∀ n,0<n→ReachesOne n) ↔
    ∀ k, extended k=false → (ReachesOne (10+144*k)↔ReachesOne (9*(10+144*k)-1)) := by
  rw [OneFamilyReduction.collatz_iff_profile214]
  refine ⟨fun all k _ => all k,?_⟩
  intro missing k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases found : extended k with
    | false => exact missing k found
    | true =>
      apply pays (earlier:=ih) (ok:=found)
      intro n
      rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
      exact (shortcutReachesOne_step_iff n).symm


end CollatzConjecture.TriplingShortAncestorResidual

/-! The finite ancestor predicate also admits an implementation that only
examines actual inverse branches, independent of the size of the wallet. -/
namespace CollatzConjecture.TriplingShortAncestorResidual
open Function

private def paidNow (B x : ℕ) : Bool := decide (0<x ∧ 196609*x≤B)

def search (B : ℕ) (fuel x : ℕ) : Bool :=
  match fuel with
  | 0 => paidNow B x
  | t+1 =>
    paidNow B x || search B t (2*x) ||
      (decide (x%3=2) && search B t ((2*x-1)/3))

private theorem odd_back {x : ℕ} (phase : x%3=2) : shortcutStep ((2*x-1)/3)=x := by
  have h : ¬Even ((2*x-1)/3) := by rw [Nat.even_iff];omega
  rw [shortcutStep,ite_eq_right h]
  omega

private theorem inverse_cases {w x : ℕ} (h : shortcutStep w=x) :
    w=2*x ∨ x%3=2 ∧ w=(2*x-1)/3 := by
  by_cases even : Even w
  · left;rw [shortcutStep,if_pos even] at h;rw [Nat.even_iff] at even;omega
  · right;rw [shortcutStep,if_neg even] at h;rw [Nat.even_iff] at even
    exact ⟨by omega,by omega⟩

theorem search_iff (B t x : ℕ) : search B t x=true ↔
    ∃ y j : ℕ, 0<y ∧ 196609*y≤B ∧ j≤t ∧ shortcutStep^[j] y=x := by
  induction t generalizing x with
  | zero =>
    simp only [search,paidNow,decide_eq_true_eq]
    constructor
    · rintro ⟨yp,fee⟩;exact ⟨x,0,yp,fee,le_rfl,rfl⟩
    · rintro ⟨y,j,yp,fee,clk,orb⟩
      have eq : j=0 := by omega
      subst j
      simpa using orb ▸ And.intro yp fee
  | succ t ih =>
    simp only [search,Bool.or_eq_true,Bool.and_eq_true,paidNow,decide_eq_true_eq,ih]
    constructor
    · rintro ((⟨xp,fee⟩|⟨y,j,yp,fee,jt,eq⟩)|⟨ph,y,j,yp,fee,jt,eq⟩)
      · exact ⟨x,0,xp,fee,Nat.zero_le _,rfl⟩
      · exact ⟨y,j+1,yp,fee,by omega,by rw [iterate_succ_apply',eq];simp [shortcutStep]⟩
      · exact ⟨y,j+1,yp,fee,by omega,by rw [iterate_succ_apply',eq,odd_back ph]⟩
    · rintro ⟨y,j,yp,fee,clk,orb⟩
      cases j with
      | zero => exact .inl (.inl (by simpa using orb ▸ And.intro yp fee))
      | succ j =>
        rw [iterate_succ_apply'] at orb
        rcases inverse_cases orb with eq|⟨ph,eq⟩
        · exact .inl (.inr ⟨y,j,yp,fee,by omega,eq⟩)
        · exact .inr ⟨ph,y,j,yp,fee,by omega,eq⟩

theorem reverse_search_eq (B x : ℕ) : search B (B.log2+1) x=shortAncestor B x := by
  apply Bool.eq_iff_iff.mpr
  exact (search_iff ..).trans (shortAncestor_iff ..).symm

end CollatzConjecture.TriplingShortAncestorResidual

/-! Extend the original two-route test with an affordable ordinary ancestor
of each actual operand. The additional search runs on the input parent and
uses logarithmic depth in its bit length. -/
namespace CollatzConjecture.TriplingSymmetricResidual
open Function TriplingShortAncestorResidual

def clock (B : ℕ) := min (B.log2+1) (64*(B.log2.log2+8))

def pairSearch (k : ℕ) : Bool :=
  let B := 10+144*k
  search B (clock B) B && search B (clock B) (9*B-1)

def test (k : ℕ) : Bool := extended k || pairSearch k

theorem pair_step {k : ℕ} (ok : pairSearch k=true) {P : ℕ→Prop}
    (hp : ∀ x, P x↔P (shortcutStep x)) : OneFamilyBoundedRank.Step P k := by
  intro _ labels
  obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨y,i,yp,fee,_,path⟩ := (search_iff ..).mp low
  obtain ⟨z,j,zp,cost,_,route⟩ := (search_iff ..).mp high
  have l := TriplingR3NativeAdapter.labels hp i y
  have u := TriplingR3NativeAdapter.labels hp j z
  rw [path] at l
  rw [route] at u
  exact l.symm.trans ((labels y yp fee).trans ((labels z zp cost).symm.trans u))

theorem test_step {k : ℕ} (ok : test k=true) {P : ℕ→Prop}
    (hp : ∀ x,P x↔P (shortcutStep x)) : OneFamilyBoundedRank.Step P k := by
  obtain old|both := Bool.or_eq_true_iff.mp ok
  · intro earlier _
    exact TriplingShortAncestorResidual.pays hp earlier old
  · exact pair_step both hp

theorem residual_subset {k : ℕ} (miss : test k=false) : extended k=false := by
  cases e : extended k
  · rfl
  · simp [test,e] at miss

theorem collatz_iff_residual : (∀ n,0<n → ReachesOne n) ↔
    ∀ k, test k=false → (ReachesOne (10+144*k)↔ReachesOne (9*(10+144*k)-1)) := by
  rw [OneFamilyReduction.collatz_iff_profile214]
  refine ⟨fun h k _ => h k,?_⟩
  intro miss k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases flag : test k with
    | false => exact miss k flag
    | true =>
      have hp : ∀ x, ReachesOne x ↔ ReachesOne (shortcutStep x) := by
        intro x
        rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
        exact (shortcutReachesOne_step_iff x).symm
      apply test_step flag hp ih
      intro x xp fee
      apply OneFamilyReduction.invariant_below_of_profile214 hp x _ x xp le_rfl
      exact fun j hj => ih j (by omega)

end CollatzConjecture.TriplingSymmetricResidual
