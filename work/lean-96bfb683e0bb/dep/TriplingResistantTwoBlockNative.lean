import Mathlib
import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Community.Ledger.TriplingSparseLowerLabel
import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.OneFamilyBoundedRank

/-! An original funded two-block return at offset 14. This portable formulation
uses the project's original positive shortcut map, sparse request predicate and
bounded-rank step. The fresh Boolean forward test has the same meaning as the
hosted Prop test. Original construction, proof and attribution: Principia
n-ff109c8737. The bounded ternary unit construction follows @JulianJuan's
column argument. The lower payment uses the hosted clock-81 first-label theorem.
-/
namespace CollatzConjecture.ResistantTwoBlockNative
open Function

def forwardCheck (B x : ℕ) : Bool := (List.range (B.log2+2)).any fun i =>
  decide (0 < shortcutStep^[i] x ∧ 196609*shortcutStep^[i] x ≤ B)

theorem forwardCheck_true (B x : ℕ) : forwardCheck B x = true ↔
    ∃ i ≤ B.log2+1, 0 < shortcutStep^[i] x ∧ 196609*shortcutStep^[i] x ≤ B := by
  simp only [forwardCheck,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,rest⟩
    exact ⟨i,by omega,rest⟩
  · rintro ⟨i,hi,rest⟩
    exact ⟨i,by omega,rest⟩

def Buys (B Z : ℕ) : Prop := ∃ a h u y : ℕ, 0 < u ∧ 0 < y ∧
  y+1=2^h*u ∧ 3^h*u=2^a*Z+1 ∧ 196609*y ≤ B

private theorem labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (d x : ℕ) :
    P x ↔ P (shortcutStep^[d] x) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem iterate_positive {B : ℕ} (bp : 0 < B) (i : ℕ) : 0 < shortcutStep^[i] B := by
  have sl : 0 < shortcutSlope i B := by rw [shortcutSlope_eq_three_pow];positivity
  have bound := shortcutSlope_mul_le_shortcutIterate i B
  have pos := Nat.lt_of_lt_of_le (Nat.mul_pos sl bp) bound
  by_contra! zero
  rw [Nat.eq_zero_of_le_zero zero,Nat.mul_zero] at pos
  exact Nat.not_lt_zero _ pos

private theorem paid_lower {k m : ℕ} (enough : 77 ≤ m) (phase : 2^m ∣ 153+2187*k) :
    0 < shortcutStep^[81] (10+144*k) ∧ 196609*shortcutStep^[81] (10+144*k) < 10+144*k := by
  let B := 10+144*k
  let t := 17+243*k
  have shape : 27*B+2 = 16*t := by dsimp [B,t];ring
  have dx : 2^77 ∣ 9*t := by
    change 2^77 ∣ 9*(17+243*k)
    rw [show 9*(17+243*k)=153+2187*k by ring]
    exact (pow_dvd_pow 2 enough).trans phase
  have cop := (by decide : Nat.Coprime 2 9).pow_left 77
  have lower := (TriplingSparseLowerLabel.first_label B t shape (cop.dvd_of_dvd_mul_left dx)).1
  exact ⟨iterate_positive (Nat.add_pos_left (by decide : 0 < 10) _) 81,lower⟩

end CollatzConjecture.ResistantTwoBlockNative

namespace CollatzConjecture.ResistantTwoBlockNative.Funding
open Function

private theorem period_lift (n : ℕ) :
    ∃ w : ℕ, 4^(3^n) = 1+3^(n+1)*(1+3*w) := by
  induction n with
  | zero => exact ⟨0,by decide⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    let u := 1+3*w
    refine ⟨w+3^n*u^2+(3^n)^2*u^3,?_⟩
    rw [pow_succ 3 n, pow_mul, hw]
    dsimp [u]
    simp only [pow_succ]
    ring

/-- With one ternary digit of freedom, one of 1, f, f² finishes the lift. -/
private theorem choose_digit {A x y f w : ℕ} (ha : 3∣A)
    (old : x+1=A*y) (hf : f=1+A*(1+3*w)) :
    ∃ k : ℕ, k<3 ∧ 3*A ∣ f^k*x+1 := by
  let u := 1+3*w
  have hx : x%3=2 := by
    have hd : 3∣x+1 := old ▸ ha.trans (dvd_mul_right _ _)
    omega
  have hu : u%3=1 := by dsimp [u]; omega
  have ux : (u*x)%3=2 := by rw [Nat.mul_mod,hu,hx]
  have zero : (A*u^2*x)%3=0 :=
    Nat.mod_eq_zero_of_dvd (((ha.trans (dvd_mul_right _ _))).trans (dvd_mul_right _ _))
  have finish (k q : ℕ) (hq : f^k*x+1=A*q) (hd : 3∣q) : 3*A ∣ f^k*x+1 := by
    obtain ⟨c,ec⟩ := hd
    exact ⟨c,by rw [hq,ec]; ring⟩
  rcases (show y%3=0 ∨ y%3=1 ∨ y%3=2 by omega) with h|h|h
  · refine ⟨0,by decide,finish 0 y (by simpa using old) (Nat.dvd_of_mod_eq_zero h)⟩
  · refine ⟨1,by decide,finish 1 (y+u*x) ?_ ?_⟩
    · rw [pow_one,hf]
      dsimp [u]
      linear_combination old
    · apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,h,ux]
  · refine ⟨2,by decide,finish 2 (y+(u*x+u*x)+A*u^2*x) ?_ ?_⟩
    · rw [hf]
      dsimp [u]
      linear_combination old
    · apply Nat.dvd_of_mod_eq_zero
      have twice : (u*x+u*x)%3=1 := by rw [Nat.add_mod,ux]
      have total : (y+(u*x+u*x))%3=0 := by rw [Nat.add_mod,h,twice]
      rw [Nat.add_mod,total,zero]

private theorem bounded_lift (n Z : ℕ) (unit : ¬3∣Z) :
    ∃ a : ℕ, a<2*3^n ∧ 3^(n+1)∣2^a*Z+1 := by
  induction n with
  | zero =>
    have nz : Z%3≠0 := fun e => unit (Nat.dvd_of_mod_eq_zero e)
    by_cases h : Z%3=2
    · exact ⟨0,by decide,by change 3∣1*Z+1; omega⟩
    · exact ⟨1,by decide,by change 3∣2*Z+1; omega⟩
  | succ n ih =>
    obtain ⟨a,ha,y,hy⟩ := ih
    obtain ⟨w,hw⟩ := period_lift n
    have ha3 : 3 ∣ (3:ℕ)^(n+1) := by
      rw [pow_succ]
      exact dvd_mul_left _ _
    obtain ⟨k,hk,good⟩ := choose_digit ha3 hy hw
    refine ⟨a+2*3^n*k, ?_, ?_⟩
    · rw [pow_succ]
      have : 2*3^n*k ≤ 2*3^n*2 := Nat.mul_le_mul_left _ (by omega)
      omega
    · have eq : (2:ℕ)^(a+2*3^n*k)*Z = (4^(3^n))^k*(2^a*Z) := by
        rw [pow_add,pow_mul,pow_mul]
        ring
      rw [eq, pow_succ 3 (n+1), Nat.mul_comm ((3:ℕ)^(n+1)) 3]
      exact good

/-- Any ternary unit reaches −1 modulo 3^(s+2) before six full blocks
of length 3^s, with no assumption about its initial residue modulo nine. -/
theorem exists_coarse (s Z : ℕ) (unit : ¬3∣Z) :
    ∃ a : ℕ, a<6*3^s ∧ 3^(s+2)∣2^a*Z+1 := by
  obtain ⟨a,ha,ok⟩ := bounded_lift (s+1) Z unit
  rw [pow_succ] at ha
  exact ⟨a,by omega,ok⟩

end CollatzConjecture.ResistantTwoBlockNative.Funding

namespace CollatzConjecture.ResistantTwoBlockNative.Single
open Function

theorem ternary_order_lower {j n : ℕ} (np : 0<n) (h : 2^n≡1 [MOD 3^(j+1)]) : 3^j∣n := by
  have sq := h.pow 2
  rw [←pow_mul,Nat.mul_comm n 2,pow_mul,one_pow] at sq
  change 4^n≡1 [MOD 3^(j+1)] at sq
  have val : 0<4^n-1 := by
    have := Nat.pow_lt_pow_left (by decide : 1<4) np.ne'
    simpa using Nat.sub_pos_of_lt this
  have part := Nat.ModEq.sub_right (show 1 ≤ 4^n by omega) (le_refl 1) sq
  have d : 3^(j+1) ∣ 4^n-1 := Nat.modEq_zero_iff_dvd.mp (by simpa using part)
  have lte := Nat.multiplicity_pow_sub_pow (p:=3) (x:=4) (y:=1) (by decide) (by decide)
    (by decide) (by decide) np.ne'
  have core : multiplicity (3:ℕ) 3=1 := by
    have one := (Nat.pow_dvd_iff_le_multiplicity (by decide : 3≠1) (by decide : 3≠0)).mp
      (by decide : 3^1∣3)
    have no : ¬ (2 ≤ multiplicity (3:ℕ) 3) := fun e => (by decide : ¬3^2∣3)
      ((Nat.pow_dvd_iff_le_multiplicity (by decide) (by decide)).mpr e)
    omega
  have valEq : multiplicity (3:ℕ) (4^n-1)=1+multiplicity 3 n := by simpa only [one_pow,show (4:ℕ)-1=3 by decide,core] using lte
  have bound := (Nat.pow_dvd_iff_le_multiplicity (by decide : 3≠1) val.ne').mp d
  rw [valEq] at bound
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 3≠1) np.ne').mpr (by omega)

theorem length_bounds {B A H y u : ℕ} (bp : 0 < B) (up : 0 < u) (yp : 0 < y)
    (dy : y+1=2^H*u) (ter : 3^H*u=2^A*(6*B-1)+1) (cash : 196609*y ≤ B) :
    A < H ∧ 5 ≤ H ∧ H ≤ (B+1).log2 := by
  have yb : y ≤ B := by omega
  have hpow : 2^H ≤ y+1 := by rw [dy]; exact Nat.le_mul_of_pos_right _ up
  have budget := (Nat.le_log2 (by omega : B+1≠0)).mpr (hpow.trans (by omega : y+1≤B+1))
  have urel : u ≤ y+1 := by rw [dy]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have zle : 6*B-1 ≤ 2^A*(6*B-1) := Nat.le_mul_of_pos_left _ (by positivity)
  have minH : 5 ≤ H := by
    by_contra! small
    have height : 3^H ≤ 81 := Nat.pow_le_pow_right (by decide) (show H ≤ 4 by omega)
    have cheap := (Nat.mul_le_mul_right u height).trans (Nat.mul_le_mul_left 81 urel)
    omega
  refine ⟨?_,minH,budget⟩
  by_contra! hi
  have den : 3^H ≤ 2^H*2^A := by
    calc 3^H ≤ (2*2)^H := Nat.pow_le_pow_left (by decide) _
         _ = 2^H*2^H := mul_pow .. 
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)
  have cmp : 3^H*(6*B-1) ≤ 3^H*(y+1) := by
    calc 3^H*(6*B-1) ≤ (2^H*2^A)*(6*B-1) := Nat.mul_le_mul_right _ den
         _ ≤ 2^H*(2^A*(6*B-1)+1) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
         _ = _ := by rw [←ter,dy]; ring
  have := Nat.le_of_mul_le_mul_left cmp (by positivity)
  omega

private theorem exponential_gap {j : ℕ} (lo : 4 ≤ j) : j+16 ≤ 3^j := by
  induction j,lo using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; omega

/-- Every exact upper-word congruence at a power-of-two center forces
the corresponding pure power of three to divide the exponent displacement. -/
theorem order_constraint {Z d c A H : ℕ} (phase : 3^d ∣ Z+2^c)
    (hit : 3^H ∣ 2^A*Z+1) : 3^(min d H-1) ∣ A+c := by
  let b := min d H
  by_cases bz : b=0
  · change 3^(b-1) ∣ A+c
    simp [bz]
  by_cases nz : A+c=0
  · simp [nz]
  have anti : 3^b ∣ Z+2^c := (pow_dvd_pow 3 (Nat.min_le_left ..)).trans phase
  have old : 3^b ∣ 2^A*Z+1 := (pow_dvd_pow 3 (Nat.min_le_right ..)).trans hit
  have mix := ((Nat.modEq_zero_iff_dvd.mpr anti).mul_left (2^A)).trans
    (show 2^A*0 ≡ 2^A*Z+1 [MOD 3^b] by rw [Nat.mul_zero]; exact (Nat.modEq_zero_iff_dvd.mpr old).symm)
  rw [Nat.mul_add, ←pow_add] at mix
  have clean := Nat.ModEq.add_left_cancel' (2^A*Z) mix
  exact ternary_order_lower (j:=b-1) (by omega)
    (by rw [Nat.sub_add_cancel (by omega : 1≤b)]; exact clean)
theorem excludes_at_exponent {B s A H y u : ℕ} (bp : 0 < B)
    (phase : 3^(s+3) ∣ (6*B-1)+2^14) (bound : A+14 < 3^(s+2))
    (up : 0 < u) (yp : 0 < y) (dy : y+1=2^H*u)
    (ter : 3^H*u=2^A*(6*B-1)+1) : ¬ 196609*y ≤ B := by
  intro cash
  obtain ⟨AH,hh,_⟩ := length_bounds bp up yp dy ter cash
  have dv := order_constraint phase (show 3^H ∣ 2^A*(6*B-1)+1 from ⟨u,ter.symm⟩)
  have need := Nat.le_of_dvd (by omega : 0 < A+14) dv
  by_cases left : s+3 ≤ H
  · rw [Nat.min_eq_left left,show s+3-1=s+2 by omega] at need
    omega
  · rw [Nat.min_eq_right (by omega)] at need
    have wide := exponential_gap (by omega : 4 ≤ H-1)
    omega

/-- On the offset-14 anti-phase no single legal upper word with a positive
endpoint can cost at most B, at any exponents A,H. -/
theorem excludes {B s A H y u : ℕ} (bp : 0 < B) (phase : 3^(s+3) ∣ (6*B-1)+2^14)
    (size : (B+1).log2+14 < 3^(s+2)) (up : 0 < u) (yp : 0 < y)
    (dy : y+1=2^H*u) (ter : 3^H*u=2^A*(6*B-1)+1) : ¬ 196609*y ≤ B := by
  intro cash
  obtain ⟨AH,_,hlen⟩ := length_bounds bp up yp dy ter cash
  exact excludes_at_exponent bp phase (by omega) up yp dy ter cash

end CollatzConjecture.ResistantTwoBlockNative.Single

namespace CollatzConjecture.ResistantTwoBlockNative.Price
open Function

theorem odd_run_exact (r w : ℕ) (positive : 0<w) :
    AllOddShortcutPrefix r (2^r*w-1) ∧
      shortcutStep^[r] (2^r*w-1)=3^r*w-1 := by
  have hp : 0<(2:ℕ)^r*w := by positivity
  have plus : 2^r*w-1+1=2^r*w := by omega
  have run := allOddShortcutPrefix_of_dvd_add_one (F:=r) (n:=2^r*w-1)
    (by rw [plus]; exact dvd_mul_right _ _)
  have eq := shortcutIterate_add_one_of_allOdd run
  rw [plus] at eq
  have ans : shortcutStep^[r] (2^r*w-1)+1=3^r*w := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^r)
    rw [eq]; ring
  exact ⟨run,by omega⟩

theorem sufficient_gain {D H : ℕ} (room : 2*D+35≤H) :
    196609*6*2^D*2^H≤3^H := by
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le room
  rw [hr,pow_add 2 (2*D+35) r,pow_add 3 (2*D+35) r,
    pow_add 2 (2*D) 35,pow_add 3 (2*D) 35]
  have fixed : 196609*6*2^35≤(3:ℕ)^35 := by decide
  have var : (2:ℕ)^D*2^(2*D)≤3^(2*D) := by
    rw [pow_mul,pow_mul,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  convert Nat.mul_le_mul (Nat.mul_le_mul fixed var)
    (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) r) using 1 <;> ring


private theorem halves (d n : ℕ) : shortcutStep^[d] (2^d*n)=n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, iterate_succ_apply, show 2^d*2*n=2*(2^d*n) by ring]
    simpa [shortcutStep] using ih

private theorem block {d h u x z : ℕ} (ter : 3^h*u=2^d*z+1)
    (dy : x+1=2^h*u) : shortcutStep^[h+d] x=z := by
  have up : 0<u := by
    cases u with
    | zero => simp at ter
    | succ u => exact Nat.succ_pos u
  have shift := (odd_run_exact h u up).2
  rw [←dy, Nat.add_sub_cancel, ter, Nat.add_sub_cancel] at shift
  rw [Nat.add_comm h d, iterate_add_apply, shift, halves]

/-- The first inverse block may grow freely. A long enough final odd
inverse block funds the composed route at the initial parent's wallet. -/
theorem paid_route {B a h b J u X v y : ℕ} (bp : 0 < B)
    (ter₁ : 3^h*u=2^a*(6*B-1)+1) (dy₁ : X+1=2^h*u)
    (ter₂ : 3^J*v=2^b*X+1) (dy₂ : y+1=2^J*v)
    (room : 2*(a+b)+35 ≤ J) :
    0 < y ∧ 196609*y < B ∧ shortcutStep^[J+b+h+a+1] y=9*B-1 := by
  have positive : 0<v := by
    cases v with
    | zero => simp at ter₂
    | succ v => exact Nat.succ_pos v
  have twice : 2 ≤ 2^J := by
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤J)
  have large : 2 ≤ y+1 := by
    rw [dy₂]
    exact twice.trans (by simpa using Nat.mul_le_mul_left (2^J) positive)
  have zz : 6*B-1+1=6*B := Nat.sub_add_cancel (Nat.mul_pos (by decide) bp)
  have xBound : X+1 ≤ 2^a*(6*B) := calc
    X+1 = 2^h*u := dy₁
    _ ≤ 3^h*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2^a*(6*B-1)+1 := ter₁
    _ ≤ 2^a*(6*B-1)+2^a := Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity)) _
    _ = 2^a*(6*B) := by rw [←Nat.mul_succ];exact congrArg (fun z : ℕ => 2^a*z) zz
  have cap : 2^b*X+1 ≤ (2^(a+b))*(6*B) := calc
    _ ≤ 2^b*X+2^b := Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity)) _
    _ = 2^b*(X+1) := by ring
    _ ≤ 2^b*(2^a*(6*B)) := Nat.mul_le_mul_left _ xBound
    _ = _ := by rw [pow_add];ring
  have gain := sufficient_gain room
  have price : 196609*(y+1)≤B := by
    apply Nat.le_of_mul_le_mul_left (c:=3^J) _ (by positivity)
    calc 3^J*(196609*(y+1)) = (196609*2^J)*(3^J*v) := by rw [dy₂];ring
         _ ≤ (196609*2^J)*(2^(a+b)*(6*B)) :=
           Nat.mul_le_mul_left _ (ter₂.trans_le cap)
         _ = (196609*6*2^(a+b)*2^J)*B := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ gain
  have f := block ter₂ dy₂
  have g := block ter₁ dy₁
  have last : shortcutStep (6*B-1)=9*B-1 := by
    have odd : ¬Even (6*B-1) := by rw [Nat.even_iff];omega
    rw [shortcutStep,ite_eq_right odd]
    omega
  refine ⟨by omega,by omega,?_⟩
  rw [iterate_succ_apply',show J+b+h+a=(h+a)+(J+b) by omega,iterate_add_apply,f,g,last]

end CollatzConjecture.ResistantTwoBlockNative.Price

namespace CollatzConjecture.ResistantTwoBlockNative.Coarse
open Function

/-- Magnitude after the first four inverse odd letters at -2^14. -/
def v : ℕ := 1+16*((2^162-1)/81)

private theorem unit : v%3=1 := by decide +kernel
private theorem v_eq : 81*v+16=16*2^162+81 := by decide +kernel

def coeff (b : ℕ) := 2^(b+152)
def leftC (b : ℕ) := 16*2^b+81
def rightC (b : ℕ) := 81*2^b

def proxy (n : ℕ) := (3^(n+6)-1)*2^14

theorem proxy_dvd (n : ℕ) : 3^(n+6) ∣ proxy n+2^14 := by
  refine ⟨2^14,?_⟩
  unfold proxy
  have q : 3^(n+6)-1+1=3^(n+6) := Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))
  rw [←q]
  simp only [Nat.add_sub_cancel]
  ring

private theorem unit_inverse (n : ℕ) : ∃ b < 6*3^n, 2^b*v ≡ 1 [MOD 3^(n+2)] := by
  let Q := 3^(n+2)
  have div : 3∣Q := dvd_pow_self 3 (by omega : n+2 ≠ 0)
  have pos : 0<Q := by dsimp [Q];positivity
  have sub : Q-1+1=Q := Nat.sub_add_cancel pos
  have nz : ¬3∣(Q-1)*v := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with dv|dv
    · omega
    · have eq := Nat.mod_eq_zero_of_dvd dv
      rw [unit] at eq;omega
  obtain ⟨b,bd,hit⟩ := Funding.exists_coarse n ((Q-1)*v) nz
  refine ⟨b,bd,?_⟩
  let l:=2^b*((Q-1)*v)
  have full : Q∣l+2^b*v := by
    refine ⟨2^b*v,?_⟩
    dsimp [l]
    calc
      _ = (Q-1+1)*(2^b*v) := by ring
      _ = _ := by rw [sub]
  exact Nat.ModEq.add_left_cancel' l ((Nat.modEq_zero_iff_dvd.mpr full).trans (Nat.modEq_zero_iff_dvd.mpr hit).symm)

theorem coarse (n : ℕ) : ∃ b < 6*3^n,
    coeff b*(proxy n)+leftC b ≡ rightC b [MOD 3^(n+6)] := by
  obtain ⟨b,bd,p⟩ := unit_inverse n
  refine ⟨b,bd,?_⟩
  have scaled : 81*(2^b*v) ≡ 81 [MOD 3^(n+6)] := by
    have e : 81*3^(n+2)=3^(n+6) := by rw [show n+6=(n+2)+4 by omega,pow_add];ring
    simpa only [e,Nat.mul_one] using p.mul_left' 81
  have q := (Nat.modEq_zero_iff_dvd.mpr (proxy_dvd n)).mul_left (coeff b)
  have ident : rightC b+coeff b*2^14=81*(2^b*v)+16*2^b := by
    unfold rightC coeff;rw [pow_add 2 b 152]
    have hh := congrArg (fun x : ℕ => 2^b*x) v_eq
    dsimp at hh
    nlinarith only [hh]
  apply Nat.ModEq.add_right_cancel' (coeff b*2^14)
  calc coeff b*proxy n+leftC b+coeff b*2^14 =
      coeff b*(proxy n+2^14)+leftC b := by ring
       _ ≡ 0+leftC b [MOD 3^(n+6)] := by simpa only [Nat.mul_zero] using q.add_right (leftC b)
       _ = 81+16*2^b := by simp [leftC,Nat.add_comm]
       _ ≡ _ [MOD 3^(n+6)] := by rw [ident];exact scaled.symm.add_right _

theorem first_valid {Z n : ℕ} (hc : 3^(n+6)∣Z+2^14) : 81∣2^148*Z+1 := by
  have h : 81∣Z+2^14 := (pow_dvd_pow 3 (by omega : 4 ≤ n+6)).trans hc
  have m := (Nat.modEq_zero_iff_dvd.mpr h).mul_left (2^148)
  have ref : (2:ℕ)^148*2^14 ≡ 1 [MOD 81] := by decide +kernel
  rw [Nat.mul_add,Nat.mul_zero] at m
  exact Nat.modEq_zero_iff_dvd.mp ((ref.add_left _).symm.trans m)

/-- Clearing the four exact divisions converts the second congruence to
an affine congruence in the unmodified physical operand Z. -/
theorem second_valid {Z X u b J : ℕ} (t : 81*u=2^148*Z+1) (d : X+1=16*u)
    (fine : coeff b*Z+leftC b ≡ rightC b [MOD 3^(J+4)]) :
    3^J∣2^b*X+1 := by
  have cp : coeff b*Z+leftC b=(81*(2^b*X+1))+rightC b := by
    unfold coeff leftC rightC;rw [pow_add 2 b 152]
    have t' := congrArg (fun n : ℕ => (16*2^b)*n) t
    have d' := congrArg (fun n : ℕ => (81*2^b)*n) d
    dsimp at t' d'
    nlinarith only [t',d']
  rw [cp] at fine
  have z : 81*(2^b*X+1) ≡ 0 [MOD 3^(J+4)] := Nat.ModEq.add_right_cancel' (rightC b) (by simpa using fine)
  have dv := Nat.modEq_zero_iff_dvd.mp z
  rw [pow_add,Nat.mul_comm (3^J)] at dv
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<81) dv

end CollatzConjecture.ResistantTwoBlockNative.Coarse

namespace CollatzConjecture.ResistantTwoBlockNative.Binary
open Function

private theorem ordinary_lower (i n : ℕ) : n ≤ 2^i*shortcutStep^[i] n := by
  have slope : 1 ≤ shortcutSlope i n := by rw [shortcutSlope_eq_three_pow];exact Nat.succ_le_of_lt (by positivity)
  exact (show n ≤ shortcutSlope i n*n by simpa using Nat.mul_le_mul_right n slope).trans (shortcutSlope_mul_le_shortcutIterate i n)

theorem block_stays {m j n B : ℕ} (phase : 2^m∣n+1) (np : B ≤ n)
    (gain : 2^j*2^m ≤ 3^m) {i : ℕ} (limit : i ≤ m+j) : B ≤ shortcutStep^[i] n := by
  have exact_run {t : ℕ} (st : t ≤ m) : 2^t*(shortcutStep^[t] n+1)=3^t*(n+1) :=
    shortcutIterate_add_one_of_allOdd (allOddShortcutPrefix_of_dvd_add_one ((pow_dvd_pow 2 st).trans phase))
  by_cases early : i ≤ m
  · have keep : n+1 ≤ shortcutStep^[i] n+1 := Nat.le_of_mul_le_mul_left (c:=2^i)
      ((Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_left (by decide : 2≤3) i)).trans_eq (exact_run early).symm) (by positivity)
    omega
  · have stop := exact_run (le_refl m)
    let y := shortcutStep^[m] n
    have val : 2^j*(n+1) ≤ y+1 := by
      apply Nat.le_of_mul_le_mul_left (c:=2^m) _ (by positivity)
      calc 2^m*(2^j*(n+1)) = (2^j*2^m)*(n+1) := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ gain
           _ = _ := stop.symm
    rw [Nat.mul_add,Nat.mul_one] at val
    have pos : 0<(2:ℕ)^j := by positivity
    have zy : 2^j*n ≤ y := by omega
    obtain ⟨q,id⟩ := Nat.exists_eq_add_of_le (le_of_not_ge early)
    have qj : q ≤ j := by omega
    have low := ordinary_lower q y
    have canc : 2^q*B ≤ 2^q*shortcutStep^[q] y :=
      ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) qj) np).trans zy).trans low
    have done := Nat.le_of_mul_le_mul_left canc (by positivity : 0<2^q)
    rw [id,Nat.add_comm m q,iterate_add_apply];exact done

theorem surplus {m j : ℕ} (space : 2*j ≤ m) : 2^j*2^m ≤ 3^m := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le space
  rw [pow_add,pow_add,pow_mul,pow_mul]
  calc 2^j*((2^2)^j*2^t) = (2*(2^2))^j*2^t := by rw [mul_pow];ring
       _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

end CollatzConjecture.ResistantTwoBlockNative.Binary

namespace CollatzConjecture.ResistantTwoBlockNative.Linear
open Function

open Binary


private theorem affine_surject {U C R M : ℕ} (unit : Nat.Coprime U M) (pos : 0<M) :
    ∃ w, U*w+C ≡ R [MOD M] := by
  obtain ⟨z,za,zm⟩ := Nat.chineseRemainder unit 0 (R+(M-1)*C)
  obtain ⟨w,eq⟩ := Nat.modEq_zero_iff_dvd.mp za
  have tail : (M-1)*C+C=M*C := by rw [←Nat.succ_mul,show (M-1).succ=M by omega]
  rw [eq] at zm
  have mzero : M*C ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M C)
  refine ⟨w,(zm.add_right C).trans ?_⟩
  rw [Nat.add_assoc,tail]
  simpa only [Nat.add_zero] using mzero.add_left R

theorem linear_cancel {U C a b e : ℕ} (unit : Nat.Coprime U 3)
    (same : U*a+C ≡ U*b+C [MOD 3^e]) : a ≡ b [MOD 3^e] :=
  Nat.ModEq.cancel_left_of_coprime (unit.pow_right e).symm
    (Nat.ModEq.add_right_cancel' C same)

theorem linear_solve {e L U C R z0 : ℕ} (le : e≤L) (unit : Nat.Coprime U 3)
    (coarse : U*z0+C ≡ R [MOD 3^e]) :
    ∃ w, w ≡ z0 [MOD 3^e] ∧ U*w+C ≡ R [MOD 3^L] := by
  obtain ⟨w,hit⟩ := affine_surject (C:=C) (R:=R) (unit.pow_right L) (by positivity)
  exact ⟨w,linear_cancel unit ((hit.of_dvd (pow_dvd_pow 3 le)).trans coarse.symm),hit⟩

private theorem shell_crt (s m kb : ℕ) : ∃ k, 2^m*3^s ≤ k ∧ k<2*(2^m*3^s) ∧
    2^m∣153+2187*k ∧ k ≡ kb [MOD 3^s] := by
  obtain ⟨a,da⟩ := affine_surject (C:=153) (R:=0)
    ((by decide : Nat.Coprime 2187 2).pow_right m) (by positivity)
  have cop := ((by decide : Nat.Coprime 2 3).pow_left m).pow_right s
  obtain ⟨z,za,zb⟩ := Nat.chineseRemainder cop a kb
  let M := 2^m*3^s
  let k := M+z%M
  have mod : k ≡ z [MOD M] := by change (M+z%M)%M=z%M;rw [Nat.add_mod_left,Nat.mod_mod]
  have ka := (mod.of_dvd (dvd_mul_right _ _)).trans za
  have kb' := (mod.of_dvd (dvd_mul_left _ _)).trans zb
  have below := Nat.mod_lt z (show 0<M by dsimp [M];positivity)
  refine ⟨k,Nat.le_add_right ..,?_,?_,kb'⟩
  · change M+z%M<2*M;omega
  · rw [Nat.add_comm];exact Nat.modEq_zero_iff_dvd.mp (((ka.mul_left 2187).add_right 153).trans da)

private theorem physical_parameter (s z : ℕ) (hz : z ≡ 59 [MOD 27]) :
    ∃ b : ℕ, ∀ k : ℕ, k ≡ b [MOD 3^s] →
       (6*(10+144*k)-1) ≡ z [MOD 3^(s+3)] := by
  let M := 3^(s+3)
  have Mm : 27∣M := by exact pow_dvd_pow 3 (by omega : 3 ≤ s+3)
  have one : 0<M := by dsimp [M];positivity
  have shift : z+M*59 ≡ z [MOD M] := by
    simpa only [Nat.add_zero] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M 59)).add_left z
  have big : 59≤z+M*59 := by
    have hi := Nat.mul_le_mul_right 59 one
    omega
  obtain ⟨x,hx⟩ := (Nat.modEq_iff_exists_eq_add big).mp ((shift.of_dvd Mm).trans hz).symm
  obtain ⟨b,root⟩ := affine_surject (C:=0) (R:=x)
    ((by decide : Nat.Coprime 32 3).pow_right s) (by positivity)
  simp only [Nat.add_zero] at root
  refine ⟨b,fun k hk => ?_⟩
  have v := ((((hk.mul_left 32).trans root).mul_left' 27).add_left 59)
  rw [show 27*3^s=M by dsimp [M];rw [pow_add];ring] at v
  have lin : 6*(10+144*k)-1=59+27*(32*k) := by omega
  rw [lin]
  exact v.trans (hx ▸ shift)
private theorem physical_four (k : ℕ) : shortcutStep^[4] (89+1296*k)=152+2187*k := by
  rw [show 1296*k=2^4*(81*k) by ring,shortcutIterate_add_pow,
    show shortcutStep^[4] 89=152 by decide,show shortcutSlope 4 89=27 by decide];ring

private theorem before_four (k i : ℕ) (im : i<4) : 10+144*k ≤ shortcutStep^[i] (89+1296*k) := by
  interval_cases i
  · change 10+144*k≤89+1296*k;omega
  · rw [show 1296*k=2^1*(648*k) by ring,shortcutIterate_add_pow,
      show shortcutStep^[1] 89=134 by decide,show shortcutSlope 1 89=3 by decide];omega
  · rw [show 1296*k=2^2*(324*k) by ring,shortcutIterate_add_pow,
      show shortcutStep^[2] 89=67 by decide,show shortcutSlope 2 89=3 by decide];omega
  · rw [show 1296*k=2^3*(162*k) by ring,shortcutIterate_add_pow,
      show shortcutStep^[3] 89=101 by decide,show shortcutSlope 3 89=9 by decide];omega

theorem physical_at_residue (s z : ℕ) (hs : 43 ≤ s) (hz : z ≡ 59 [MOD 27]) :
    ∃ k : ℕ, 2^(4*s+128)*3^s≤k ∧ k<2*(2^(4*s+128)*3^s) ∧
      2^(4*s+128)∣153+2187*k ∧ s<k ∧ 2^256∣153+2187*k ∧
      (6*(10+144*k)-1) ≡ z [MOD 3^(s+3)] ∧
      (6*(10+144*k)).log2 < 6*s+144 ∧ forwardCheck (10+144*k) (9*(10+144*k)-1)=false := by
  let m := 4*s+128
  let j := 2*s+16
  have room : 2*j ≤ m := by dsimp [j,m];omega
  obtain ⟨kb,residue⟩ := physical_parameter s z hz
  obtain ⟨k,kl,ku,phase,congr⟩ := shell_crt s m kb
  let B := 10+144*k
  have bp : 0<B := by dsimp [B];omega
  have kt : s<k := by
    have exp := Nat.lt_pow_self (n:=s) (by decide : 1<3)
    have kms : 3^s ≤ 2^m*3^s := by simpa using Nat.mul_le_mul_right (3^s) (show 1≤(2:ℕ)^m from Nat.succ_le_of_lt (by positivity))
    omega
  have cap : 6*B < 2^(m+j) := by
    have qpos : 0<2^m*3^s := by positivity
    have maj : 6*B < 65536*(2^m*3^s) := by dsimp [B];omega
    have ins : 3^s ≤ 2^(2*s) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
    calc 6*B < _ := maj
         _ ≤ 65536*(2^m*2^(2*s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ins)
         _ = 2^(m+j) := by dsimp [j];rw [pow_add,pow_add];ring
  have length : B.log2+1 ≤ m+j := by
    have lb : B<2^(m+j) := (by omega : B ≤ 6*B).trans_lt cap
    have := (Nat.log2_lt bp.ne').mpr lb;omega
  have upfail : forwardCheck B (9*B-1)=false := by
    apply Bool.eq_false_iff.mpr
    intro good
    obtain ⟨i,bound,_,paid⟩ := (by simpa only [forwardCheck,List.any_eq_true,List.mem_range,decide_eq_true_eq] using good :
      ∃ i, i<B.log2+2 ∧ 0<shortcutStep^[i] (9*B-1) ∧ 196609*shortcutStep^[i] (9*B-1)≤B)
    have rep : 9*B-1=89+1296*k := by dsimp [B];omega
    rw [rep] at paid
    have holds : B ≤ shortcutStep^[i] (89+1296*k) := by
      by_cases early : i<4
      · exact before_four k i early
      · obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le (le_of_not_gt early)
        rw [eq,Nat.add_comm 4 t,iterate_add_apply,physical_four]
        exact block_stays (n:=152+2187*k) (by simpa [Nat.add_right_comm] using phase)
          (by dsimp [B];omega) (surplus room) (by omega)
    omega
  have bin : 2^256∣153+2187*k := (pow_dvd_pow 2 (show 256 ≤ m by dsimp [m];omega)).trans phase
  have ll := (Nat.log2_lt (Nat.mul_ne_zero (by decide : 6≠0) bp.ne')).mpr cap
  have jTotal : m+j=6*s+144 := by dsimp [m,j];ring
  have logBound : (6*B).log2 < 6*s+144 := ll.trans_eq jTotal
  exact ⟨k,kl,ku,phase,kt,bin,residue k congr,logBound,upfail⟩

end CollatzConjecture.ResistantTwoBlockNative.Linear

namespace CollatzConjecture.ResistantTwoBlockNative.Necessary
open Function

abbrev shadow := Coarse.v

theorem shadow_identity : 81*shadow+16=81+16*(2^162) := by decide +kernel

private theorem relative_price {B u X : ℕ} (bp : 0<B)
    (ter : 3^4*u=2^148*(6*B-1)+1) (dy : X+1=16*u) :
    2*B*shadow < 196609*X := by
  have hu : 0<u := by cases u with | zero => simp at ter | succ u => exact Nat.succ_pos u
  have low : 5*B ≤ 6*B-1 := by clear dy ter hu; omega
  have ge : 2^148*(5*B) ≤ 2^148*(6*B-1) := Nat.mul_le_mul_left _ low
  have px : 15*u≤X := by clear bp ter low ge;omega
  have eq : 81*u=2^148*(6*B-1)+1 := ter
  have sep : 2*shadow*81<196609*75*2^148 := by decide +kernel
  have scaled := Nat.mul_lt_mul_of_pos_right sep bp
  have lhs : 2*B*shadow*81<196609*75*2^148*B := by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using scaled
  have mid : 196609*75*2^148*B ≤ 196609*X*81 := by
    calc
      _ = (196609*15)*(2^148*(5*B)) := by ring
      _ ≤ (196609*15)*(81*u) := Nat.mul_le_mul_left _ (ge.trans (by rw [eq]; exact Nat.le_succ _))
      _ = (196609*81)*(15*u) := by ring
      _ ≤ (196609*81)*X := Nat.mul_le_mul_left _ px
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right (lhs.trans_le mid)

theorem retained_precision {B u X n : ℕ}
    (ter : 3^4*u=2^148*(6*B-1)+1) (dy : X+1=16*u)
    (anti : 3^(n+4) ∣ (6*B-1)+2^14) : 3^n∣X+shadow := by
  obtain ⟨q,hq⟩ := anti
  refine ⟨(16*2^148)*q,?_⟩
  have e : 81*(X+shadow)=(16*2^148)*((6*B-1)+2^14) := by
    have four : 81*u=2^148*(6*B-1)+1 := ter
    have fixed := shadow_identity
    norm_num at fixed four ⊢
    nlinarith only [fixed,four,dy]
  rw [hq,pow_add] at e
  change 81*(X+shadow)=(16*2^148)*(3^n*81*q) at e
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<81)
  calc 81*(X+shadow) = _ := e
       _ = _ := by ring

theorem forced {B X b J v y n : ℕ} (_bp : 0<B)
    (separate : 2*B*shadow<196609*X) (phase : 3^n∣X+shadow)
    (dy : y+1=2^J*v) (ter : 3^J*v=2^b*X+1) (yp : 0<y) (fee : 196609*y≤B) :
    n<J ∧ 2^b*shadow ≡ 1 [MOD 3^n] ∧ n<b+160 := by
  have Bbig : 196609≤B := by clear _bp separate phase dy ter;omega
  have vsmall : v≤y+1 := by
    rw [dy];exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_le_of_lt (by positivity))
  have bound : 196609*v ≤ 2*B := (Nat.mul_le_mul_left _ vsmall).trans (by clear _bp separate phase ter dy;omega)
  have room : 2^b*shadow<3^J := by
    refine Nat.lt_of_mul_lt_mul_right (show 2^b*shadow*(2*B)<3^J*(2*B) from ?_)
    calc
      2^b*shadow*(2*B) = 2^b*(2*B*shadow) := by ring
      _ < 2^b*(196609*X) := Nat.mul_lt_mul_of_pos_left separate (by positivity)
      _ ≤ 3^J*(2*B) := by
        have maj := Nat.mul_le_mul_left (3^J) bound
        calc
          2^b*(196609*X) = 196609*(2^b*X) := by ring
          _ ≤ 196609*(2^b*X+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
          _ = 3^J*(196609*v) := by rw [←ter];ring
          _ ≤ 3^J*(2*B) := maj
  have congr (i : ℕ) (a : i≤n) (c : i≤J) : 2^b*shadow ≡ 1 [MOD 3^i] := by
    have one := (Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow 3 a).trans phase)).mul_left (2^b)
    have other := Nat.modEq_zero_iff_dvd.mpr ((pow_dvd_pow 3 c).trans (show 3^J∣2^b*X+1 from ⟨v,ter.symm⟩))
    rw [Nat.mul_add,Nat.mul_zero] at one
    exact Nat.ModEq.add_left_cancel' (2^b*X) (one.trans other.symm)
  have bigShadow : 1<2^b*shadow := by
    have positive : 1≤(2:ℕ)^b := Nat.succ_le_of_lt (by positivity)
    have ge := Nat.mul_le_mul_right shadow positive
    have lo : 1<shadow := by decide +kernel
    exact lo.trans_le (by simpa only [Nat.one_mul] using ge)
  have full : n<J := by
    by_contra! early
    have impossible := congr J early (le_refl J)
    change (2^b*shadow)%(3^J)=1%(3^J) at impossible
    rw [Nat.mod_eq_of_lt room,Nat.mod_eq_of_lt (bigShadow.trans room)] at impossible
    exact (Nat.ne_of_gt bigShadow) impossible
  have out := congr n (le_refl n) full.le
  have ct : 3^n ∣ 2^b*shadow-1 := (Nat.modEq_iff_dvd' bigShadow.le).mp out.symm
  have lower := Nat.le_of_dvd (Nat.sub_pos_of_lt bigShadow) ct
  have right : 2^b*shadow < 2^(b+160) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left (by decide +kernel : shadow < 2^160) (by positivity)
  have smaller : 2^n < 2^(b+160) := (Nat.pow_le_pow_left (by decide : 2≤3) n).trans_lt ((lower.trans (Nat.sub_le _ _)).trans_lt right)
  exact ⟨full,out,(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp smaller⟩

theorem necessary_clock {B u X b J v y n : ℕ} (bp : 0<B)
    (ter₁ : 3^4*u=2^148*(6*B-1)+1) (dy₁ : X+1=16*u)
    (anti : 3^(n+4)∣(6*B-1)+2^14)
    (dy₂ : y+1=2^J*v) (ter₂ : 3^J*v=2^b*X+1) (yp : 0<y) (fee : 196609*y≤B) :
    n<J ∧ 2^b*shadow ≡ 1 [MOD 3^n] ∧ n<b+160 :=
  forced bp (relative_price bp ter₁ dy₁) (retained_precision ter₁ dy₁ anti) dy₂ ter₂ yp fee

end CollatzConjecture.ResistantTwoBlockNative.Necessary

namespace CollatzConjecture.ResistantTwoBlockNative.Growth
open Function

open Necessary

private theorem exponent_even {e : ℕ} (phase : 2^e ≡ 1 [MOD 3]) : 2∣e := by
  by_contra odd
  have eq : e=2*(e/2)+1 := by omega
  have hr := ((by decide : (2:ℕ)^2 ≡ 1 [MOD 3]).pow (e/2)).mul_right 2
  rw [←pow_mul,one_pow,Nat.one_mul,←pow_succ,←eq] at hr
  exact (by decide : ¬(2 ≡ 1 [MOD 3])) (hr.symm.trans phase)

theorem phase_separation {r k l : ℕ} (kl : k<l)
    (hk : 2^k*shadow ≡ 1 [MOD 3^(r+1)]) (hl : 2^l*shadow ≡ 1 [MOD 3^(r+1)]) :
    2*3^r ∣ l-k := by
  have delta := hk.mul_left (2^(l-k))
  rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel kl.le,Nat.mul_one] at delta
  have unit := delta.symm.trans hl
  have tri := Single.ternary_order_lower (Nat.sub_pos_of_lt kl) unit
  have even := exponent_even (unit.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero r)))
  exact ((by decide : Nat.Coprime 2 3).pow_right r).mul_dvd_of_dvd_of_dvd even tri

private theorem small_unique {r k l : ℕ} (ks : k<2*3^r) (ls : l<2*3^r)
    (hk : 2^k*shadow ≡ 1 [MOD 3^(r+1)]) (hl : 2^l*shadow ≡ 1 [MOD 3^(r+1)]) : k=l := by
  rcases lt_trichotomy k l with kl|kl|kl
  · have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt kl) (phase_separation kl hk hl)
    omega
  · exact kl
  · have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt kl) (phase_separation kl hl hk)
    omega

theorem phase_size {b n : ℕ} (hit : 2^b*shadow ≡ 1 [MOD 3^n]) : n<b+160 := by
  have base : 1≤(2:ℕ)^b := Nat.succ_le_of_lt (by positivity)
  have lower := Nat.mul_le_mul_right shadow base
  have lo : 1<2^b*shadow := (by decide +kernel : 1<shadow).trans_le (by simpa only [Nat.one_mul] using lower)
  have div := (Nat.modEq_iff_dvd' lo.le).mp hit.symm
  have lb := Nat.le_of_dvd (Nat.sub_pos_of_lt lo) div
  have ub : 2^b*shadow<2^(b+160) := by
    rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left (by decide +kernel : shadow<2^160) (by positivity)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_le_pow_left (by decide : 2≤3) n).trans_lt
      ((lb.trans (Nat.sub_le _ _)).trans_lt ub))

/-- On arbitrarily large ternary depths every valid second doubling exponent
is at least one third of the full multiplicative period at that depth. -/
theorem frequent_exponential (N : ℕ) : ∃ n≥N, ∀ b : ℕ,
    2^b*shadow ≡ 1 [MOD 3^(n+2)] → 2*3^n≤b := by
  by_contra! contrary
  choose f hit small using fun t : ℕ => contrary (N+t) (Nat.le_add_right ..)
  have same (i : ℕ) : f i=f (i+1) := by
    have right : f (i+1)<2*3^(N+i+1) := by simpa only [Nat.add_assoc] using small (i+1)
    have left : f i<2*3^(N+i+1) :=
      (small i).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<3) (Nat.le_succ _)))
    apply small_unique (r:=N+i+1) left right
    · exact hit i
    · exact (hit (i+1)).of_dvd (pow_dvd_pow 3 (by omega))
  have constant : ∀ i : ℕ, f i=f 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact (same i).symm.trans ih
  have absurd := phase_size (hit (f 0+160))
  rw [constant (f 0+160)] at absurd
  omega

/-- At the selected depths the same lower bound holds for every physically
funded continuation of the chosen first block, regardless of its parent. -/
theorem paid_frequent_exponential (N : ℕ) : ∃ n≥N, ∀ B u X b J v y : ℕ, 0<B →
    3^4*u=2^148*(6*B-1)+1 → X+1=16*u → 3^(n+6)∣(6*B-1)+2^14 →
    y+1=2^J*v → 3^J*v=2^b*X+1 → 0<y → 196609*y≤B → 2*3^n≤b := by
  obtain ⟨n,gt,all⟩ := frequent_exponential N
  refine ⟨n,gt,?_⟩
  intro B u X b J v y bp first dx anti dy second yp fee
  exact all b (necessary_clock (n:=n+2) bp first dx anti dy second yp fee).2.1

end CollatzConjecture.ResistantTwoBlockNative.Growth

namespace CollatzConjecture.ResistantTwoBlockNative.Sparse
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport

open Binary

private theorem first_six (k : ℕ) : shortcutStep^[6] (39+576*k)=152+2187*k := by
  rw [show 576*k=2^6*(9*k) by ring, shortcutIterate_add_pow,
    show shortcutStep^[6] 39=152 by decide, show shortcutSlope 6 39=243 by decide]
  ring

private theorem before_six {i : ℕ} (k : ℕ) (small : i<6) :
    39+576*k ≤ shortcutStep^[i] (39+576*k) := by
  have divisor : 2^i ∣ 576 := (pow_dvd_pow 2 (show i≤6 by omega)).trans (by decide)
  obtain ⟨a,ha⟩ := divisor
  have base : 39 ≤ shortcutStep^[i] 39 := by interval_cases i <;> decide
  have slope : 2^i ≤ shortcutSlope i 39 := by interval_cases i <;> decide
  rw [ha,Nat.mul_assoc,shortcutIterate_add_pow]
  exact Nat.add_le_add base (Nat.mul_le_mul_right _ slope)

/-- Every clock through the source's own inclusive horizon stays at or above
the starting source. The shell may contain arbitrarily large sources. -/
private theorem source_live {s k : ℕ} (phase : 2^(4*s+128) ∣ 153+2187*k)
    (upper : k < 2*(2^(4*s+128)*3^s)) :
    ∀ i ≤ (39+576*k).size, 39+576*k ≤ shortcutStep^[i] (39+576*k) := by
  let m := 4*s+128
  let j := 2*s+16
  have room : 2*j ≤ m := by dsimp [m,j];omega
  have cap : 39+576*k < 2^(m+j) := by
    have pos : 0 < 2^m*3^s := by positivity
    have mul : 39+576*k < 65536*(2^m*3^s) := by
      change k < 2*(2^m*3^s) at upper
      omega
    have ter : 3^s ≤ 2^(2*s) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
    calc 39+576*k < _ := mul
         _ ≤ 65536*(2^m*2^(2*s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ter)
         _ = 2^(m+j) := by dsimp [j];rw [pow_add,pow_add];ring
  have clock : (39+576*k).size ≤ m+j := Nat.size_le.mpr cap
  intro i hi
  by_cases early : i<6
  · exact before_six k early
  · obtain ⟨t,eq⟩ := Nat.exists_eq_add_of_le (le_of_not_gt early)
    rw [eq,Nat.add_comm 6 t,iterate_add_apply,first_six]
    exact block_stays (m:=m) (j:=j) (n:=152+2187*k) (by simpa [Nat.add_right_comm] using phase)
      (by omega) (surplus room) (by omega)

private theorem no_drops {n x f : ℕ}
    (safe : ∀ i ≤ f, n ≤ shortcutStep^[i] x) : drops n f x = false := by
  induction f generalizing x with
  | zero =>
    have start : n ≤ x := safe 0 (by omega)
    simp [drops, Nat.not_lt_of_ge start]
  | succ f ih =>
    have start : n ≤ x := safe 0 (by omega)
    simp only [drops, Nat.not_lt_of_ge start, and_false, decide_false, Bool.false_or]
    apply ih
    intro i lim
    exact (by simpa only [iterate_succ_apply] using safe (i+1) (by omega))

/-- All of these physical parents belong to the actual published sparse
predicate via row 0 of the 18,822-row request table. -/
theorem sparse_of_binary_shell {s k : ℕ} (hk : 0 < k)
    (phase : 2^(4*s+128) ∣ 153+2187*k) (upper : k < 2*(2^(4*s+128)*3^s)) :
    S (10+144*k) := by
  let r : RequestRay := ⟨615,576,154,144⟩
  have mem : r ∈ paperRequests := List.mem_of_getElem? (show paperRequests[0]?=some r from rfl)
  have parentId : parent r (k-1)=10+144*k := by change 154+144*(k-1)=_; omega
  have sourceId : source r (k-1)=39+576*k := by change 615+576*(k-1)=_; omega
  unfold S
  rw [←parentId]
  apply sparse_of_request mem (by decide)
  · rw [parentId];omega
  · rw [sourceId]
    exact no_drops (source_live phase upper)

end CollatzConjecture.ResistantTwoBlockNative.Sparse

namespace CollatzConjecture.ResistantTwoBlockNative
open Function

open Coarse

def height (n b : ℕ) := 2*(148+b)+35+n+6

structure Recovered (n k b : ℕ) : Prop where
  sparse : TriplingMersenneSupport.S (10+144*k)
  antiphase : 3^(n+6) ∣ (6*(10+144*k)-1)+2^14
  bounded : b<6*3^n
  shell_lower : 2^(4*(height n b+4)+128)*3^(height n b+4)≤k
  bits : (6*(10+144*k)).log2 < 6*(height n b + 4)+144
  forward : forwardCheck (10+144*k) (9*(10+144*k)-1)=false
  single : ¬Buys (10+144*k) (6*(10+144*k)-1)
  lower : 0<shortcutStep^[81] (10+144*k) ∧ 196609*shortcutStep^[81] (10+144*k)<10+144*k
  upper : ∃ u X p y : ℕ, 81*u=2^148*(6*(10+144*k)-1)+1 ∧ X+1=16*u ∧
    3^(height n b)*p=2^b*X+1 ∧ y+1=2^(height n b)*p ∧
    0<y ∧ 196609*y<10+144*k ∧ shortcutStep^[height n b+b+4+148+1] y=9*(10+144*k)-1

private theorem amplification {n : ℕ} (hn : 8≤n) : 6*n+2210 ≤ 3^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ];omega

theorem recover (n : ℕ) (hn : 8≤n) : ∃ k>n, ∃ b, Recovered n k b := by
  obtain ⟨b,bb,small⟩ := coarse n
  let J := height n b
  let s := J+4
  have le : n+6≤ s := by dsimp [s,J,height];omega
  have hs : 43≤ s := by dsimp [s,J,height];omega
  have uni : Nat.Coprime (coeff b) 3 := (by decide : Nat.Coprime 2 3).pow_left _
  obtain ⟨w,co,fi⟩ := Linear.linear_solve le uni small
  have div27 : 27∣3^(n+6) := pow_dvd_pow 3 (by omega : 3≤n+6)
  have proxy0 := (Nat.modEq_zero_iff_dvd.mpr (proxy_dvd n)).of_dvd div27
  have proxy59 : proxy n ≡ 59 [MOD 27] := Nat.ModEq.add_right_cancel' (2^14)
    (proxy0.trans (by decide : 0 ≡ 59+2^14 [MOD 27]))
  obtain ⟨k,kl,ku,ph,ks,dyadic,physical,bits,skip⟩ :=
    Linear.physical_at_residue s w hs ((co.of_dvd div27).trans proxy59)
  let B := 10+144*k
  let Z := 6*B-1
  have bp : 0<B := Nat.add_pos_left (by decide) _
  have cf : Z ≡ proxy n [MOD 3^(n+6)] :=
    (physical.of_dvd (pow_dvd_pow 3 (show n+6≤ s+3 by exact le.trans (Nat.le_add_right ..)))).trans co
  have anti : 3^(n+6)∣Z+2^14 := Nat.modEq_zero_iff_dvd.mp
    ((cf.add_right (2^14)).trans (Nat.modEq_zero_iff_dvd.mpr (proxy_dvd n)))
  have fine : coeff b*Z+leftC b ≡ rightC b [MOD 3^(J+4)] :=
    (((physical.of_dvd (pow_dvd_pow 3 (show s≤ s+3 from Nat.le_add_right ..))).mul_left (coeff b)).add_right (leftC b)).trans fi
  have wide := amplification hn
  have bound : (B+1).log2+14 < 3^(n+5) := by
    clear * - bp bits bb wide
    have logle : (B+1).log2 ≤ (6*B).log2 :=
      (Nat.le_log2 (by omega : 6*B≠0)).mpr ((Nat.log2_self_le (by omega : B+1≠0)).trans (by omega))
    change (6*B).log2 < 6*s+144 at bits
    dsimp only [s,J,height] at bits
    clear s J
    rw [pow_add 3 n 5]
    norm_num1
    omega
  have empty : ¬Buys B Z := by
    rintro ⟨A,H,u,y,up,yp,dy,ter,paid⟩
    exact Single.excludes (s:=n+3) bp
      (by simpa only [Nat.add_assoc] using anti)
      (by simpa only [Nat.add_assoc] using bound) up yp dy ter paid
  obtain ⟨u,tu⟩ := first_valid anti
  have up : 0<u := by
    cases u with
    | zero => simp at tu
    | succ u => exact Nat.succ_pos u
  let X := 16*u-1
  have dx : X+1=16*u := Nat.sub_add_cancel (Nat.mul_pos (by decide) up)
  obtain ⟨p,tp⟩ := second_valid tu.symm dx fine
  have pp : 0<p := by
    cases p with
    | zero => simp at tp
    | succ p => exact Nat.succ_pos p
  let y:=2^J*p-1
  have dy : y+1=2^J*p := Nat.sub_add_cancel (Nat.mul_pos (by positivity) pp)
  have room : 2*(148+b)+35≤J := (Nat.le_add_right _ n).trans (Nat.le_add_right _ 6)
  have paid := Price.paid_route (h:=4) bp tu.symm dx tp.symm dy room
  have kn := (Nat.le_add_right n 6).trans_lt (le.trans_lt ks)
  exact ⟨k,kn,b,⟨Sparse.sparse_of_binary_shell ((Nat.zero_le n).trans_lt kn) ph ku,
    anti,bb,kl,bits,skip,empty,paid_lower (by decide : 77≤256) dyadic,
    u,X,p,y,tu.symm,dx,tp.symm,dy,paid⟩⟩

theorem original_step {n k b : ℕ} (h : Recovered n k b) {P : ℕ→Prop}
    (hp : ∀ x,P x↔P (shortcutStep x)) : OneFamilyBoundedRank.Step P k := by
  intro _ cheap
  obtain ⟨_,_,_,y,_,_,_,_,yp,fee,orbit⟩ := h.upper
  have lo := (labels hp 81 (10+144*k)).trans (cheap _ h.lower.1 h.lower.2.le)
  have up := labels hp (height n b+b+4+148+1) y
  rw [orbit] at up
  exact lo.trans ((cheap y yp fee.le).symm.trans up)
theorem no_original_forward {n k b : ℕ} (h : Recovered n k b) :
    ¬∃ i ≤ (10+144*k).log2+1, 0 < shortcutStep^[i] (9*(10+144*k)-1) ∧
      196609*shortcutStep^[i] (9*(10+144*k)-1) ≤ 10+144*k := by
  intro yes
  have flag := (forwardCheck_true _ _).mpr yes
  rw [h.forward] at flag
  contradiction

theorem original_sparse_steps (n : ℕ) (hn : 8 ≤ n) :
    ∃ k>n, ∃ b, Recovered n k b ∧
      ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) → OneFamilyBoundedRank.Step P k := by
  obtain ⟨k,gt,b,rec⟩ := recover n hn
  exact ⟨k,gt,b,rec,fun _ hp => original_step rec hp⟩


end CollatzConjecture.ResistantTwoBlockNative
