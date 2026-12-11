import Collatz.Community.Ledger.HeightThreeNormalForm
import Collatz.Community.Ledger.CommonRankNegativeCentre

/-! Ternary-to-dyadic transfers at the original height-three outer rank.
Every admissible integer clock in the displayed interval gives a smaller
positive helper whose two positive arms meet the original arms. -/
set_option maxRecDepth 15000

namespace CollatzConjecture.HeightThreeTernaryTrade

open Function TriplingNineStackedThree EvenCoverActualParent
open private run from Collatz.Community.Ledger.CommonRankNegativeCentre

def parent (a n v : ℕ) : ℕ := 2^(51+a)*3^n*v-908
def scale (a n v : ℕ) : ℕ := 2^a*3^n*v
def helper (a n v t : ℕ) : ℕ := parent (a+t) (n-t) v

private theorem scale_pos {a n v : ℕ} (vpos : 0 < v) : 0 < scale a n v := by
  unfold scale
  positivity

private def centre : ℕ := 2^51-908

/-- The ordinary positive representative of the signed centre has the
same terminal constant on the original two source arms. -/
theorem state51 (x : ℕ) (xpos : 0 < x) :
    shortcutStep^[51] (2^51*x-908)=3^36*x-1 ∧
    shortcutStep^[51] (9*(2^51*x-908)-1)=3^26*x-1 := by
  have left : 2^51*x-908=centre+2^51*(x-1) := by
    change 2251799813685248*x-908=2251799813684340+2251799813685248*(x-1)
    omega
  have right : 9*(2^51*x-908)-1=(9*centre-1)+2^51*(9*(x-1)) := by
    rw [left]
    change 9*(2251799813684340+2251799813685248*(x-1))-1=
      (9*2251799813684340-1)+2251799813685248*(9*(x-1))
    omega
  have arithmetic (p : ℕ) (pos : 0 < p) : p-1+p*(x-1)=p*x-1 := by
    have sum : p*x=p+p*(x-1) := by
      calc
        _ = p*(1+(x-1)) := congrArg (fun y : ℕ => p*y) (by omega)
        _ = _ := by ring
    omega
  constructor
  · rw [left,shortcutIterate_add_pow,
      show shortcutStep^[51] centre=3^36-1 by decide +kernel,
      show shortcutSlope 51 centre=3^36 by decide +kernel]
    exact arithmetic _ (by positivity)
  · rw [right,shortcutIterate_add_pow,
      show shortcutStep^[51] (9*centre-1)=3^26-1 by decide +kernel,
      show shortcutSlope 51 (9*centre-1)=3^24 by decide +kernel,
      ←Nat.mul_assoc,show (3:ℕ)^24*9=3^26 by decide +kernel]
    exact arithmetic _ (by positivity)

theorem snapshot {a n v : ℕ} (vpos : 0 < v) :
    shortcutStep^[51] (parent a n v)=3^36*scale a n v-1 ∧
    shortcutStep^[51] (9*parent a n v-1)=3^26*scale a n v-1 := by
  have shape : parent a n v=2^51*scale a n v-908 := by
    unfold parent scale
    rw [pow_add]
    ring
  rw [shape]
  exact state51 _ (scale_pos vpos)

/-- The first t helper suffix bits follow the −1 centre on both arms,
and exactly restore the transferred factor 3^t. -/
theorem meetings {a n v t : ℕ} (vpos : 0 < v) (fits : t ≤ n) :
    shortcutStep^[51] (parent a n v)=shortcutStep^[51+t] (helper a n v t) ∧
    shortcutStep^[51] (9*parent a n v-1)=shortcutStep^[51+t] (9*helper a n v t-1) := by
  obtain ⟨left,right⟩ := snapshot (a:=a) (n:=n) vpos
  obtain ⟨hleft,hright⟩ := snapshot (a:=a+t) (n:=n-t) vpos
  have restore (k : ℕ) :
      shortcutStep^[t] (3^k*scale (a+t) (n-t) v-1)=3^k*scale a n v-1 := by
    let X := 3^k*scale a (n-t) v
    have x : 0 < X := Nat.mul_pos (by positivity) (scale_pos vpos)
    have first : 3^k*scale (a+t) (n-t) v=2^t*X := by
      unfold X scale
      rw [pow_add (2:ℕ) a t]
      ring
    have last : 3^k*scale a n v=3^t*X := by
      unfold X scale
      rw [show (3:ℕ)^n=3^t*3^(n-t) by rw [←pow_add,Nat.add_sub_of_le fits]]
      ring
    rw [first,last,run t X x]
  unfold helper
  rw [show 51+t=t+51 by omega,iterate_add_apply,iterate_add_apply,hleft,hright,
    restore 36,restore 26,left,right]
  exact ⟨rfl,rfl⟩

theorem physical {a n v : ℕ} (vpos : 0 < v) (depth : 2 ≤ n) :
    ∃ i, parent a n v=HeightThreeNormalForm.source i := by
  let block := 2^(45+a)*3^(n-2)*v
  have tw : 2 ≤ (2:ℕ)^(45+a) := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ 45+a)
    simpa using h
  have th : 1 ≤ (3:ℕ)^(n-2)*v := Nat.mul_pos (by positivity) vpos
  have b2 : 2 ≤ block := by
    have h := Nat.mul_le_mul tw th
    simpa [block,Nat.mul_assoc] using h
  have shape : 2^(51+a)*3^n*v=576*block := by
    unfold block
    rw [show (2:ℕ)^(51+a)=2^6*2^(45+a) by rw [←pow_add]; congr 1; omega,
      show (3:ℕ)^n=3^2*3^(n-2) by rw [←pow_add,Nat.add_sub_of_le depth]]
    ring
  refine ⟨block-2,?_⟩
  unfold parent HeightThreeNormalForm.source
  rw [shape]
  omega

private theorem restored_parent {a n v : ℕ} (vpos : 0 < v) :
    parent a n v+908=2^(51+a)*3^n*v := by
  have h : 908 ≤ 2^(51+a)*3^n*v := by
    have p : (2:ℕ)^51 ≤ 2^(51+a) := Nat.pow_le_pow_right (by decide) (by omega)
    have q := Nat.le_mul_of_pos_right (2^(51+a)) (show (0:ℕ)<3^n by positivity)
    have r := Nat.le_mul_of_pos_right (2^(51+a)*3^n) vpos
    exact (by decide : 908 ≤ (2:ℕ)^51).trans (p.trans (q.trans r))
  exact Nat.sub_add_cancel h

private theorem cash_powers {t : ℕ} (big : 178 ≤ t) :
    (9*cost)*2^t ≤ 81000*3^t := by
  have base : (9*cost)*(2:ℕ)^178 ≤ 81000*3^178 := by decide +kernel
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le big
  calc
    _ = ((9*cost)*2^178)*2^k := by rw [pow_add]; ring
    _ ≤ (81000*3^178)*3^k := Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) _)
    _ = _ := by rw [pow_add]; ring

private def commonFactor (a n v t : ℕ) : ℕ := 2^(51+a)*3^(n-t)*v

private theorem factors {a n v t : ℕ} (vpos : 0 < v) (fits : t ≤ n) :
    helper a n v t+908=2^t*commonFactor a n v t ∧
      parent a n v+908=3^t*commonFactor a n v t := by
  constructor
  · unfold helper commonFactor
    rw [restored_parent vpos,show 51+(a+t)=(51+a)+t by omega,pow_add]
    ring
  · unfold commonFactor
    rw [restored_parent vpos,
      show (3:ℕ)^n=3^t*3^(n-t) by rw [←pow_add,Nat.add_sub_of_le fits]]
    ring

theorem helper_cash {a n v t : ℕ} (vpos : 0 < v) (big : 178 ≤ t) (fits : t ≤ n) :
    (9*cost)*helper a n v t ≤ 81000*parent a n v := by
  let C := helper a n v t
  let B := parent a n v
  let M := commonFactor a n v t
  obtain ⟨hC,hB⟩ := factors (a:=a) vpos fits
  have h : (9*cost)*(C+908) ≤ 81000*(B+908) := by
    calc
      _ = ((9*cost)*2^t)*M := by rw [show C+908=2^t*M from hC]; ring
      _ ≤ (81000*3^t)*M := Nat.mul_le_mul_right M (cash_powers big)
      _ = _ := by rw [show B+908=3^t*M from hB]; ring
  have margin : 81000*908 ≤ (9*cost)*908 := by decide +kernel
  rw [Nat.mul_add,Nat.mul_add] at h
  change (9*cost)*C ≤ 81000*B
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left margin _).trans h)

theorem helper_lt {a n v t : ℕ} (vpos : 0 < v) (tpos : 0 < t) (fits : t ≤ n) :
    helper a n v t < parent a n v := by
  obtain ⟨hC,hB⟩ := factors (a:=a) vpos fits
  have p : (2:ℕ)^t < 3^t := Nat.pow_lt_pow_left (by decide) tpos.ne'
  have m : 0 < commonFactor a n v t := by unfold commonFactor; positivity
  have h := Nat.mul_lt_mul_of_pos_right p m
  rw [←hC,←hB] at h
  omega

private theorem price {a n v : ℕ} (vpos : 0 < v) (depth : 2 ≤ n) :
    W (parent a n v)=81000*parent a n v := by
  obtain ⟨i,form⟩ := physical (a:=a) vpos depth
  rw [form,HeightThreeNormalForm.price]

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (n j : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

private theorem transfer {a n v t : ℕ} {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (vpos : 0 < v) (fits : t ≤ n) (comparison : P (helper a n v t) ↔ P (9*helper a n v t-1)) :
    P (parent a n v) ↔ P (9*parent a n v-1) := by
  let B := parent a n v
  let C := helper a n v t
  obtain ⟨left,right⟩ := meetings (a:=a) vpos fits
  have lo : P B ↔ P C := calc
    _ ↔ P (shortcutStep^[51] B) := label inv ..
    _ ↔ P (shortcutStep^[51+t] C) := by rw [show shortcutStep^[51] B=shortcutStep^[51+t] C from left]
    _ ↔ _ := (label inv ..).symm
  have hi : P (9*B-1) ↔ P (9*C-1) := calc
    _ ↔ P (shortcutStep^[51] (9*B-1)) := label inv ..
    _ ↔ P (shortcutStep^[51+t] (9*C-1)) := by
      rw [show shortcutStep^[51] (9*B-1)=shortcutStep^[51+t] (9*C-1) from right]
    _ ↔ _ := (label inv ..).symm
  exact lo.trans (comparison.trans hi.symm)

/-- In the longer clock window both physical helper endpoints are
individually affordable in the original even-index outer wallet. -/
theorem cash_selectable {a n v t : ℕ} {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (vpos : 0 < v) (big : 178 ≤ t) (fits : t+2 ≤ n)
    (below : TriplingAgreementBelowWith W P (parent a n v)) :
    P (parent a n v) ↔ P (9*parent a n v-1) := by
  let B := parent a n v
  let C := helper a n v t
  obtain ⟨i,hi⟩ := physical (a:=a+t) (n:=n-t) vpos (by omega)
  have cp : 0 < C := by
    change 0 < parent (a+t) (n-t) v
    rw [hi]
    unfold HeightThreeNormalForm.source
    omega
  have wallet : (9*cost)*C ≤ W B := by
    rw [show W B=81000*B from price vpos (by omega)]
    exact helper_cash vpos big (by omega)
  have upper : cost*(9*C-1) ≤ W B := by
    calc
      _ ≤ cost*(9*C) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (9*cost)*C := by ring
      _ ≤ _ := wallet
  have lower : cost*C ≤ W B :=
    (Nat.mul_le_mul_right C (by omega : cost ≤ 9*cost)).trans wallet
  exact transfer inv vpos (by omega)
    ((small_label inv below cp lower).trans (small_label inv below (by omega) upper).symm)

/-- ANY independently selected t in [1,n-2] suffices. The helper is
itself height three and its own W 1 is strictly smaller at this caller. -/
theorem selectable {a n v t : ℕ} {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (vpos : 0 < v) (tpos : 0 < t) (fits : t+2 ≤ n)
    (below : TriplingAgreementBelowWith W P (parent a n v)) :
    P (parent a n v) ↔ P (9*parent a n v-1) := by
  let C := helper a n v t
  obtain ⟨i,hi⟩ := physical (a:=a+t) (n:=n-t) vpos (by omega)
  have pos : 0 < C := by
    change 0 < parent (a+t) (n-t) v
    rw [hi]
    unfold HeightThreeNormalForm.source
    omega
  have phase : C%9=1 := by
    change (parent (a+t) (n-t) v)%9=1
    rw [hi]
    unfold HeightThreeNormalForm.source
    omega
  have lower : W C < W (parent a n v) := by
    change W (parent (a+t) (n-t) v) < W (parent a n v)
    rw [price vpos (by omega : 2 ≤ n-t),price vpos (by omega : 2 ≤ n)]
    exact Nat.mul_lt_mul_of_pos_left (helper_lt vpos tpos (by omega)) (by decide)
  exact transfer inv vpos (by omega) (below C pos phase lower)

theorem family {a n v : ℕ} {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (vpos : 0 < v) (wide : 3 ≤ n)
    (below : TriplingAgreementBelowWith W P (parent a n v)) :
    P (parent a n v) ↔ P (9*parent a n v-1) :=
  selectable (t:=1) inv vpos (by decide) wide below

/-- The entire physical congruence whose labels can be bought by a
ternary-to-dyadic transfer at the same original rank. -/
def Bought (B : ℕ) : Prop := (2^51*3^3) ∣ B+908

theorem bought {B : ℕ} {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (hit : Bought B) (below : TriplingAgreementBelowWith W P B) :
    P B ↔ P (9*B-1) := by
  obtain ⟨v,eq⟩ := hit
  have vp : 0 < v := by
    by_contra! z
    rw [show v=0 by omega,Nat.mul_zero] at eq
    omega
  have form : parent 0 3 v=B := by
    unfold parent
    rw [Nat.add_zero,←eq]
    omega
  rw [←form] at below ⊢
  exact family inv vp (by decide) below

open SeparateWalletCriterion (passes)

def Remaining (P : ℕ → Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬passes (244+288*k) → ¬Bought (244+288*k) →
    TriplingAgreementBelowWith W P (244+288*k) → (P (244+288*k) ↔ P (9*(244+288*k)-1))) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬passes (91+144*i) →
    TriplingAgreementBelowWith W P (91+144*i) → (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
  (∀ h, ¬((2^22 ∣ 46+162*h) ∨ (2^61 ∣ 56+216*h) ∨
    (∃ g w : ℕ,3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)) →
    ¬passes (82+288*h) → TriplingAgreementBelowWith W P (82+288*h) →
    (P (82+288*h) ↔ P (9*(82+288*h)-1)))

/-- The new congruence is removed from the surviving 224 row using the
same W 1 and the existing separate-wallet criterion. -/
theorem criterion {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (∀ x : ℕ, 0 < x → x%9=1 → (P x ↔ P (9*x-1))) ↔ Remaining P := by
  rw [SeparateWalletCriterion.criterion inv]
  constructor
  · rintro ⟨f,g,h⟩
    exact ⟨fun k lo live _ => f k lo live,g,h⟩
  · rintro ⟨f,g,h⟩
    refine ⟨?_,g,h⟩
    intro k lo live below
    by_cases hit : Bought (244+288*k)
    · exact bought inv hit below
    · exact f k lo live hit below

#print axioms bought
#print axioms criterion

#print axioms snapshot
#print axioms meetings
#print axioms cash_selectable
#print axioms selectable
#print axioms family
end CollatzConjecture.HeightThreeTernaryTrade
