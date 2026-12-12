import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314PublicPairedContacts
import Collatz.Community.Ledger.Original54CrossedRank

namespace CollatzConjecture.Row314BatchCrossedShield

open Row314CommonRank (parent Below)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OwnOneFullGradeTable (grade)
open Row314TwoFamilyIndependentPointed (fee)
open Row314BatchPointed (Discounted weight)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeRow224Closed (scale)
open Original54CrossedRank (Swapped)
open private join_eq from Collatz.Community.Ledger.Row314PublicPairedContacts
open private upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

private abbrev A : TriplingLowerAffineForm := ⟨1069882424722,5566277615616⟩
private abbrev C : TriplingLowerAffineForm := ⟨237751649938,1236950581248⟩
abbrev buyer (u : ℕ) := A.value u
abbrev helper (u : ℕ) := C.value u

/-- One orbit calculation, before the restriction of the ternary parameter by any price ticket. -/
theorem contacts (u : ℕ) :
    shortcutStep^[30] (9*buyer u-1) = shortcutStep^[31] (helper u) ∧
    shortcutStep^[36] (buyer u) = shortcutStep^[37] (9*helper u-1) := by
  constructor
  · rw [show 9*buyer u-1 = A.upper.value u from (upper_value (a:=A) (by decide) u).symm]
    exact join_eq (a:=A.upper) (b:=C) (i:=30) (j:=31) (by decide +kernel) u
  · rw [show 9*helper u-1 = C.upper.value u from (upper_value (a:=C) (by decide) u).symm]
    exact join_eq (a:=A) (b:=C.upper) (i:=36) (j:=37) (by decide +kernel) u

/-- In the full physical progression the two comparison propositions agree without any rank. -/
theorem same_comparison {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (u : ℕ) :
    Q P (buyer u) ↔ Q P (helper u) := by
  obtain ⟨high,low⟩ := contacts u
  have a := OriginalGate54Contacts.labels inv 36 (buyer u)
  have b := OriginalGate54Contacts.labels inv 30 (9*buyer u-1)
  rw [low] at a
  rw [high] at b
  have aa := a.trans (OriginalGate54Contacts.labels inv 37 (9*helper u-1)).symm
  have bb := b.trans (OriginalGate54Contacts.labels inv 31 (helper u)).symm
  constructor
  · intro eq
    exact bb.symm.trans (eq.symm.trans aa)
  · intro eq
    exact aa.trans (eq.symm.trans bb.symm)

inductive Phase : ℕ → Prop where
  | row31 (t : ℕ) : Phase (37+243*t)
  | row35 (t : ℕ) : Phase (118+243*t)
  | row29 (t : ℕ) : Phase (438+2187*t)

theorem shields {u : ℕ} (hit : Phase u) : Shield (buyer u) ∧ Shield (helper u) := by
  cases hit with
  | row31 t =>
    constructor
    · apply Row314CarrySixShield.direct
      convert Row314RepriceLower.DirectImages.ray31 (38+256*t) using 1 <;>
        simp only [buyer,A,TriplingLowerAffineForm.value] <;> omega
    · apply Row314CarrySixShield.direct
      convert Row314RepriceLower.DirectImages.ray18 (38+256*t) using 1 <;>
        simp only [helper,C,TriplingLowerAffineForm.value] <;> omega
  | row35 t =>
    constructor
    · apply Row314CarrySixShield.direct
      convert Row314RepriceLower.DirectImages.ray35 (123+256*t) using 1 <;>
        simp only [buyer,A,TriplingLowerAffineForm.value] <;> omega
    · apply Row314CarrySixShield.direct
      convert Row314RepriceLower.DirectImages.ray23 (123+256*t) using 1 <;>
        simp only [helper,C,TriplingLowerAffineForm.value] <;> omega
  | row29 t =>
    constructor
    · apply Row314CarrySixShield.direct
      convert Row314RepriceLower.DirectImages.ray29 (819+4096*t) using 1 <;>
        simp only [buyer,A,TriplingLowerAffineForm.value] <;> omega
    · apply Row314CarrySixShield.direct
      convert Row314RepriceLower.DirectImages.ray17 (819+4096*t) using 1 <;>
        simp only [helper,C,TriplingLowerAffineForm.value] <;> omega

private noncomputable abbrev stock := ThreeRow314Price.weight scale fee (Row314TariffBottom.ceiling Row314FootRank.high)
private noncomputable local instance : DecidablePred Discounted := fun b => Classical.propDecidable (Discounted b)

private theorem shield_stock {x : ℕ} (phase : x%576=82) (shield : Shield x) : stock x = 2^30*x := by
  have addr : x=parent (2*(x/576)) := by unfold parent; omega
  have live : Live x := by
    rw [addr]
    exact Row314OwnOneTwinVariableClock.own1_live (by omega)
  have rate : fee x=2^30 := by
    change Row314TwoFamilyPrice.price _ _ _ _ grade x = _
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_low grade phase shield]
    rfl
  exact (ThreeRow314Price.at_open314 (L:=scale) (price:=fee) (multiplier:=_) live (by omega)).trans (congrArg (· * x) rate)

private theorem marked_price {b : ℕ} (hit : Discounted b) : weight b=b :=
  Row314CostlyTerminalLift.at_discount hit

private theorem ordinary_price {b : ℕ} (keep : ¬Discounted b) : weight b=Row314CostedPointed.K*stock b :=
  Row314CostlyTerminalLift.at_retained keep

/-- At the actual Batch rank, the sole price failure for this particular helper is
a discounted buyer whose helper keeps its old price multiplied by K. -/
theorem price_iff {u : ℕ} (hit : Phase u) : weight (helper u)<weight (buyer u) ↔
    (Discounted (buyer u) → Discounted (helper u)) := by
  obtain ⟨bs,cs⟩ := shields hit
  have b := shield_stock (x:=buyer u) (by simp only [buyer,A,TriplingLowerAffineForm.value]; omega) bs
  have c := shield_stock (x:=helper u) (by simp only [helper,C,TriplingLowerAffineForm.value]; omega) cs
  have small : helper u<buyer u := by simp only [helper,C,buyer,A,TriplingLowerAffineForm.value]; omega
  have bound : buyer u≤2^30*helper u := by simp only [helper,C,buyer,A,TriplingLowerAffineForm.value]; omega
  have kp : 0<Row314CostedPointed.K := Nat.succ_pos _
  by_cases bm : Discounted (buyer u) <;> by_cases cm : Discounted (helper u)
  · rw [marked_price bm,marked_price cm]
    exact ⟨fun _ _ => cm,fun _ => small⟩
  · have no := bound.trans (Nat.le_mul_of_pos_left _ kp)
    rw [marked_price bm,ordinary_price cm,c]
    exact ⟨fun lt => (Nat.not_lt_of_ge no lt).elim,fun forced => (cm (forced bm)).elim⟩
  · have expand : buyer u ≤ Row314CostedPointed.K*(2^30*buyer u) :=
      (Nat.le_mul_of_pos_left _ (by decide : 0<2^30)).trans (Nat.le_mul_of_pos_left _ kp)
    rw [ordinary_price bm,b,marked_price cm]
    exact ⟨fun _ _ => cm,fun _ => small.trans_le expand⟩
  · have lt := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left small (by decide : 0<2^30)) kp
    rw [ordinary_price bm,ordinary_price cm,b,c]
    exact ⟨fun _ marked => (bm marked).elim,fun _ => lt⟩

theorem purchase {u : ℕ} (hit : Phase u) (inherit_mark : Discounted (buyer u) → Discounted (helper u)) :
    Swapped weight (buyer u) := by
  have geom := contacts u
  refine ⟨helper u,30,31,36,37,?_,?_,(price_iff hit).mpr inherit_mark,geom.1,geom.2⟩ <;>
    simp only [helper,C,TriplingLowerAffineForm.value] <;> omega

theorem comparison {u : ℕ} (hit : Phase u) (inherit_mark : Discounted (buyer u) → Discounted (helper u))
    {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (below : Below weight P (buyer u)) : Q P (buyer u) :=
  Original54CrossedRank.buy inv (purchase hit inherit_mark) below

#print axioms contacts
#print axioms same_comparison
#print axioms price_iff
#print axioms comparison
end CollatzConjecture.Row314BatchCrossedShield
