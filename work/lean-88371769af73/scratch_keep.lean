import Collatz.Community.Ledger.Row314OneTripleLocalPayment
import Collatz.Community.Ledger.Row314TransferLaneShield

namespace CollatzConjecture.Scratch2815Keep
open ThreeHeightSixGateCertificates (Form Gate value)

open Row314FootRank (Foot CompanionBook)

private def far (a m : ℕ) : Bool :=
  decide (25475187250 % Nat.gcd 97844723712 m ≠ a % Nat.gcd 97844723712 m)

private theorem far_mod {b a m : ℕ} (ok : far a m=true) (hb : b % 97844723712=25475187250)
    (hit : b % m=a % m) : False := by
  have apart := of_decide_eq_true ok
  have eq₁ : b % Nat.gcd 97844723712 m=25475187250 % Nat.gcd 97844723712 m := by
    have e := congrArg (fun x => x % Nat.gcd 97844723712 m) hb
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left 97844723712 m)] at e
    exact e
  have eq₂ : b % Nat.gcd 97844723712 m=a % Nat.gcd 97844723712 m := by
    have e := congrArg (fun x => x % Nat.gcd 97844723712 m) hit
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 97844723712 m),
      Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right 97844723712 m)] at e
    exact e
  exact apart (eq₁.symm.trans eq₂)

private theorem farVal {b a m : ℕ} (ok : far a m=true) (hb : b % 97844723712=25475187250)
    (t : ℕ) : b ≠ a+m*t := by
  rintro rfl
  exact far_mod ok hb (by simp [Nat.add_mod])

private def farBook (gs : List Gate) : Bool := gs.all (fun g => far g.form.constant g.form.slope)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem noFoot {b : ℕ} (hb : b % 97844723712=25475187250) : ¬Foot b := by
  rintro ⟨gs,tag,g,mem,eqn⟩
  have ok : farBook gs=true := by cases tag <;> decide +kernel
  exact far_mod (List.all_eq_true.mp ok g mem) hb eqn

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem noCalled {b : ℕ} (hb : b % 97844723712=25475187250) :
    ¬Row314FootCallerCheap.Called b := by
  rintro ⟨f,gs,tag,g,mem,t,_,rfl⟩
  have ok : farBook gs=true := by cases tag <;> decide +kernel
  exact farVal (List.all_eq_true.mp ok g mem) hb t rfl

private def farReceipts (rs : List Row314FootInterior.Receipt) : Bool :=
  rs.all (fun r => far r.gate.form.constant r.gate.form.slope)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem noInterior {b : ℕ} (hb : b % 97844723712=25475187250) :
    ¬Row314JointInterior.Donors b := by
  rintro ⟨rs,tag,r,mem,eqn⟩
  have ok : farReceipts rs=true := by cases tag <;> decide +kernel
  exact far_mod (List.all_eq_true.mp ok r mem) hb eqn

private theorem noDirect {b : ℕ} (hb : b % 97844723712=25475187250) :
    ¬Row314DirectSupport.Donors b := by
  intro tag
  cases tag with
  | gate0 t => exact farVal (a:=31129325362) (m:=19327352832) (by decide +kernel) hb t rfl
  | gate1 t => exact farVal (a:=102956847922) (m:=57982058496) (by decide +kernel) hb t rfl
  | gate2 t => exact farVal (a:=64302142258) (m:=57982058496) (by decide +kernel) hb t rfl
  | gate3 t => exact farVal (a:=132185465650) (m:=77309411328) (by decide +kernel) hb t rfl
  | gate4 t => exact farVal (a:=810292663090) (m:=463856467968) (by decide +kernel) hb t rfl
  | gate5 t => exact farVal (a:=14296163122) (m:=9663676416) (by decide +kernel) hb t rfl
  | gate6 t => exact farVal (a:=655673840434) (m:=463856467968) (by decide +kernel) hb t rfl
  | gate7 t => exact farVal (a:=83629495090) (m:=57982058496) (by decide +kernel) hb t rfl
  | gate8 t => exact farVal (a:=501055017778) (m:=463856467968) (by decide +kernel) hb t rfl
  | gate9 t => exact farVal (a:=678889313074) (m:=463856467968) (by decide +kernel) hb t rfl
  | gate10 t => exact farVal (a:=833508135730) (m:=463856467968) (by decide +kernel) hb t rfl
  | gate11 t => exact farVal (a:=524270490418) (m:=463856467968) (by decide +kernel) hb t rfl
  | gate12 t => exact farVal (a:=136054711090) (m:=77309411328) (by decide +kernel) hb t rfl

private def farVirtual (gs : List Gate) (a d : ℕ) : Bool :=
  gs.all (fun g => far (value g.form a) (g.form.slope*d))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem noVirtual {b : ℕ} (hb : b % 97844723712=25475187250) :
    ¬Row314VirtualLocalRays.Donors b := by
  rintro ⟨gs,a,d,tag,g,mem,t,rfl⟩
  have ok : farVirtual gs a d=true := by cases tag <;> decide +kernel
  exact farVal (List.all_eq_true.mp ok g mem) hb t (by unfold value; ring)

private theorem noLow {b : ℕ} (hb : b % 97844723712=25475187250) :
    ¬Row314LocalizedFootprints.LowDonors b :=
  fun tag => tag.elim (noCalled hb) (fun row => row.elim (noInterior hb)
    (fun q => q.elim (noDirect hb) (noVirtual hb)))

theorem owner_not_keep (t : ℕ) :
    ¬Row314TwoFamilyIndependentPointed.Keep (25475187250+97844723712*t) := by
  have hb : (25475187250+97844723712*t) % 97844723712=25475187250 := by
    rw [Nat.add_mul_mod_self_left]
  rintro ((foot | low | bad) | ⟨s,eqn,_⟩ | ⟨s,eqn,_⟩)
  · exact noFoot hb foot
  · exact noLow hb low
  · exact bad
  · change _=82+288*(127+288*s) at eqn
    omega
  · change _=82+288*(1007+1728*s) at eqn
    omega


end CollatzConjecture.Scratch2815Keep
