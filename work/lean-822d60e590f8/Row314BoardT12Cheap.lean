import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.Row314BoardT12Cheap
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314FootOne (Ticket)
open Row314TwoFamilyIndependentOne (Used)
open Row314CarrySix (Book)
open Row314TwoFamilyIndependentFootprints (CheapSix)

private def misses (d r : ℕ) (g : Form) : Bool :=
  let m := Nat.gcd d g.slope
  decide (r % m ≠ g.constant % m)

private def clear (g : Form) : Bool :=
  misses 339738624 297295282 g

private theorem misses_value {d r x : ℕ} {g : Form} (ok : misses d r g = true)
    (addr : x % d = r) (j : ℕ) : x ≠ value g j := by
  intro eqn
  have h : Nat.ModEq d x r := by
    change x % d = r % d
    rw [←addr,Nat.mod_mod]
  rw [eqn] at h
  have zero : Nat.ModEq (Nat.gcd d g.slope) (g.slope*j) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have val : Nat.ModEq (Nat.gcd d g.slope) (value g j) g.constant := by
    change Nat.ModEq _ (g.constant + g.slope*j) g.constant
    simpa only [Nat.add_zero] using zero.add_left g.constant
  exact (of_decide_eq_true ok) ((h.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans val)

private theorem apart {x : ℕ} {g : Form} (ok : clear g = true)
    (addr : x % 339738624 = 297295282)
    (j : ℕ) : x ≠ value g j := by
  exact misses_value ok addr j

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem own_clear {rs : List Ticket} (book : Used rs) :
    rs.all (fun r => clear r.gate.form) = true := by
  cases book <;> decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem carry_clear {f : Form} {gs : List Gate} (book : Book f gs) :
    gs.all (fun g => clear g.form) = true := by
  cases book <;> decide +kernel

/-- The T1.2 parent residue class misses every branch of the original CheapSix predicate. -/
theorem no_cheap {x : ℕ}
    (addr : x % 339738624 = 297295282) : ¬ CheapSix x := by
  rintro (own | ⟨_,a,carry⟩ | image)
  · obtain ⟨_,rs,book,r,mem,t,eqn⟩ := own
    exact apart (List.all_eq_true.mp (own_clear book) r mem) addr t eqn
  · obtain ⟨f,gs,book,g,mem,t,_,eqn⟩ := carry
    exact apart (List.all_eq_true.mp (carry_clear book) g mem) addr t eqn
  · cases image with
    | ray0 t _ => exact apart (g:=⟨123919282,63700992⟩) (by decide +kernel) addr t rfl
    | ray1 t _ => exact apart (g:=⟨146867122,75497472⟩) (by decide +kernel) addr t rfl
    | ray2 t _ => exact apart (g:=⟨363106738,339738624⟩) (by decide +kernel) addr t rfl
    | ray3 t _ => exact apart (g:=⟨610846642,362797056⟩) (by decide +kernel) addr t rfl
    | ray4 t _ => exact apart (g:=⟨1601921458,1207959552⟩) (by decide +kernel) addr t rfl
    | ray5 t _ => exact apart (g:=⟨2316852658,1811939328⟩) (by decide +kernel) addr t rfl
    | ray6 t _ => exact apart (g:=⟨3604323250,2717908992⟩) (by decide +kernel) addr t rfl
    | ray7 t _ => exact apart (g:=⟨3672876466,2717908992⟩) (by decide +kernel) addr t rfl
    | ray8 t _ => exact apart (g:=⟨4593941938,3623878656⟩) (by decide +kernel) addr t rfl
    | ray9 t _ => exact apart (g:=⟨6107508658,3057647616⟩) (by decide +kernel) addr t rfl
    | ray10 t _ => exact apart (g:=⟨6436764082,4831838208⟩) (by decide +kernel) addr t rfl
    | ray11 t _ => exact apart (g:=⟨7422300082,5804752896⟩) (by decide +kernel) addr t rfl
    | ray12 t _ => exact apart (g:=⟨10042519474,6879707136⟩) (by decide +kernel) addr t rfl
    | ray13 t _ => exact apart (g:=⟨14119604146,9663676416⟩) (by decide +kernel) addr t rfl

#print axioms no_cheap
end CollatzConjecture.Row314BoardT12Cheap
