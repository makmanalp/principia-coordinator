import Mathlib.Tactic.Ring
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
import Mathlib.Data.Nat.ModEq

/-!
# Row-314 transfer lane 1342649190034+25048249270272t is outside the current Shield

The terminal progression `c t = 1342649190034+25048249270272*t` (one of the nineteen
Local-transfer terminal progressions of kelvinleung's notes n-1590b1118e and n-911da2078f)
misses every last constructor of `Row314TwoFamilyIndependentFootprints.Shield`:
all 44 direct images, all registered interior receipts, and every CarrySix gate except
gate `820882+663552t` of book `b81_19` (form `461746+373248t`). That unique CarrySix edge is
based at a caller `755240169394+14089640214528j`, which misses all three CheapSix branches.
Certificate idea from kelvinleung (n-1590b1118e); this file checks it in Lean.
-/

namespace CollatzConjecture.Row314TransferLaneShield
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314CarrySix (Book Edge)
open Row314ConditionalInterior (Registered Transition)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314FootInterior (Receipt)
open Row314FootOne (Ticket)

def buyer : Form := ⟨1342649190034,25048249270272⟩

private def apart (f : Form) : Bool :=
  let d := Nat.gcd buyer.slope f.slope
  decide (buyer.constant % d ≠ f.constant % d)

private theorem miss {f : Form} (ok : apart f = true) (j t : ℕ) :
    value buyer j ≠ value f t := by
  intro e
  have h := congrArg (fun n => n % Nat.gcd buyer.slope f.slope) e
  change (buyer.constant+buyer.slope*j) % _ = (f.constant+f.slope*t) % _ at h
  have hl := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left buyer.slope f.slope)
  have hr := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right buyer.slope f.slope)
  exact (of_decide_eq_true ok) (by simpa [Nat.add_mod,Nat.mul_mod,hl,hr] using h)

private theorem direct {x} (path : Row314RepriceLower.DirectImages x) (j : ℕ) :
    value buyer j ≠ x := by
  cases path with
    | ray0 t => exact miss (f:=⟨169400530,143327232⟩) (by decide +kernel) j t
    | ray1 t => exact miss (f:=⟨217176274,143327232⟩) (by decide +kernel) j t
    | ray2 t => exact miss (f:=⟨301156498,254803968⟩) (by decide +kernel) j t
    | ray3 t => exact miss (f:=⟨386091154,254803968⟩) (by decide +kernel) j t
    | ray4 t => exact miss (f:=⟨5086988434,4831838208⟩) (by decide +kernel) j t
    | ray5 t => exact miss (f:=⟨5144340754,2579890176⟩) (by decide +kernel) j t
    | ray6 t => exact miss (f:=⟨23149533394,11609505792⟩) (by decide +kernel) j t
    | ray7 t => exact miss (f:=⟨41154726034,20639121408⟩) (by decide +kernel) j t
    | ray8 t => exact miss (f:=⟨94931992018,77309411328⟩) (by decide +kernel) j t
    | ray9 t => exact miss (f:=⟨136744552594,77309411328⟩) (by decide +kernel) j t
    | ray10 t => exact miss (f:=⟨154156157074,77309411328⟩) (by decide +kernel) j t
    | ray11 t => exact miss (f:=⟨161728380370,154618822656⟩) (by decide +kernel) j t
    | ray12 t => exact miss (f:=⟨173067324562,97844723712⟩) (by decide +kernel) j t
    | ray13 t => exact miss (f:=⟨200822465746,173946175488⟩) (by decide +kernel) j t
    | ray14 t => exact miss (f:=⟨280554874066,173946175488⟩) (by decide +kernel) j t
    | ray15 t => exact miss (f:=⟨357017716882,309237645312⟩) (by decide +kernel) j t
    | ray16 t => exact miss (f:=⟨498764220562,309237645312⟩) (by decide +kernel) j t
    | ray17 t => exact miss (f:=⟨1112012375698,660451885056⟩) (by decide +kernel) j t
    | ray18 t => exact miss (f:=⟨1387729143442,1174136684544⟩) (by decide +kernel) j t
    | ray19 t => exact miss (f:=⟨1451960903314,1391569403904⟩) (by decide +kernel) j t
    | ray20 t => exact miss (f:=⟨1471344879250,1391569403904⟩) (by decide +kernel) j t
    | ray21 t => exact miss (f:=⟨1625963701906,1391569403904⟩) (by decide +kernel) j t
    | ray22 t => exact miss (f:=⟨1761198548626,1391569403904⟩) (by decide +kernel) j t
    | ray23 t => exact miss (f:=⟨1779108038290,1174136684544⟩) (by decide +kernel) j t
    | ray24 t => exact miss (f:=⟨1779342873490,1391569403904⟩) (by decide +kernel) j t
    | ray25 t => exact miss (f:=⟨2089820169874,1391569403904⟩) (by decide +kernel) j t
    | ray26 t => exact miss (f:=⟨2225055016594,1391569403904⟩) (by decide +kernel) j t
    | ray27 t => exact miss (f:=⟨2379673839250,1391569403904⟩) (by decide +kernel) j t
    | ray28 t => exact miss (f:=⟨2399057815186,1391569403904⟩) (by decide +kernel) j t
    | ray29 t => exact miss (f:=⟨5004055690642,2972033482752⟩) (by decide +kernel) j t
    | ray30 t => exact miss (f:=⟨6005282197906,4696546738176⟩) (by decide +kernel) j t
    | ray31 t => exact miss (f:=⟨6244781145490,5283615080448⟩) (by decide +kernel) j t
    | ray32 t => exact miss (f:=⟨6728384849554,4174708211712⟩) (by decide +kernel) j t
    | ray33 t => exact miss (f:=⟨7346860140178,4174708211712⟩) (by decide +kernel) j t
    | ray34 t => exact miss (f:=⟨7482094986898,4174708211712⟩) (by decide +kernel) j t
    | ray35 t => exact miss (f:=⟨8005986172306,5283615080448⟩) (by decide +kernel) j t
    | ray36 t => exact miss (f:=⟨8100570277522,4174708211712⟩) (by decide +kernel) j t
    | ray37 t => exact miss (f:=⟨8896099005586,5283615080448⟩) (by decide +kernel) j t
    | ray38 t => exact miss (f:=⟨11101833147538,9393093476352⟩) (by decide +kernel) j t
    | ray39 t => exact miss (f:=⟨14232864306322,9393093476352⟩) (by decide +kernel) j t
    | ray40 t => exact miss (f:=⟨27023769890578,21134460321792⟩) (by decide +kernel) j t
    | ray41 t => exact miss (f:=⟨189640977565330,95105071448064⟩) (by decide +kernel) j t
    | ray42 t => exact miss (f:=⟨853384399043986,427972821516288⟩) (by decide +kernel) j t
    | ray43 t => exact miss (f:=⟨1517127820522642,760840571584512⟩) (by decide +kernel) j t



set_option maxHeartbeats 50000000 in
private theorem inside {f : Form} {rs : List Receipt} (book : Registered f rs) :
    rs.all (fun r => apart r.gate.form) = true := by
  cases book <;> decide +kernel

private def carryOK (f : Form) (g : Gate) : Bool :=
  apart g.form || decide
    (f = ⟨461746,373248⟩ ∧ g.form = ⟨820882,663552⟩)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem carry {f : Form} {gs : List Gate} (book : Book f gs) :
    gs.all (carryOK f) = true := by
  cases book <;> decide +kernel

/-! ## The unique CarrySix caller misses CheapSix -/

private def misses (d r : ℕ) (g : Form) : Bool :=
  let m := Nat.gcd d g.slope
  decide (r % m ≠ g.constant % m)

private def clear (g : Form) : Bool :=
  misses 14089640214528 755240169394 g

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

private theorem away {x : ℕ} {g : Form} (ok : clear g = true)
    (addr : x % 14089640214528 = 755240169394) (j : ℕ) : x ≠ value g j :=
  misses_value ok addr j

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem own_clear {rs : List Ticket} (book : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => clear r.gate.form) = true := by
  cases book <;> decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem carry_clear {f : Form} {gs : List Gate} (book : Book f gs) :
    gs.all (fun g => clear g.form) = true := by
  cases book <;> decide +kernel

/-- The caller class of the unique CarrySix contact misses every CheapSix branch. -/
theorem no_cheap {x : ℕ} (addr : x % 14089640214528 = 755240169394) : ¬ CheapSix x := by
  rintro (own | ⟨_,a,carry⟩ | image)
  · obtain ⟨_,rs,book,r,mem,t,eqn⟩ := own
    exact away (List.all_eq_true.mp (own_clear book) r mem) addr t eqn
  · obtain ⟨f,gs,book,g,mem,t,_,eqn⟩ := carry
    exact away (List.all_eq_true.mp (carry_clear book) g mem) addr t eqn
  · cases image with
    | ray0 t _ => exact away (g:=⟨123919282,63700992⟩) (by decide +kernel) addr t rfl
    | ray1 t _ => exact away (g:=⟨146867122,75497472⟩) (by decide +kernel) addr t rfl
    | ray2 t _ => exact away (g:=⟨363106738,339738624⟩) (by decide +kernel) addr t rfl
    | ray3 t _ => exact away (g:=⟨610846642,362797056⟩) (by decide +kernel) addr t rfl
    | ray4 t _ => exact away (g:=⟨1601921458,1207959552⟩) (by decide +kernel) addr t rfl
    | ray5 t _ => exact away (g:=⟨2316852658,1811939328⟩) (by decide +kernel) addr t rfl
    | ray6 t _ => exact away (g:=⟨3604323250,2717908992⟩) (by decide +kernel) addr t rfl
    | ray7 t _ => exact away (g:=⟨3672876466,2717908992⟩) (by decide +kernel) addr t rfl
    | ray8 t _ => exact away (g:=⟨4593941938,3623878656⟩) (by decide +kernel) addr t rfl
    | ray9 t _ => exact away (g:=⟨6107508658,3057647616⟩) (by decide +kernel) addr t rfl
    | ray10 t _ => exact away (g:=⟨6436764082,4831838208⟩) (by decide +kernel) addr t rfl
    | ray11 t _ => exact away (g:=⟨7422300082,5804752896⟩) (by decide +kernel) addr t rfl
    | ray12 t _ => exact away (g:=⟨10042519474,6879707136⟩) (by decide +kernel) addr t rfl
    | ray13 t _ => exact away (g:=⟨14119604146,9663676416⟩) (by decide +kernel) addr t rfl

private theorem parent_phase {j t : ℕ}
    (eq : value buyer j = value ⟨820882,663552⟩ t) :
    (value ⟨461746,373248⟩ t) % 14089640214528 = 755240169394 := by
  change 1342649190034+25048249270272*j = 820882+663552*t at eq
  have scaled : 663552*t = 663552*(2023426+37748736*j) := by
    have e2 : 820882+663552*t = 820882+663552*(2023426+37748736*j) :=
      calc _ = 1342649190034+25048249270272*j := eq.symm
        _ = _ := by ring
    exact Nat.add_left_cancel e2
  have tj : t = 2023426+37748736*j := Nat.eq_of_mul_eq_mul_left (by decide) scaled
  subst tj
  change (461746+373248*(2023426+37748736*j)) % 14089640214528 = 755240169394
  have e3 : 461746+373248*(2023426+37748736*j) = 755240169394+14089640214528*j := by ring
  rw [e3, Nat.add_mul_mod_self_left]

private theorem no_incoming {b c : ℕ} (price : CheapSix b)
    (path : Edge b c) (j : ℕ) : value buyer j ≠ c := by
  obtain ⟨f,gs,book,g,mem,t,rfl,rfl⟩ := path
  intro eq
  have ok := List.all_eq_true.mp (carry book) g mem
  rcases Bool.or_eq_true_iff.mp ok with far | contact
  · exact miss far j t eq
  obtain ⟨rfl,gate⟩ := of_decide_eq_true contact
  rw [gate] at eq
  exact no_cheap (parent_phase eq) price

/-- Neither an original licensed seed nor a later Interior edge reaches the lane. -/
theorem outside (j : ℕ) : ¬Shield (value buyer j) := by
  intro path
  generalize eq : value buyer j = c at path
  cases path with
  | seed _ license =>
    rcases license with start | ⟨b,price,edge⟩
    · exact direct start j eq
    · exact no_incoming price edge j eq
  | next _ step =>
    obtain ⟨_,f,rs,book,r,mem,t,_,dest⟩ := step
    exact miss (List.all_eq_true.mp (inside book) r mem) j t (eq.trans dest)

theorem outside' (t : ℕ) : ¬Shield (1342649190034+25048249270272*t) := outside t

#print axioms no_cheap
#print axioms outside
#print axioms outside'
end CollatzConjecture.Row314TransferLaneShield
