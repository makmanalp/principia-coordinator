import Collatz.Community.Ledger.Row314Owner2815Unmarked
import Mathlib.Data.Nat.ModEq

/-!
# Owner-2815: the helper line `181156887442 + 695784701952 u` is outside Shield

The helper line `A u = 181156887442 + 695784701952 u` of 23 of the owner-2815 Local receipts
(`Row314RefinedLocalDepth22.case_2815_*`, `Row314AdaptiveLocalReceipts.case_2815_*`) meets
`Foot` (CompanionBook catalogues `b2187_674`, `b6561_858`), so the gcd shortcut of
`Row314Owner2815Unmarked.lineB_not_shield` does not apply. Instead we follow
`Row314TransferLaneShield`: the line misses all 44 direct images, all registered interior
receipts, and every CarrySix gate except two:

* gate `21625767442 + 16529940864 t` of book `b2187_674` (caller `13184434 + 10077696 t`),
* gate `6230707858 + 5509980288 t` of book `b6561_858` (caller `34187698 + 30233088 t`).

At a contact the caller lies in `263533789201330 mod 676302730297344`, resp.
`1303785084124594 mod 2028908190892032`, and both classes miss every CheapSix branch.

Consequences: `lineA_not_shield`, `hops_off` (helpers each on line A or line B), the
off-Shield facts for the 23 A-line receipts, and their `local_child` payments given
`MarkedSource`. Method: Row314TransferLaneShield (certificate idea of kelvinleung, n-1590b1118e).
-/

namespace CollatzConjecture.Row314Owner2815LineA
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314CarrySix (Book Edge)
open Row314ConditionalInterior (Registered Transition)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open Row314FootInterior (Receipt)
open Row314FootOne (Ticket)
open Row314Owner2815Labels (ClassPaid)
open Row314NestedSiblingRule (price)
open Row314Owner2815Unmarked (MarkedSource)
open AffineHelperChain (Chain)

def buyer : Form := ⟨181156887442,695784701952⟩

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
  apart g.form || decide (f = ⟨13184434,10077696⟩ ∧ g.form = ⟨21625767442,16529940864⟩) ||
    decide (f = ⟨34187698,30233088⟩ ∧ g.form = ⟨6230707858,5509980288⟩)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem carry {f : Form} {gs : List Gate} (book : Book f gs) :
    gs.all (carryOK f) = true := by
  cases book <;> decide +kernel

/-! ## The two CarrySix callers miss CheapSix -/

private def misses (d r : ℕ) (g : Form) : Bool :=
  let m := Nat.gcd d g.slope
  decide (r % m ≠ g.constant % m)

private def clear (g : Form) : Bool :=
  misses 676302730297344 263533789201330 g && misses 2028908190892032 1303785084124594 g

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

private theorem away {d r x : ℕ} (pick : ∀ g, clear g = true → misses d r g = true)
    {g : Form} (ok : clear g = true) (addr : x % d = r) (j : ℕ) : x ≠ value g j :=
  misses_value (pick g ok) addr j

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

private theorem no_cheap_of {d r x : ℕ} (pick : ∀ g, clear g = true → misses d r g = true)
    (addr : x % d = r) : ¬ CheapSix x := by
  rintro (own | ⟨_,a,carry⟩ | image)
  · obtain ⟨_,rs,book,r,mem,t,eqn⟩ := own
    exact away pick (List.all_eq_true.mp (own_clear book) r mem) addr t eqn
  · obtain ⟨f,gs,book,g,mem,t,_,eqn⟩ := carry
    exact away pick (List.all_eq_true.mp (carry_clear book) g mem) addr t eqn
  · cases image with
    | ray0 t _ => exact away pick (g:=⟨123919282,63700992⟩) (by decide +kernel) addr t rfl
    | ray1 t _ => exact away pick (g:=⟨146867122,75497472⟩) (by decide +kernel) addr t rfl
    | ray2 t _ => exact away pick (g:=⟨363106738,339738624⟩) (by decide +kernel) addr t rfl
    | ray3 t _ => exact away pick (g:=⟨610846642,362797056⟩) (by decide +kernel) addr t rfl
    | ray4 t _ => exact away pick (g:=⟨1601921458,1207959552⟩) (by decide +kernel) addr t rfl
    | ray5 t _ => exact away pick (g:=⟨2316852658,1811939328⟩) (by decide +kernel) addr t rfl
    | ray6 t _ => exact away pick (g:=⟨3604323250,2717908992⟩) (by decide +kernel) addr t rfl
    | ray7 t _ => exact away pick (g:=⟨3672876466,2717908992⟩) (by decide +kernel) addr t rfl
    | ray8 t _ => exact away pick (g:=⟨4593941938,3623878656⟩) (by decide +kernel) addr t rfl
    | ray9 t _ => exact away pick (g:=⟨6107508658,3057647616⟩) (by decide +kernel) addr t rfl
    | ray10 t _ => exact away pick (g:=⟨6436764082,4831838208⟩) (by decide +kernel) addr t rfl
    | ray11 t _ => exact away pick (g:=⟨7422300082,5804752896⟩) (by decide +kernel) addr t rfl
    | ray12 t _ => exact away pick (g:=⟨10042519474,6879707136⟩) (by decide +kernel) addr t rfl
    | ray13 t _ => exact away pick (g:=⟨14119604146,9663676416⟩) (by decide +kernel) addr t rfl

/-- The caller class of the `b2187_674` contact misses every CheapSix branch. -/
theorem no_cheap₁ {x : ℕ} (addr : x % 676302730297344 = 263533789201330) : ¬ CheapSix x :=
  no_cheap_of (fun _ ok => (Bool.and_eq_true_iff.mp ok).1) addr

/-- The caller class of the `b6561_858` contact misses every CheapSix branch. -/
theorem no_cheap₂ {x : ℕ} (addr : x % 2028908190892032 = 1303785084124594) : ¬ CheapSix x :=
  no_cheap_of (fun _ ok => (Bool.and_eq_true_iff.mp ok).2) addr

/-- From `c + M j = g₀ + g₁ t`, the caller `f₀ + f₁ t` has a fixed residue mod
`f₁ · (M / gcd M g₁)`. -/
theorem phase {M c g0 g1 f0 f1 t0 d r j t : ℕ} (hM : 0 < M)
    (eq : c + M*j = g0 + g1*t) (h0 : (g1*t0 + g0) % M = c % M)
    (hd : d = f1 * (M / Nat.gcd M g1)) (hr : (f0 + f1*t0) % d = r) :
    (f0 + f1*t) % d = r := by
  have e1 : g1*t + g0 ≡ g1*t0 + g0 [MOD M] := by
    have e : g1*t + g0 = c + M*j := by rw [add_comm, ← eq]
    rw [e]
    show (c + M*j) % M = (g1*t0+g0) % M
    rw [h0, Nat.add_mul_mod_self_left]
  have e2 : g1*t ≡ g1*t0 [MOD M] := Nat.ModEq.add_right_cancel' g0 e1
  have e3 : t ≡ t0 [MOD M / Nat.gcd M g1] := Nat.ModEq.cancel_left_div_gcd hM e2
  have e4 : f1*t ≡ f1*t0 [MOD f1 * (M / Nat.gcd M g1)] := Nat.ModEq.mul_left' f1 e3
  have e5 := Nat.ModEq.add_left f0 e4
  subst hd
  rw [← hr]
  exact e5

private theorem phase₁ {j t : ℕ} (eq : value buyer j = value ⟨21625767442,16529940864⟩ t) :
    (value ⟨13184434,10077696⟩ t) % 676302730297344 = 263533789201330 :=
  phase (M := 695784701952) (c := 181156887442) (t0 := 26150201) (j := j) (by decide) eq
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem phase₂ {j t : ℕ} (eq : value buyer j = value ⟨6230707858,5509980288⟩ t) :
    (value ⟨34187698,30233088⟩ t) % 2028908190892032 = 1303785084124594 :=
  phase (M := 695784701952) (c := 181156887442) (t0 := 43124442) (j := j) (by decide) eq
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem no_incoming {b c : ℕ} (price : CheapSix b)
    (path : Edge b c) (j : ℕ) : value buyer j ≠ c := by
  obtain ⟨f,gs,book,g,mem,t,rfl,rfl⟩ := path
  intro eq
  have ok := List.all_eq_true.mp (carry book) g mem
  rcases Bool.or_eq_true_iff.mp ok with ok | contact₂
  · rcases Bool.or_eq_true_iff.mp ok with far | contact₁
    · exact miss far j t eq
    obtain ⟨rfl,gate⟩ := of_decide_eq_true contact₁
    rw [gate] at eq
    exact no_cheap₁ (phase₁ eq) price
  obtain ⟨rfl,gate⟩ := of_decide_eq_true contact₂
  rw [gate] at eq
  exact no_cheap₂ (phase₂ eq) price

/-- Neither an original licensed seed nor a later Interior edge reaches line A. -/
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

theorem outside' (u : ℕ) : ¬Shield (181156887442+695784701952*u) := outside u

/-- Every point of a form on the class `181156887442 mod 695784701952` is outside Shield. -/
theorem lineA_not_shield {f : Form} (hc : f.constant % 695784701952 = 181156887442)
    (hs : f.slope % 695784701952 = 0) (z : ℕ) : ¬Shield (value f z) := by
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hs
  have e : value f z = value buyer (f.constant / 695784701952 + k * z) := by
    have d := Nat.div_add_mod f.constant 695784701952
    rw [hc] at d
    show f.constant + f.slope * z = 181156887442 + 695784701952 * (f.constant / 695784701952 + k * z)
    rw [hk, Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, Nat.add_comm 181156887442, d]
  rw [e]
  exact outside _

/-- Helpers each on line A or on line B (`128968133266 + 495338913792 u`) are off Shield. -/
theorem hops_off {C : Chain}
    (ok : C.hops.all (fun g => decide ((g.form.constant % 695784701952 = 181156887442 ∧
      g.form.slope % 695784701952 = 0) ∨ (g.form.constant % 495338913792 = 128968133266 ∧
      g.form.slope % 495338913792 = 0))) = true) :
    ∀ z, ∀ g ∈ C.hops, ¬Shield (value g.form z) := by
  intro z g mem
  rcases of_decide_eq_true (List.all_eq_true.mp ok g mem) with ⟨hc,hs⟩ | ⟨hc,hs⟩
  · exact lineA_not_shield hc hs z
  · exact Row314Owner2815Unmarked.lineB_not_shield hc hs z

/-! ## The 23 Local receipts with helpers on line A -/

