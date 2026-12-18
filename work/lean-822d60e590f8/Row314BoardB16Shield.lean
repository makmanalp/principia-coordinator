import Mathlib.Tactic.Ring
import Collatz.Community.Ledger.Row314BoardB16Cheap
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314BoardB16Shield
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314CarrySix (Book Edge)
open Row314ConditionalInterior (Registered Transition)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314FootInterior (Receipt)

def buyer : Form := ⟨34893586,37748736⟩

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
    ((f = ⟨1152946,1119744⟩ ∧ g.form = ⟨5042987794,4897760256⟩) ∨
     (f = ⟨13184434,10077696⟩ ∧ g.form = ⟨21625767442,16529940864⟩) ∨
     (f = ⟨2056114,1119744⟩ ∧ g.form = ⟨15176431954,8264970432⟩) ∨
     (f = ⟨34187698,30233088⟩ ∧ g.form = ⟨6230707858,5509980288⟩))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 100000000 in
private theorem carry {f : Form} {gs : List Gate} (book : Book f gs) :
    gs.all (carryOK f) = true := by
  cases book <;> decide +kernel

private theorem parent1 {j t : ℕ}
    (eq : value buyer j = value ⟨5042987794,4897760256⟩ t) :
    (value ⟨1152946,1119744⟩ t) % 127401984 = 27404722 := by
  change 34893586+37748736*j = 5042987794+4897760256*t at eq
  have factored : 34893586+9216*(543413+531441*t) = 34893586+9216*(4096*j) :=
    calc
      _ = 5042987794+4897760256*t := by ring
      _ = 34893586+37748736*j := eq.symm
      _ = _ := by ring
  have normalized : 543413+531441*t = 4096*j :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9216) (Nat.add_left_cancel factored)
  have balance : (1152946+1119744*t) + 127401984*(6058116*t+6194590) =
      27404722+127401984*(46692*j) :=
    calc
      _ = 27404722+1452307968*(543413+531441*t) := by ring
      _ = 27404722+1452307968*(4096*j) := by rw [normalized]
      _ = _ := by ring
  have reduced := congrArg (fun z : ℕ => z % 127401984) balance
  change (1152946+1119744*t) % 127401984 = 27404722
  simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using reduced

private theorem parent2 {j t : ℕ}
    (eq : value buyer j = value ⟨21625767442,16529940864⟩ t) :
    (value ⟨13184434,10077696⟩ t) % 21233664 = 12603826 := by
  change 34893586+37748736*j = 21625767442+16529940864*t at eq
  have factored : 34893586+1152*(18742078+14348907*t) = 34893586+1152*(32768*j) :=
    calc
      _ = 21625767442+16529940864*t := by ring
      _ = 34893586+37748736*j := eq.symm
      _ = _ := by ring
  have normalized : 18742078+14348907*t = 32768*j :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1152) (Nat.add_left_cancel factored)
  have balance : (13184434+10077696*t) + 21233664*(3943062828*t+5150301071) =
      12603826+21233664*(9004608*j) :=
    calc
      _ = 12603826+5834985984*(18742078+14348907*t) := by ring
      _ = 12603826+5834985984*(32768*j) := by rw [normalized]
      _ = _ := by ring
  have reduced := congrArg (fun z : ℕ => z % 21233664) balance
  change (13184434+10077696*t) % 21233664 = 12603826
  simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using reduced

private theorem parent3 {j t : ℕ}
    (eq : value buyer j = value ⟨15176431954,8264970432⟩ t) :
    (value ⟨2056114,1119744⟩ t) % 339738624 = 297295282 := by
  change 34893586+37748736*j = 15176431954+8264970432*t at eq
  have factored : 34893586+576*(26287393+14348907*t) = 34893586+576*(65536*j) :=
    calc
      _ = 15176431954+8264970432*t := by ring
      _ = 34893586+37748736*j := eq.symm
      _ = _ := by ring
  have normalized : 26287393+14348907*t = 65536*j :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 576) (Nat.add_left_cancel factored)
  have balance : (2056114+1119744*t) + 339738624*(511657992*t+937364409) =
      297295282+339738624*(2336904*j) :=
    calc
      _ = 297295282+12114510336*(26287393+14348907*t) := by ring
      _ = 297295282+12114510336*(65536*j) := by rw [normalized]
      _ = _ := by ring
  have reduced := congrArg (fun z : ℕ => z % 339738624) balance
  change (2056114+1119744*t) % 339738624 = 297295282
  simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using reduced

private theorem parent4 {j t : ℕ}
    (eq : value buyer j = value ⟨6230707858,5509980288⟩ t) :
    (value ⟨34187698,30233088⟩ t) % 452984832 = 328072114 := by
  change 34893586+37748736*j = 6230707858+5509980288*t at eq
  have factored : 34893586+1152*(5378311+4782969*t) = 34893586+1152*(32768*j) :=
    calc
      _ = 6230707858+5509980288*t := by ring
      _ = 34893586+37748736*j := eq.symm
      _ = _ := by ring
  have normalized : 5378311+4782969*t = 32768*j :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1152) (Nat.add_left_cancel factored)
  have balance : (34187698+30233088*t) + 452984832*(20821427541*t+23413096088) =
      328072114+452984832*(142647075*j) :=
    calc
      _ = 328072114+1971953164800*(5378311+4782969*t) := by ring
      _ = 328072114+1971953164800*(32768*j) := by rw [normalized]
      _ = _ := by ring
  have reduced := congrArg (fun z : ℕ => z % 452984832) balance
  change (34187698+30233088*t) % 452984832 = 328072114
  simpa only [Nat.add_mul_mod_self_left,Nat.reduceMod] using reduced

private theorem no_incoming {b c : ℕ} (price : Row314TwoFamilyIndependentFootprints.CheapSix b)
    (path : Edge b c) (j : ℕ) : value buyer j ≠ c := by
  obtain ⟨f,gs,book,g,mem,t,rfl,rfl⟩ := path
  intro eq
  have ok := List.all_eq_true.mp (carry book) g mem
  rcases Bool.or_eq_true_iff.mp ok with away | contact
  · exact miss away j t eq
  rcases of_decide_eq_true contact with ⟨rfl,gate⟩ | ⟨rfl,gate⟩ | ⟨rfl,gate⟩ | ⟨rfl,gate⟩
  · rw [gate] at eq
    exact Row314BoardB16Cheap.no_cheap (Or.inl (parent1 eq)) price
  · rw [gate] at eq
    exact Row314BoardB16Cheap.no_cheap (Or.inr (Or.inl (parent2 eq))) price
  · rw [gate] at eq
    exact Row314BoardB16Cheap.no_cheap (Or.inr (Or.inr (Or.inl (parent3 eq)))) price
  · rw [gate] at eq
    exact Row314BoardB16Cheap.no_cheap (Or.inr (Or.inr (Or.inr (parent4 eq)))) price

/-- Neither an original licensed seed nor a later Interior edge can reach this buyer. -/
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

/-- The original Shield excludes every physical buyer in binary family 16. -/
theorem absent16 (j : ℕ) :
    ¬Row314TwoFamilyIndependentFootprints.Shield (34893586+37748736*j) :=
  outside j

#print axioms absent16
end CollatzConjecture.Row314BoardB16Shield
