import Collatz.Community.Ledger.Row314ShieldFloor
import Collatz.Community.Ledger.CofactoredEvenHelpers

/-!
# A shared-source Shield representative on book b59049_36992

Source: @kelvinleung, note n-db28afd1ee (arithmetic cover n-3d1655d6ae). At book index
`j = 64+128z` of `Row314CarrySix.Book.b59049_36992`, gate 10 gives the caller
`C = 16897372886829970+32462531054272512z` and gate 9 the helper
`A = 4224343221707410+8115632763568128z`. Their common source
`B = 18128914354+34828517376z` is `CheapSix`: it is a `SixDonor` through the ticket
`tickets81_37[5] = ⟨69683122,47775744⟩` at `t = 378+729z`. Hence both `C` and `A` are current
even-height `Shield` and `Live`, both cost `2^30` on `Row314ShieldFloor.joint L`, and `A < C`.
With the contacts `(33,31;32,30)` this gives `Explicit'` and `Paid (joint L)` at `C` on the
unchanged common rank.

The proof follows the shape of `EvenWordCurrentTransfer` / `EvenWordShieldFloorTransfer`
(ray exclusions by a gcd test, the affine `along` transport, the `2^30` height-one price).
-/

namespace CollatzConjecture.B59049SharedSourceShield
open Function
open ThreeHeightSixGateCertificates (Gate value)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314MiddleFootprints (Allowed)
open Row314ShieldFloor (joint)
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1300

def caller (z : ℕ) := 16897372886829970+32462531054272512*z
def helper (z : ℕ) := 4224343221707410+8115632763568128*z
def source (z : ℕ) := 18128914354+34828517376*z

private theorem chart_mod (x d z M r : ℕ) (initial : x%M=r) (stride : d%M=0) :
    (x+d*z)%M=r := by
  rw [Nat.add_mod,Nat.mul_mod d z M,stride,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,initial]

private theorem along (x a v j : ℕ) (dvd : 2^j∣a) :
    shortcutStep^[j] (x+a*v)=shortcutStep^[j] x+(shortcutSlope j x*(a/2^j))*v := by
  have form : a*v=2^j*((a/2^j)*v) := by rw [←mul_assoc,Nat.mul_div_cancel' dvd]
  rw [form,shortcutIterate_add_pow,mul_assoc]

private theorem upper_chart (a d z : ℕ) (pos : 0<a) :
    9*(a+d*z)-1=(9*a-1)+(9*d)*z := by
  rw [mul_add,←mul_assoc]
  omega

/-! ## The book, the gates and the shared source -/

private abbrev book : ThreeHeightSixGateCertificates.Form := ⟨714655666,272097792⟩
private abbrev cGate : Gate := ⟨⟨666107359693714,253613523861504⟩,32,true⟩
private abbrev aGate : Gate := ⟨⟨166526839923346,63403380965376⟩,30,false⟩
private abbrev ticket : Row314FootOne.Ticket := ⟨⟨⟨69683122,47775744⟩,16,true⟩,0,9⟩

private theorem cMem : cGate∈Row314FootRank.b59049_36992 :=
  List.mem_iff_getElem.mpr ⟨10,by decide,rfl⟩
private theorem aMem : aGate∈Row314FootRank.b59049_36992 :=
  List.mem_iff_getElem.mpr ⟨9,by decide,rfl⟩
private theorem tMem : ticket∈Row314JointOwnOne.tickets81_37 :=
  List.mem_iff_getElem.mpr ⟨5,by decide,rfl⟩

private theorem source_book (z : ℕ) : source z=value book (64+128*z) := by
  show 18128914354+34828517376*z=714655666+272097792*(64+128*z); ring
private theorem caller_gate (z : ℕ) : caller z=value cGate.form (64+128*z) := by
  show 16897372886829970+32462531054272512*z=666107359693714+253613523861504*(64+128*z); ring
private theorem helper_gate (z : ℕ) : helper z=value aGate.form (64+128*z) := by
  show 4224343221707410+8115632763568128*z=166526839923346+63403380965376*(64+128*z); ring
private theorem source_ticket (z : ℕ) : source z=value ticket.gate.form (378+729*z) := by
  show 18128914354+34828517376*z=69683122+47775744*(378+729*z); ring

/-- The common earlier source is an actual companion-six donor, hence `CheapSix`. -/
theorem source_cheap (z : ℕ) : CheapSix (source z) := by
  refine Or.inl ⟨by unfold source; omega,_,.btickets81_37,ticket,tMem,378+729*z,source_ticket z⟩

theorem caller_edge (z : ℕ) : Row314CarrySix.Edge (source z) (caller z) :=
  ⟨book,_,.b59049_36992,cGate,cMem,64+128*z,source_book z,caller_gate z⟩

theorem helper_edge (z : ℕ) : Row314CarrySix.Edge (source z) (helper z) :=
  ⟨book,_,.b59049_36992,aGate,aMem,64+128*z,source_book z,helper_gate z⟩

private theorem seeds_ne : Row314RebookCompSix.seeds Row314FootRank.b59049_36992 ≠
    Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel

theorem caller_shield (z : ℕ) : Shield (caller z) := by
  have one : caller z%576=82 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have foot : caller z%cGate.form.slope=cGate.form.constant%cGate.form.slope :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact .seed (.seed (Or.inl ⟨one,_,.of59049_36992,seeds_ne,cGate,cMem,foot⟩))
    (Or.inr ⟨source z,source_cheap z,caller_edge z⟩)

theorem helper_shield (z : ℕ) : Shield (helper z) := by
  have one : helper z%576=82 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have foot : helper z%aGate.form.slope=aGate.form.constant%aGate.form.slope :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact .seed (.seed (Or.inl ⟨one,_,.of59049_36992,seeds_ne,aGate,aMem,foot⟩))
    (Or.inr ⟨source z,source_cheap z,helper_edge z⟩)

/-! ## Live and the `2^30` price on the joint rank -/

private theorem off_seed {n r : ℕ} (phase : n%4194304=r) (large : 278≤3*r)
    (outside : (3*r-278)%4194304≠0) : ¬ (2^22 : ℕ)∣3*n-278 := by
  rintro ⟨k,hk⟩
  have raw := Nat.mod_add_div n 4194304
  rw [phase] at raw
  change 3*n-278=4194304*k at hk
  exact outside (by omega)

private theorem live_one (n : ℕ) (one : n%576=82) (off : ¬ (2^22 : ℕ)∣3*n-278) : Live n := by
  have row : n%288=82 := by omega
  have even : (n/288)%2=0 := by omega
  have own : ¬ (2^6 : ℕ)∣46+162*(n/288) := by
    rintro ⟨k,eq⟩
    omega
  have comp : ¬ (2^7 : ℕ)∣56+216*(n/288) := by
    rintro ⟨k,eq⟩
    omega
  exact ThreeRow224Price.live_of_cheap (.inr (.inr ⟨row,own,comp,off⟩)) (.inr row)

private theorem price_joint {n L : ℕ} (one : n%576=82) (live : Live n) (held : Shield n) :
    joint L n=2^30*n := by
  have row : n%288=82 := by omega
  rw [show joint L n=Row314ShieldFloor.price' Allowed n*n from
    ThreeRow314Price.at_open314 live row,
    Row314ShieldFloor.non_five (by omega : n%2304≠2098)]
  change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade n*n=_
  rw [Row314TwoFamilyPrice.off_six grade (by omega : n%4608≠946),
    Row314FlexiblePrice.at_low grade one held] <;> rfl

theorem caller_live (z : ℕ) : Live (caller z) :=
  live_one _ (chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel))
    (off_seed (chart_mod _ _ _ _ 953234 (by decide +kernel) (by decide +kernel)) (by decide) (by decide))

theorem helper_live (z : ℕ) : Live (helper z) :=
  live_one _ (chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel))
    (off_seed (chart_mod _ _ _ _ 2335378 (by decide +kernel) (by decide +kernel)) (by decide) (by decide))

theorem caller_price (z L : ℕ) : joint L (caller z)=2^30*caller z :=
  price_joint (chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)) (caller_live z) (caller_shield z)

theorem helper_price (z L : ℕ) : joint L (helper z)=2^30*helper z :=
  price_joint (chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)) (helper_live z) (helper_shield z)

theorem affordable_joint (z L : ℕ) : joint L (helper z)<joint L (caller z) := by
  rw [helper_price,caller_price]
  exact Nat.mul_lt_mul_of_pos_left (by unfold caller helper; omega) (by decide)

/-! ## The ordinary contacts `(33,31;32,30)` -/

theorem lower (z : ℕ) : shortcutStep^[33] (caller z)=shortcutStep^[31] (helper z) := by
  unfold caller helper
  rw [along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[33] 16897372886829970=shortcutStep^[31] 4224343221707410 by decide +kernel,
    show shortcutSlope 33 16897372886829970*(32462531054272512/2^33)=
      shortcutSlope 31 4224343221707410*(8115632763568128/2^31) by decide +kernel]

theorem upper (z : ℕ) : shortcutStep^[32] (9*caller z-1)=shortcutStep^[30] (9*helper z-1) := by
  unfold caller helper
  rw [upper_chart _ _ _ (by decide +kernel),upper_chart _ _ _ (by decide +kernel),
    along _ _ _ _ (by decide +kernel),along _ _ _ _ (by decide +kernel),
    show shortcutStep^[32] (9*16897372886829970-1)=shortcutStep^[30] (9*4224343221707410-1) by decide +kernel,
    show shortcutSlope 32 (9*16897372886829970-1)*((9*32462531054272512)/2^32)=
      shortcutSlope 30 (9*4224343221707410-1)*((9*8115632763568128)/2^30) by decide +kernel]

/-! ## The named exclusions at `h = (C-82)/288` -/

private theorem phase_at (z : ℕ) : ∃ h, caller z=82+288*h ∧ h%7962624=1233930 := by
  have residue : caller z%2293235712=355371922 :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  let w := caller z/2293235712
  have raw := Nat.mod_add_div (caller z) 2293235712
  rw [residue] at raw
  change 355371922+2293235712*w=caller z at raw
  exact ⟨1233930+7962624*w,by omega,by omega⟩

private theorem no_mod {h b a : ℕ} (phase : h%7962624=1233930)
    (off : a % Nat.gcd 7962624 b ≠ 1233930 % Nat.gcd 7962624 b)
    (hit : h%b=a) : False := by
  let g := Nat.gcd 7962624 b
  have left : h%g=1233930%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have right : h%g=a%g := by
    rw [←hit, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right ..)]
  exact off (right.symm.trans left)

private theorem no_ray {h b a t : ℕ} (phase : h%7962624=1233930)
    (off : a % Nat.gcd 7962624 b ≠ 1233930 % Nat.gcd 7962624 b)
    (hit : h=a+b*t) : False := by
  let g := Nat.gcd 7962624 b
  have left : h%g=1233930%g := by
    rw [←phase, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..)]
  have zero : b%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right ..)
  have right : h%g=a%g := by
    rw [hit, Nat.add_mod, Nat.mul_mod b t g, zero, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  exact off (right.symm.trans left)

private theorem notCheap {h : ℕ} (p : h%7962624=1233930) :
    ¬Row314CheapOne.Cheap h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notSplice {h : ℕ} (p : h%7962624=1233930) :
    ¬Row314CheapOneSplice.Splice h := by
  rintro ⟨t,eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq

private theorem notInterior {h : ℕ} (p : h%7962624=1233930) :
    ¬Row314JointInterior.Interior h := by
  intro cell
  rcases cell with a|b|c
  · unfold Row314JointInterior.Part0 at a
    rcases a with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part1 at b
    rcases b with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> exact no_mod p (by decide +kernel) eq
  · unfold Row314JointInterior.Part2 at c
    exact no_mod p (by decide +kernel) c

private theorem named_off {h : ℕ} (p : h%7962624=1233930) :
    h%32768≠20871 ∧ ¬Row314CompSixCuts.Six h ∧ ¬Checked h := by
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨t,eq|eq|eq|eq|eq|eq⟩ <;> exact no_ray p (by decide +kernel) eq
  rintro (c|s|i|⟨v,r,_⟩)
  · exact notCheap p c
  · exact notSplice p s
  · exact notInterior p i
  omega

/-! ## Explicit′ and Paid on the joint rank -/

theorem paid_joint (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧ Row314CommonRank.Paid (joint L) h := by
  obtain ⟨h,form,phase⟩ := phase_at z
  have off := named_off phase
  have even : h%2=0 := by omega
  have inShield : Shield (82+288*h) := by
    rw [←form]
    exact caller_shield z
  have pos : 0<helper z := by unfold helper; omega
  have unit : helper z%9=1 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  refine ⟨h,form,⟨Or.inl ⟨even,inShield⟩,off.1,off.2.1,off.2.2⟩,Or.inr (Or.inr (Or.inl
    ⟨helper z,pos,unit,?_,⟨33,31,?_⟩,⟨32,30,?_⟩⟩))⟩
  · change _<joint L (82+288*h)
    rw [←form]
    exact affordable_joint z L
  · change shortcutStep^[33] (82+288*h)=_
    rw [←form]
    exact lower z
  change shortcutStep^[32] (9*(82+288*h)-1)=_
  rw [←form]
  exact upper z

#print axioms source_cheap
#print axioms caller_shield
#print axioms helper_shield
#print axioms affordable_joint
#print axioms lower
#print axioms upper
#print axioms paid_joint
end CollatzConjecture.B59049SharedSourceShield
