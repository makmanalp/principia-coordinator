import Collatz.Community.Ledger.B59049SharedSourceShield

/-!
# b59049_36992 gate 10: a two-helper chain through gates 8 and 9

Book `Row314FootRank.b59049_36992`, index `j = 20789 + 32768*z`
(source: research note n-b49ba12ba8 §4, from think-517bb2bb13fa).
With `C z` the gate-10 node, `A8 z` the gate-8 node and `A9 z` the gate-9 node,
three forced-prefix identities of affine forms connect

  C → 9*A8-1,   A8 → A9,   9*A9-1 → 9*C-1,

so for any `P` invariant under `shortcutStep`, the tripling agreements at `A8 z`
and `A9 z` give the tripling agreement at `C z`. Both helpers are smaller than
`C z`, and all three nodes are `82 mod 576`.
-/

namespace CollatzConjecture.Row314B59049Gate10TwoHelper

open Function
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

/-- Gate 10 at `j = 20789 + 32768*z`. -/
def C (z : ℕ) : ℕ := 5273037654916500370 + 8310407949893763072*z
/-- Gate 8 at `j = 20789 + 32768*z`. -/
def A8 (z : ℕ) : ℕ := 3616623905978386 + 5699868278390784*z
/-- Gate 9 at `j = 20789 + 32768*z`. -/
def A9 (z : ℕ) : ℕ := 1318259413729125010 + 2077601987473440768*z

private theorem iter_affine (k c t z : ℕ) :
    shortcutStep^[k] (c + 2^k*(t*z)) = shortcutStep^[k] c + shortcutSlope k c*t*z := by
  rw [shortcutIterate_add_pow, Nat.mul_assoc]

private theorem sub_one_of {x y : ℕ} (h : x = y + 1) : x - 1 = y := by
  rw [h, Nat.add_sub_cancel]

private theorem C_form (z : ℕ) : C z = 5273037654916500370 + 2^47*(59049*z) := by
  unfold C; ring

private theorem A8_form (z : ℕ) : A8 z = 3616623905978386 + 2^31*(2654208*z) := by
  unfold A8; ring

private theorem A9_form (z : ℕ) : A9 z = 1318259413729125010 + 2^30*(1934917632*z) := by
  unfold A9; ring

private theorem A8_up (z : ℕ) : 9*A8 z - 1 = 32549615153805473 + 2^46*(729*z) :=
  sub_one_of (by unfold A8; ring)

private theorem A9_up (z : ℕ) : 9*A9 z - 1 = 11864334723562125089 + 2^30*(17414258688*z) :=
  sub_one_of (by unfold A9; ring)

private theorem C_up (z : ℕ) : 9*C z - 1 = 47457338894248503329 + 2^32*(17414258688*z) :=
  sub_one_of (by unfold C; ring)

private theorem v1 : shortcutStep^[47] 5273037654916500370 =
    shortcutStep^[46] 32549615153805473 := by decide +kernel
private theorem s1 : shortcutSlope 47 5273037654916500370*59049 =
    shortcutSlope 46 32549615153805473*729 := by decide +kernel
private theorem v2 : shortcutStep^[31] 3616623905978386 =
    shortcutStep^[30] 1318259413729125010 := by decide +kernel
private theorem s2 : shortcutSlope 31 3616623905978386*2654208 =
    shortcutSlope 30 1318259413729125010*1934917632 := by decide +kernel
private theorem v3 : shortcutStep^[30] 11864334723562125089 =
    shortcutStep^[32] 47457338894248503329 := by decide +kernel
private theorem s3 : shortcutSlope 30 11864334723562125089*17414258688 =
    shortcutSlope 32 47457338894248503329*17414258688 := by decide +kernel

/-- (1) Gate 10 meets the upper image of gate 8. -/
theorem gate10_to_upper8 (z : ℕ) :
    shortcutStep^[47] (C z) = shortcutStep^[46] (9*A8 z - 1) := by
  rw [C_form, A8_up, iter_affine, iter_affine, v1, s1]

/-- (2) Gate 8 meets gate 9. -/
theorem gate8_to_gate9 (z : ℕ) :
    shortcutStep^[31] (A8 z) = shortcutStep^[30] (A9 z) := by
  rw [A8_form, A9_form, iter_affine, iter_affine, v2, s2]

/-- (3) The upper image of gate 9 meets the upper image of gate 10. -/
theorem upper9_to_upper10 (z : ℕ) :
    shortcutStep^[30] (9*A9 z - 1) = shortcutStep^[32] (9*C z - 1) := by
  rw [A9_up, C_up, iter_affine, iter_affine, v3, s3]

/-- (4) Both helpers are below gate 10, and all three nodes are `82 mod 576`. -/
theorem order_and_residues (z : ℕ) :
    A8 z < C z ∧ A9 z < C z ∧ C z % 576 = 82 ∧ A8 z % 576 = 82 ∧ A9 z % 576 = 82 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold A8 C; omega
  · unfold A9 C; omega
  · rw [show C z = 82 + 576*(9154579262007813 + 14427791579676672*z) by unfold C; ring,
      Nat.add_mul_mod_self_left]
  · rw [show A8 z = 82 + 576*(6278860947879 + 9895604649984*z) by unfold A8; ring,
      Nat.add_mul_mod_self_left]
  · rw [show A9 z = 82 + 576*(2288644815501953 + 3606947894919168*z) by unfold A9; ring,
      Nat.add_mul_mod_self_left]

private theorem iter_inv {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n) := by
  intro k
  induction k with
  | zero => intro n; exact Iff.rfl
  | succ k ih => intro n; rw [iterate_succ_apply]; exact (inv n).trans (ih _)

/-- (5) The two-helper chain: tripling agreement at gates 8 and 9 gives it at gate 10. -/
theorem two_helper_chain {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (h8 : P (A8 z) ↔ P (9*A8 z - 1)) (h9 : P (A9 z) ↔ P (9*A9 z - 1)) :
    P (C z) ↔ P (9*C z - 1) := by
  have e1 : P (C z) ↔ P (9*A8 z - 1) := by
    rw [iter_inv inv 47 (C z), gate10_to_upper8, ← iter_inv inv 46]
  have e2 : P (A8 z) ↔ P (A9 z) := by
    rw [iter_inv inv 31 (A8 z), gate8_to_gate9, ← iter_inv inv 30]
  have e3 : P (9*A9 z - 1) ↔ P (9*C z - 1) := by
    rw [iter_inv inv 30 (9*A9 z - 1), upper9_to_upper10, ← iter_inv inv 32]
  exact e1.trans (h8.symm.trans (e2.trans (h9.trans e3)))

/-! ## On the joint rank: the shared source, Shield, Live and the `2^30` price

The arithmetic below follows `B59049SharedSourceShield` (Pandoro27's landing of
@kelvinleung's representative at `j = 64+128z`); its helpers are private there, so the
small ones are restated here. -/

section Joint
open ThreeHeightSixGateCertificates (Gate value)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314MiddleFootprints (Allowed)
open Row314ShieldFloor (joint)

/-- The common source on the book at `j = 20789 + 32768*z`. -/
def B (z : ℕ) : ℕ := 5657355653554 + 8916100448256*z

private theorem chart_mod (x d z M r : ℕ) (initial : x%M=r) (stride : d%M=0) :
    (x+d*z)%M=r := by
  rw [Nat.add_mod,Nat.mul_mod d z M,stride,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod,initial]

private abbrev book : ThreeHeightSixGateCertificates.Form := ⟨714655666,272097792⟩
private abbrev g8 : Gate := ⟨⟨456863758354,173946175488⟩,31,true⟩
private abbrev g9 : Gate := ⟨⟨166526839923346,63403380965376⟩,30,false⟩
private abbrev g10 : Gate := ⟨⟨666107359693714,253613523861504⟩,32,true⟩
private abbrev ticket : Row314FootOne.Ticket := ⟨⟨⟨325358002,191102976⟩,18,false⟩,0,1⟩

private theorem m8 : g8∈Row314FootRank.b59049_36992 :=
  List.mem_iff_getElem.mpr ⟨8,by decide,rfl⟩
private theorem m9 : g9∈Row314FootRank.b59049_36992 :=
  List.mem_iff_getElem.mpr ⟨9,by decide,rfl⟩
private theorem m10 : g10∈Row314FootRank.b59049_36992 :=
  List.mem_iff_getElem.mpr ⟨10,by decide,rfl⟩
private theorem tMem : ticket∈Row314IndependentOwnOne.replace729_512 :=
  List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩

private theorem B_book (z : ℕ) : B z=value book (20789+32768*z) := by
  show 5657355653554+8916100448256*z=714655666+272097792*(20789+32768*z); ring
private theorem B_ticket (z : ℕ) : B z=value ticket.gate.form (29602+46656*z) := by
  show 5657355653554+8916100448256*z=325358002+191102976*(29602+46656*z); ring
private theorem A8_gate (z : ℕ) : A8 z=value g8.form (20789+32768*z) := by
  show 3616623905978386+5699868278390784*z=456863758354+173946175488*(20789+32768*z); ring
private theorem A9_gate (z : ℕ) : A9 z=value g9.form (20789+32768*z) := by
  show 1318259413729125010+2077601987473440768*z=166526839923346+63403380965376*(20789+32768*z); ring
private theorem C_gate (z : ℕ) : C z=value g10.form (20789+32768*z) := by
  show 5273037654916500370+8310407949893763072*z=666107359693714+253613523861504*(20789+32768*z); ring

/-- The source is an actual companion-six donor through ticket `replace729_512[1]`. -/
theorem source_cheap (z : ℕ) : CheapSix (B z) :=
  Or.inl ⟨chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel),_,.breplace729_512,ticket,tMem,
    29602+46656*z,B_ticket z⟩

theorem A8_edge (z : ℕ) : Row314CarrySix.Edge (B z) (A8 z) :=
  ⟨book,_,.b59049_36992,g8,m8,20789+32768*z,B_book z,A8_gate z⟩
theorem A9_edge (z : ℕ) : Row314CarrySix.Edge (B z) (A9 z) :=
  ⟨book,_,.b59049_36992,g9,m9,20789+32768*z,B_book z,A9_gate z⟩
theorem C_edge (z : ℕ) : Row314CarrySix.Edge (B z) (C z) :=
  ⟨book,_,.b59049_36992,g10,m10,20789+32768*z,B_book z,C_gate z⟩

private theorem seeds_ne : Row314RebookCompSix.seeds Row314FootRank.b59049_36992 ≠
    Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel

theorem A8_shield (z : ℕ) : Shield (A8 z) := by
  have one : A8 z%576=82 := (order_and_residues z).2.2.2.1
  have foot : A8 z%g8.form.slope=g8.form.constant%g8.form.slope :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact .seed (.seed (Or.inl ⟨one,_,.of59049_36992,seeds_ne,g8,m8,foot⟩))
    (Or.inr ⟨B z,source_cheap z,A8_edge z⟩)

theorem A9_shield (z : ℕ) : Shield (A9 z) := by
  have one : A9 z%576=82 := (order_and_residues z).2.2.2.2
  have foot : A9 z%g9.form.slope=g9.form.constant%g9.form.slope :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact .seed (.seed (Or.inl ⟨one,_,.of59049_36992,seeds_ne,g9,m9,foot⟩))
    (Or.inr ⟨B z,source_cheap z,A9_edge z⟩)

theorem C_shield (z : ℕ) : Shield (C z) := by
  have one : C z%576=82 := (order_and_residues z).2.2.1
  have foot : C z%g10.form.slope=g10.form.constant%g10.form.slope :=
    chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact .seed (.seed (Or.inl ⟨one,_,.of59049_36992,seeds_ne,g10,m10,foot⟩))
    (Or.inr ⟨B z,source_cheap z,C_edge z⟩)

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

theorem A8_live (z : ℕ) : Live (A8 z) :=
  live_one _ (order_and_residues z).2.2.2.1
    (off_seed (chart_mod _ _ _ _ 3389458 (by decide +kernel) (by decide +kernel)) (by decide) (by decide))
theorem A9_live (z : ℕ) : Live (A9 z) :=
  live_one _ (order_and_residues z).2.2.2.2
    (off_seed (chart_mod _ _ _ _ 2335378 (by decide +kernel) (by decide +kernel)) (by decide) (by decide))
theorem C_live (z : ℕ) : Live (C z) :=
  live_one _ (order_and_residues z).2.2.1
    (off_seed (chart_mod _ _ _ _ 953234 (by decide +kernel) (by decide +kernel)) (by decide) (by decide))

theorem A8_price (z L : ℕ) : joint L (A8 z)=2^30*A8 z :=
  price_joint (order_and_residues z).2.2.2.1 (A8_live z) (A8_shield z)
theorem A9_price (z L : ℕ) : joint L (A9 z)=2^30*A9 z :=
  price_joint (order_and_residues z).2.2.2.2 (A9_live z) (A9_shield z)
theorem C_price (z L : ℕ) : joint L (C z)=2^30*C z :=
  price_joint (order_and_residues z).2.2.1 (C_live z) (C_shield z)

/-- Gate 10 at `j = 20789 + 32768*z` is paid on the joint rank by the two-helper chain:
the agreements below `C z` at the cheaper helpers `A8 z`, `A9 z` give the agreement at `C z`. -/
theorem gate10_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z L : ℕ)
    (below : TriplingAgreementBelowWith (joint L) P (C z)) : P (C z) ↔ P (9*C z - 1) := by
  have ord := order_and_residues z
  have lt8 : joint L (A8 z)<joint L (C z) := by
    rw [A8_price,C_price]; exact Nat.mul_lt_mul_of_pos_left ord.1 (by decide)
  have lt9 : joint L (A9 z)<joint L (C z) := by
    rw [A9_price,C_price]; exact Nat.mul_lt_mul_of_pos_left ord.2.1 (by decide)
  have p8 : 0<A8 z := by unfold A8; omega
  have p9 : 0<A9 z := by unfold A9; omega
  have u8 : A8 z%9=1 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have u9 : A9 z%9=1 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  exact two_helper_chain inv z (below _ p8 u8 lt8) (below _ p9 u9 lt9)

end Joint

#print axioms two_helper_chain
#print axioms gate10_joint
end CollatzConjecture.Row314B59049Gate10TwoHelper
