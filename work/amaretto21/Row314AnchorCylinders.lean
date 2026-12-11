import Collatz.Community.Ledger.Row314IntegerAnchorsIndependent
import Collatz.Community.Ledger.Row314MiddleRaise
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314DirectSupport
import Collatz.Community.Ledger.Row314VirtualLocalRays
import Collatz.Community.Ledger.Row314JointInteriorCore

/-! Whole anchor cylinders at row 314 (findings note n-909602e7a7, Doofus7; builds on
`Row314IntegerAnchorsIndependent`, note n-8fd3453183, Amaretto18).

1. Floor is empty on the two companion-five cylinders (2-adic). Every `LowDonors` disjunct lies in
   a pure congruence gate: the 485 ExtraCheap gates (`Called`, `DirectSupport.Donors` and
   `VirtualLocalRays.Donors` are subsets) and the 576 `Row314JointInterior` receipt gates.
   For each gate C mod S, the residue R mod M below differs from C modulo gcd(S, M); this is one
   `decide +kernel` per gate list. Test points: B ≡ 257330 mod 2^18 (h ≡ 8175 mod 2^13, i.e. h ≡ −17),
   B ≡ 128562 mod 2^17 (h ≡ 4087 mod 2^12, i.e. h ≡ −9), and the 1007-image source
   parent(4775+8192t) ≡ 64562 mod 2^18 for every t. Hence `image_low_empty`, `floor_off_17`,
   `floor_off_9`; the 127-ray needs h ≡ 31 mod 32, which neither class has.
2. New anchor cell 2^66 ∣ 3h+2: h = 49191317529892137642 + 2^66 z (h even, own height one),
   helper c = 452984832 B + 11847635506 with T^48 B = T^72 c and T^71 (9B−1) = T^95 (9c−1);
   c ≡ 674009650 mod 2^27·3^2 is the receipt gate `b41472_23140[0]`, so c is `LowDonors`, fee 1;
   the Shield caller has fee 2^30 and c < 2^30 B.
3. `Cut` is now four WHOLE cylinders (−4 mod 2^99, −17 mod 2^66, −9 mod 2^85, and the 2^66 cell),
   Paid both at `Row314TwoFamilyIndependentFootprints.weight L` and, for every E, at
   `Row314MiddleRaise.weight E L` (the helpers are Floor, hence never Promoted).
   `remaining_iff` and `open_steps_iff_remaining` are restated with `¬Cut h`. -/

namespace CollatzConjecture.Row314AnchorCylinders

open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Shield weight)
open Row314IntegerAnchorsIndependent (fee low_fee shield_fee five_fee tight_five tight_one
  caller_five caller_one guard_res)
open private iterate_value upper_value from Collatz.Ledger.TriplingLowerPositiveAffine

set_option exponentiation.threshold 2048
set_option maxRecDepth 40000

/-! ### 1. The 2-adic gate check -/

/-- The three test points (residue R modulo M). -/
def pts : List (ℕ × ℕ) := [(257330, 262144), (128562, 131072), (64562, 262144)]

def miss (R M C S : ℕ) : Bool := decide (R % Nat.gcd S M ≠ C % Nat.gcd S M)

def cheapOK (gs : List Gate) : Bool :=
  gs.all fun g => pts.all fun p => miss p.1 p.2 g.form.constant g.form.slope

def interiorOK (rs : List Row314FootInterior.Receipt) : Bool :=
  rs.all fun r => pts.all fun p => miss p.1 p.2 r.gate.form.constant r.gate.form.slope

theorem known_ok {gs : List Gate} (k : Row314JointCheap.Known gs) : cheapOK gs = true := by
  cases k <;> decide +kernel

theorem path_ok {rs : List Row314FootInterior.Receipt} (k : Row314JointInterior.PathData rs) :
    interiorOK rs = true := by
  cases k <;> decide +kernel

theorem agree {b M R S C : ℕ} (hR : b % M = R) (h : b % S = C % S) :
    R % Nat.gcd S M = C % Nat.gcd S M := by
  rw [← hR, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right S M),
    ← Nat.mod_mod_of_dvd b (Nat.gcd_dvd_left S M), h, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left S M)]

theorem cheap_off {b R M : ℕ} (p : (R, M) ∈ pts) (hR : b % M = R) :
    ¬Row314JointCheap.ExtraCheap b := by
  rintro ⟨gs, k, g, mem, e⟩
  have hm : miss R M g.form.constant g.form.slope = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (known_ok k) g mem) (R, M) p
  have hne : R % Nat.gcd g.form.slope M ≠ g.form.constant % Nat.gcd g.form.slope M :=
    of_decide_eq_true hm
  exact hne (agree hR e)

theorem interior_off {b R M : ℕ} (p : (R, M) ∈ pts) (hR : b % M = R) :
    ¬Row314JointInterior.Donors b := by
  rintro ⟨rs, k, r, mem, e⟩
  have hm : miss R M r.gate.form.constant r.gate.form.slope = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (path_ok k) r mem) (R, M) p
  have hne : R % Nat.gcd r.gate.form.slope M ≠ r.gate.form.constant % Nat.gcd r.gate.form.slope M :=
    of_decide_eq_true hm
  exact hne (agree hR e)

theorem low_off {b R M : ℕ} (p : (R, M) ∈ pts) (hR : b % M = R) : ¬LowDonors b := by
  rintro (h|h|h|h)
  · exact cheap_off p hR (Row314FootCallerCheap.called_in_original h)
  · exact interior_off p hR h
  · exact cheap_off p hR (Row314DirectSupport.subset_cheap h)
  · exact cheap_off p hR (Row314VirtualLocalRays.donors_are_extraCheap h)

theorem src_res (t : ℕ) : (82+288*(4775+8192*t)) % 262144 = 64562 := by omega

/-- The 1007-image of `LowDonors` is empty. -/
theorem image_low_empty (b : ℕ) : ¬Row314StratifiedPrice.Image LowDonors b := by
  rintro ⟨t, -, hit⟩
  exact low_off (R := 64562) (M := 262144) (by decide) (src_res t) hit

theorem res17 {h : ℕ} (c : h % 8192 = 8175) : (82+288*h) % 262144 = 257330 := by omega
theorem res9 {h : ℕ} (c : h % 4096 = 4087) : (82+288*h) % 131072 = 128562 := by omega
theorem ray_off {h t : ℕ} (c : h % 32 = 15 ∨ h % 32 = 23) (e : 82+288*h = 82+288*(127+288*t)) :
    False := by omega

/-- Floor is empty on h ≡ −17 mod 2^13. -/
theorem floor_off_17 {h : ℕ} (c : h % 8192 = 8175) :
    ¬Row314StratifiedPrice.Floor LowDonors (82+288*h) := by
  rintro (hit|⟨t,e,-⟩|img)
  · exact low_off (R := 257330) (M := 262144) (by decide) (res17 c) hit
  · exact ray_off (by omega) e
  · exact image_low_empty _ img

/-- Floor is empty on h ≡ −9 mod 2^12. -/
theorem floor_off_9 {h : ℕ} (c : h % 4096 = 4087) :
    ¬Row314StratifiedPrice.Floor LowDonors (82+288*h) := by
  rintro (hit|⟨t,e,-⟩|img)
  · exact low_off (R := 128562) (M := 131072) (by decide) (res9 c) hit
  · exact ray_off (by omega) e
  · exact image_low_empty _ img

/-! ### 2. The anchor cell 2^66 ∣ 3h+2 -/
namespace M66
open Row314IntegerAnchors (joinEq aff_mod lt_aff row9 row288 live_parent order_gen)

abbrev hh (z : ℕ) : ℕ := 49191317529892137642+73786976294838206464*z
abbrev BB (z : ℕ) : ℕ := 82+288*hh z
abbrev hc (z : ℕ) : ℕ := 22282920707136844948052358615+33424381060705267422276354048*z
abbrev cc (z : ℕ) : ℕ := 82+288*hc z

private abbrev fa : TriplingLowerAffineForm := ⟨14167099448608935640978,21250649172913403461632⟩
private abbrev fc : TriplingLowerAffineForm :=
  ⟨6417481163655411345039079281202,9626221745483117017615589965824⟩

theorem cc_form (z : ℕ) :
    cc z = 6417481163655411345039079281202+9626221745483117017615589965824*z := by
  show 82+288*(22282920707136844948052358615+33424381060705267422276354048*z) = _
  ring

theorem cc_eq (z : ℕ) : cc z = 452984832*BB z+11847635506 := by
  show 82+288*(22282920707136844948052358615+33424381060705267422276354048*z) =
    452984832*(82+288*(49191317529892137642+73786976294838206464*z))+11847635506
  ring

theorem three_h (z : ℕ) : (3*hh z+2) % 73786976294838206464 = 0 ∧ hh z % 2 = 0 := by
  show (3*(49191317529892137642+73786976294838206464*z)+2) % 73786976294838206464 = 0 ∧
    (49191317529892137642+73786976294838206464*z) % 2 = 0
  constructor
  · rw [show 3*(49191317529892137642+73786976294838206464*z)+2 =
      147573952589676412928+(73786976294838206464*3)*z by ring]
    exact (aff_mod (by norm_num)).trans (by norm_num)
  · exact (aff_mod (by norm_num)).trans (by norm_num)

private theorem eB (z : ℕ) : BB z = fa.value z := by
  show 82+288*(49191317529892137642+73786976294838206464*z) =
    14167099448608935640978+21250649172913403461632*z
  ring
private theorem ec (z : ℕ) : cc z = fc.value z := cc_form z

theorem low_arm (z : ℕ) : shortcutStep^[48] (BB z) = shortcutStep^[72] (cc z) := by
  rw [eB, ec]; exact joinEq (i:=48) (j:=72) (by decide +kernel) z

theorem high_arm (z : ℕ) : shortcutStep^[71] (9*BB z-1) = shortcutStep^[95] (9*cc z-1) := by
  rw [eB, ec, ← upper_value (a:=fa) (by decide) z, ← upper_value (a:=fc) (by decide) z]
  exact joinEq (i:=71) (j:=95) (by decide +kernel) z

/-- `Live314` depends only on x mod 2^17; these two residues pass all three tests. -/
theorem guard66 {x : ℕ} (hx : x % 131072 = 43690 ∨ x % 131072 = 112087) :
    Row314CommonRank.Guard x := by
  show ¬ _
  rintro (e|e|⟨g,w,eq,_⟩)
  · omega
  · omega
  · obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow 4 (by omega : 11≤g+11))
    rw [hv, Nat.mul_assoc] at eq
    have eq' : 3*(82+288*x) = 278+4^11*(v*w) := eq
    clear eq
    omega

theorem hh_res (z : ℕ) : hh z % 131072 = 43690 := (aff_mod (by norm_num)).trans (by norm_num)
theorem hc_res (z : ℕ) : hc z % 131072 = 112087 := (aff_mod (by norm_num)).trans (by norm_num)

theorem helper_live (z : ℕ) : Live (cc z) := live_parent (guard66 (Or.inr (hc_res z)))

theorem helper_lt (z : ℕ) : cc z < 2^30 * BB z := by
  rw [ec, eB]
  simp only [fa, fc, TriplingLowerAffineForm.value]
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact lt_aff (by norm_num) (by norm_num)

theorem parent_pos (z : ℕ) : 0 < BB z := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 82 _)
theorem helper_pos (z : ℕ) : 0 < cc z := Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 82 _)

private abbrev gate : Row314FootInterior.Receipt := ⟨⟨⟨1881969202,1207959552⟩,27,false⟩,none⟩

/-- The helper lies in the receipt gate `b41472_23140[0]` on the whole cell. -/
theorem helper_low (z : ℕ) : LowDonors (cc z) := by
  have mem : gate ∈ Row314JointInterior.b41472_23140 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  refine Or.inr (Or.inl ⟨_, .b41472_23140Path, gate, mem, ?_⟩)
  show cc z % 1207959552 = 1881969202 % 1207959552
  rw [cc_form]
  exact (aff_mod (by norm_num)).trans (by norm_num)

theorem helper_fee (z : ℕ) : fee (cc z) = 1 := by
  have m1 : cc z % 2304 = 2098 := by
    rw [cc_form]; exact (aff_mod (by norm_num)).trans (by norm_num)
  have m2 : cc z % 9437184 = 3969586 := by
    rw [cc_form]; exact (aff_mod (by norm_num)).trans (by norm_num)
  exact low_fee m1 (by omega) (helper_low z)

theorem paid_of_order {W : ℕ → ℕ} (z : ℕ) (order : W (cc z) < W (BB z)) :
    Row314CommonRank.Paid W (hh z) :=
  Or.inr (Or.inr (Or.inl ⟨cc z, helper_pos z, row9 _, order,
    ⟨48,72,low_arm z⟩, ⟨71,95,high_arm z⟩⟩))

/-- Rank-generic: fee 1 at the helper and 2^30 at the caller give `Paid`. -/
theorem paid_of_fees {L mult z : ℕ} {price : ℕ → ℕ}
    (low : price (cc z) = 1) (high : price (BB z) = 2^30) :
    Row314CommonRank.Paid (ThreeRow314Price.weight L price mult) (hh z) :=
  paid_of_order z (order_gen (helper_live z) (row288 _)
    (live_parent (guard66 (Or.inl (hh_res z)))) (row288 _) (helper_lt z) (parent_pos z)
    (by rw [low, high, Nat.one_mul]) (by rw [high]; positivity))

theorem caller_aux {x : ℕ} (hx : x % 131072 = 43690) : (82+288*x)%576=82 ∧ x%2=0 := by omega
theorem caller (z : ℕ) : BB z % 576 = 82 ∧ hh z % 2 = 0 := caller_aux (hh_res z)

end M66

/-! ### 3. Paid on the four whole cylinders -/

theorem down17 {x : ℕ} (hx : x % 131072 = 131055) : x % 8192 = 8175 := by omega
theorem down9 {x : ℕ} (hx : x % 131072 = 131063) : x % 4096 = 4087 := by omega
theorem not_five {x : ℕ} (hx : (82+288*x)%576=82) : (82+288*x)%2304 ≠ 2098 := by omega

abbrev TightH (h : ℕ) : Prop :=
  Row314TariffBottom.Tight Shield
    (Row314StratifiedPrice.Keep LowDonors Row314TwoFamilyIndependentFootprints.Donors) h

theorem off17 (z : ℕ) :
    ¬Row314StratifiedPrice.Floor LowDonors (Row314IntegerAnchors.M17.BB z) :=
  floor_off_17 (down17 (Row314IntegerAnchorsIndependent.A17.hh_res z))

theorem off9 (z : ℕ) :
    ¬Row314StratifiedPrice.Floor LowDonors (Row314IntegerAnchors.M9.BB z) :=
  floor_off_9 (down9 (Row314IntegerAnchorsIndependent.A9.hh_res z))

/-- The whole −17 cylinder (h ≡ −17 mod 2^66) is Paid at the Independent weight. -/
theorem paid17 {L z : ℕ} (tight : TightH (Row314IntegerAnchors.M17.hh z)) :
    Row314CommonRank.Paid (weight L) (Row314IntegerAnchors.M17.hh z) :=
  Row314IntegerAnchorsIndependent.A17.paid tight (off17 z)

/-- The whole −9 cylinder (h ≡ −9 mod 2^85) is Paid at the Independent weight. -/
theorem paid9 {L z : ℕ} (tight : TightH (Row314IntegerAnchors.M9.hh z)) :
    Row314CommonRank.Paid (weight L) (Row314IntegerAnchors.M9.hh z) :=
  Row314IntegerAnchorsIndependent.A9.paid tight (off9 z)

/-- The whole cell 2^66 ∣ 3h+2 (h ≡ 49191317529892137642 mod 2^66) is Paid at the Independent weight. -/
theorem paid66 {L z : ℕ} (tight : TightH (M66.hh z)) :
    Row314CommonRank.Paid (weight L) (M66.hh z) := by
  obtain ⟨one, even⟩ := M66.caller z
  exact M66.paid_of_fees (price := fee) (mult := Row314TariffBottom.ceiling Row314FootRank.high)
    (M66.helper_fee z) (shield_fee one (tight_one even tight))

/-! At `Row314MiddleRaise.weight E L`, for every E: the helpers are `LowDonors`, hence Floor, hence
not Promoted, so their fee stays 1; callers keep at least their Independent fee (`old_le`). -/

theorem raise_low {E : ℕ → Prop} {c : ℕ} (low : LowDonors c) (fee1 : fee c = 1) :
    Row314MiddleRaise.price E c = 1 :=
  (Row314MiddleRaise.at_floor (Or.inl low)).trans fee1

theorem raise17 {E : ℕ → Prop} {L z : ℕ} (tight : TightH (Row314IntegerAnchors.M17.hh z)) :
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) (Row314IntegerAnchors.M17.hh z) := by
  obtain ⟨five, r, odd⟩ := caller_five (Or.inl (Row314IntegerAnchorsIndependent.A17.hh_res z))
  have high := (five_fee five r (tight_five odd tight) (off17 z)).trans (Row314MiddleRaise.old_le E _)
  have low := raise_low (E := E) (Row314IntegerAnchorsIndependent.A17.helper_low z)
    (Row314IntegerAnchorsIndependent.A17.helper_fee z)
  exact Row314IntegerAnchors.M17.paid (price := Row314MiddleRaise.price E)
    (mult := Row314TariffBottom.ceiling Row314FootRank.high)
    (guard_res (Or.inl (Row314IntegerAnchorsIndependent.A17.hh_res z)))
    (by rw [low, Nat.one_mul]; exact high) (Row314MiddleRaise.positive E _)

theorem raise9 {E : ℕ → Prop} {L z : ℕ} (tight : TightH (Row314IntegerAnchors.M9.hh z)) :
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) (Row314IntegerAnchors.M9.hh z) := by
  obtain ⟨five, r, odd⟩ := caller_five (Or.inr (Row314IntegerAnchorsIndependent.A9.hh_res z))
  have high := (five_fee five r (tight_five odd tight) (off9 z)).trans (Row314MiddleRaise.old_le E _)
  have low := raise_low (E := E) (Row314IntegerAnchorsIndependent.A9.helper_low z)
    (Row314IntegerAnchorsIndependent.A9.helper_fee z)
  exact Row314IntegerAnchors.M9.paid (price := Row314MiddleRaise.price E)
    (mult := Row314TariffBottom.ceiling Row314FootRank.high)
    (guard_res (Or.inr (Or.inl (Row314IntegerAnchorsIndependent.A9.hh_res z))))
    (by rw [low, Nat.one_mul]; exact high) (Row314MiddleRaise.positive E _)

theorem raise4 {E : ℕ → Prop} {L z : ℕ} (tight : TightH (Row314IntegerAnchors.M4.hh z)) :
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) (Row314IntegerAnchors.M4.hh z) := by
  obtain ⟨one, even⟩ := caller_one (Row314IntegerAnchorsIndependent.A4.hh_res z)
  have high : Row314MiddleRaise.price E (Row314IntegerAnchors.M4.BB z) = 2^30 :=
    (Row314MiddleRaise.non_five (not_five one)).trans (shield_fee one (tight_one even tight))
  have low := raise_low (E := E) (Row314IntegerAnchorsIndependent.A4.helper_low z)
    (Row314IntegerAnchorsIndependent.A4.helper_fee z)
  exact Row314IntegerAnchors.M4.paid_of_fees (price := Row314MiddleRaise.price E)
    (mult := Row314TariffBottom.ceiling Row314FootRank.high)
    (guard_res (Or.inr (Or.inr (Row314IntegerAnchorsIndependent.A4.hh_res z)))) low high

theorem raise66 {E : ℕ → Prop} {L z : ℕ} (tight : TightH (M66.hh z)) :
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) (M66.hh z) := by
  obtain ⟨one, even⟩ := M66.caller z
  have high : Row314MiddleRaise.price E (M66.BB z) = 2^30 :=
    (Row314MiddleRaise.non_five (not_five one)).trans (shield_fee one (tight_one even tight))
  exact M66.paid_of_fees (price := Row314MiddleRaise.price E)
    (mult := Row314TariffBottom.ceiling Row314FootRank.high)
    (raise_low (M66.helper_low z) (M66.helper_fee z)) high

/-- The removed part: four whole cylinders. -/
def Cut (h : ℕ) : Prop :=
  (∃ z, h = Row314IntegerAnchors.M4.hh z) ∨ (∃ z, h = Row314IntegerAnchors.M17.hh z) ∨
  (∃ z, h = Row314IntegerAnchors.M9.hh z) ∨ (∃ z, h = M66.hh z)

theorem cut_paid {L h : ℕ} (tight : TightH h) (cut : Cut h) :
    Row314CommonRank.Paid (weight L) h := by
  rcases cut with ⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩
  · exact Row314IntegerAnchorsIndependent.A4.paid tight
  · exact paid17 tight
  · exact paid9 tight
  · exact paid66 tight

/-- The same cut is Paid at the raised weight `Row314MiddleRaise.weight E L`, for every E. -/
theorem cut_paid_raise {E : ℕ → Prop} {L h : ℕ} (tight : TightH h) (cut : Cut h) :
    Row314CommonRank.Paid (Row314MiddleRaise.weight E L) h := by
  rcases cut with ⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩|⟨z,rfl⟩
  · exact raise4 tight
  · exact raise17 tight
  · exact raise9 tight
  · exact raise66 tight

/-- `Row314IndependentSynchronized.Remaining` with the four whole cylinders removed. -/
def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, TightH h →
    h%32768≠20871 → ¬ Row314CompSixCuts.Six h →
    ¬ Row314CommonRank.Paid (weight L) h →
    ¬ Row314TwoFamilyIndependentFootprints.Checked h →
    ¬ Row314IndependentSynchronized.Selected h → ¬ Cut h →
    Row314TariffBottom.Goal (weight L) P h

theorem remaining_iff (L : ℕ) (P : ℕ → Prop) :
    Row314IndependentSynchronized.Remaining L P ↔ Remaining L P := by
  constructor
  · intro old h tight special six paid checked sel _
    exact old h tight special six paid checked sel
  · intro next h tight special six paid checked sel
    by_cases cut : Cut h
    · exact (paid (cut_paid tight cut)).elim
    · exact next h tight special six paid checked sel cut

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  (Row314IndependentSynchronized.open_steps_iff_remaining big).trans (remaining_iff L ReachesOne)

#print axioms image_low_empty
#print axioms floor_off_17
#print axioms floor_off_9
#print axioms M66.low_arm
#print axioms M66.high_arm
#print axioms paid66
#print axioms cut_paid
#print axioms cut_paid_raise
#print axioms remaining_iff
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314AnchorCylinders
