import Collatz.Community.Ledger.Row314IndependentSynchronized
import Collatz.Community.Ledger.Row314IntegerAnchorsPrice

/-! The integer anchors h₀ = -17, -9, -4 (`Row314IntegerAnchorsPrice`, note n-513c463bbf; cells
from note n-3468577785) instantiated at the current stock Independent rank
`Row314TwoFamilyIndependentFootprints.weight L`, i.e. on `Row314IndependentSynchronized.Remaining`.

* Helper fee 1: each helper c lies in a literal `Row314JointInterior.Donors` receipt gate
  (b41472_15538[16] for -17, b41472_22194[0] for -9 and -4) on its whole cylinder, so it is
  `LowDonors`; with c ≡ 2098 mod 2304 and c not Raised, `Row314StratifiedPrice.of_A` gives fee 1.
* Caller fee: at -4 (own height one) a Remaining member has a Shield parent, fee 2^30
  (`Row314FlexiblePrice.at_low`). At -17 and -9 (companion five) a Remaining member has a Keep
  parent; if that parent is not on the Floor tariff its fee is 2^65 (Middle) or 2^94, so ≥ 2^65.
* Guard (`Live314`) holds on all three cylinders (it depends only on h mod 2^17).

Result: `remaining_iff` — `Remaining L P` is equivalent to the same statement with the extra
hypothesis `¬Cut h`, where `Cut` is the whole -4 cylinder plus the non-Floor parts of the -17
and -9 cylinders. What stays open there: only callers with `Floor LowDonors (parent h)` at -17 and -9. -/

namespace CollatzConjecture.Row314IntegerAnchorsIndependent

open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors weight)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314IntegerAnchors (aff_mod)

set_option exponentiation.threshold 2048

noncomputable abbrev fee := Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade

theorem not_raised {b : ℕ} (five : b%2304=2098) (r : b%9437184 ≠ 6010930) :
    ¬Row314OwnThreeFourFive.Raised b := by
  unfold Row314OwnThreeFourFive.Raised; omega

/-- A companion-five `LowDonors` point that is not Raised has fee one. -/
theorem low_fee {b : ℕ} (five : b%2304=2098) (r : b%9437184 ≠ 6010930) (hit : LowDonors b) :
    fee b = 1 := by
  unfold fee
  rw [Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_not_one grade (by omega)]
  exact Row314StratifiedPrice.of_A grade five (not_raised five r) hit

/-- An own-one Shield parent has fee 2^30. -/
theorem shield_fee {b : ℕ} (one : b%576=82) (hit : Shield b) : fee b = 2^30 := by
  unfold fee
  rw [Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_low grade one hit]
  rfl

/-- A protected companion-five parent off the Floor tariff has fee at least 2^65. -/
theorem five_fee {b : ℕ} (five : b%2304=2098) (r : b%9437184 ≠ 6010930)
    (keep : Row314StratifiedPrice.Keep LowDonors Donors b)
    (off : ¬Row314StratifiedPrice.Floor LowDonors b) : 2^65 ≤ fee b := by
  unfold fee
  rw [Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_not_one grade (by omega),
    Row314StratifiedPrice.price, if_pos ⟨five, not_raised five r⟩, if_neg (not_not_intro keep),
    if_neg off]
  split <;> decide

theorem guard_res {x : ℕ}
    (hx : x % 131072 = 131055 ∨ x % 131072 = 131063 ∨ x % 131072 = 131068) :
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

theorem caller_five {x : ℕ} (hx : x % 131072 = 131055 ∨ x % 131072 = 131063) :
    (82+288*x)%2304=2098 ∧ (82+288*x)%9437184 ≠ 6010930 ∧ x%8=7 := by omega

theorem caller_one {x : ℕ} (hx : x % 131072 = 131068) : (82+288*x)%576=82 ∧ x%2=0 := by omega

theorem tight_five {h : ℕ} (odd : h%8=7)
    (tight : Row314TariffBottom.Tight Shield (Row314StratifiedPrice.Keep LowDonors Donors) h) :
    Row314StratifiedPrice.Keep LowDonors Donors (82+288*h) := by
  rcases tight with ⟨e,_⟩|⟨_,k⟩
  · omega
  · exact k

theorem tight_one {h : ℕ} (even : h%2=0)
    (tight : Row314TariffBottom.Tight Shield (Row314StratifiedPrice.Keep LowDonors Donors) h) :
    Shield (82+288*h) := by
  rcases tight with ⟨_,s⟩|⟨e,_⟩
  · exact s
  · omega

/-! ### h₀ = -17 -/
namespace A17
open Row314IntegerAnchors.M17

private abbrev gate : Row314FootInterior.Receipt := ⟨⟨⟨183584291122,77309411328⟩,33,false⟩,none⟩

theorem cc_eq (z : ℕ) : cc z = 8556641551540548458198976821554 + 8556641551540548460102746636288*z := by
  show 82+288*(29710560942849126590968669519+29710560942849126597578981376*z) = _
  ring

theorem helper_low (z : ℕ) : LowDonors (cc z) := by
  have mem : gate ∈ Row314JointInterior.b41472_15538 :=
    List.mem_iff_getElem.mpr ⟨16, by decide, rfl⟩
  refine Or.inr (Or.inl ⟨_, .b41472_15538Path, gate, mem, ?_⟩)
  show cc z % 77309411328 = 183584291122 % 77309411328
  rw [cc_eq]
  exact (aff_mod (by norm_num)).trans (by norm_num)

theorem helper_fee (z : ℕ) : fee (cc z) = 1 := by
  have m1 : cc z % 2304 = 2098 := by rw [cc_eq]; exact (aff_mod (by norm_num)).trans (by norm_num)
  have m2 : cc z % 9437184 = 2750770 := by rw [cc_eq]; exact (aff_mod (by norm_num)).trans (by norm_num)
  exact low_fee m1 (by omega) (helper_low z)

theorem hh_res (z : ℕ) : hh z % 131072 = 131055 := (aff_mod (by norm_num)).trans (by norm_num)

/-- Every Remaining-scope member of the -17 cylinder whose parent is off the Floor is Paid. -/
theorem paid {L z : ℕ}
    (tight : Row314TariffBottom.Tight Shield (Row314StratifiedPrice.Keep LowDonors Donors) (hh z))
    (off : ¬Row314StratifiedPrice.Floor LowDonors (BB z)) :
    Row314CommonRank.Paid (weight L) (hh z) := by
  obtain ⟨five, r, odd⟩ := caller_five (Or.inl (hh_res z))
  have high := five_fee five r (tight_five odd tight) off
  exact Row314IntegerAnchors.M17.paid (price := fee) (mult := Row314TariffBottom.ceiling Row314FootRank.high)
    (guard_res (Or.inl (hh_res z))) (by rw [helper_fee, Nat.one_mul]; exact high)
    (Row314TwoFamilyPrice.positive _ _ _ _ _ _)

end A17

/-! ### h₀ = -9 -/
namespace A9
open Row314IntegerAnchors.M9

private abbrev gate : Row314FootInterior.Receipt := ⟨⟨⟨463603762,301989888⟩,25,false⟩,none⟩

theorem cc_eq (z : ℕ) : cc z = 373845373814507589254195719558006834 + 373845373814507589254195735703846912*z := by
  show 82+288*(1298074214633706907132624026243079+1298074214633706907132624082305024*z) = _
  ring

theorem helper_low (z : ℕ) : LowDonors (cc z) := by
  have mem : gate ∈ Row314JointInterior.b41472_22194 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  refine Or.inr (Or.inl ⟨_, .b41472_22194Path, gate, mem, ?_⟩)
  show cc z % 301989888 = 463603762 % 301989888
  rw [cc_eq]
  exact (aff_mod (by norm_num)).trans (by norm_num)

theorem helper_fee (z : ℕ) : fee (cc z) = 1 := by
  have m1 : cc z % 2304 = 2098 := by rw [cc_eq]; exact (aff_mod (by norm_num)).trans (by norm_num)
  have m2 : cc z % 9437184 = 1181746 := by rw [cc_eq]; exact (aff_mod (by norm_num)).trans (by norm_num)
  exact low_fee m1 (by omega) (helper_low z)

theorem hh_res (z : ℕ) : hh z % 131072 = 131063 := (aff_mod (by norm_num)).trans (by norm_num)

/-- Every Remaining-scope member of the -9 cylinder whose parent is off the Floor is Paid. -/
theorem paid {L z : ℕ}
    (tight : Row314TariffBottom.Tight Shield (Row314StratifiedPrice.Keep LowDonors Donors) (hh z))
    (off : ¬Row314StratifiedPrice.Floor LowDonors (BB z)) :
    Row314CommonRank.Paid (weight L) (hh z) := by
  obtain ⟨five, r, odd⟩ := caller_five (Or.inr (hh_res z))
  have high := five_fee five r (tight_five odd tight) off
  exact Row314IntegerAnchors.M9.paid (price := fee) (mult := Row314TariffBottom.ceiling Row314FootRank.high)
    (guard_res (Or.inr (Or.inl (hh_res z)))) (by rw [helper_fee, Nat.one_mul]; exact high)
    (Row314TwoFamilyPrice.positive _ _ _ _ _ _)

end A9

/-! ### h₀ = -4 -/
namespace A4
open Row314IntegerAnchors.M4

private abbrev gate : Row314FootInterior.Receipt := ⟨⟨⟨463603762,301989888⟩,25,false⟩,none⟩

theorem cc_eq (z : ℕ) : cc z = 78489583923103497379096903102475807098930 + 78489583923103497379096903102494066868224*z := by
  show 82+288*(272533277510776032566308691328040996871+272533277510776032566308691328104398848*z) = _
  ring

theorem helper_low (z : ℕ) : LowDonors (cc z) := by
  have mem : gate ∈ Row314JointInterior.b41472_22194 :=
    List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩
  refine Or.inr (Or.inl ⟨_, .b41472_22194Path, gate, mem, ?_⟩)
  show cc z % 301989888 = 463603762 % 301989888
  rw [cc_eq]
  exact (aff_mod (by norm_num)).trans (by norm_num)

theorem helper_fee (z : ℕ) : fee (cc z) = 1 := by
  have m1 : cc z % 2304 = 2098 := by rw [cc_eq]; exact (aff_mod (by norm_num)).trans (by norm_num)
  have m2 : cc z % 9437184 = 1181746 := by rw [cc_eq]; exact (aff_mod (by norm_num)).trans (by norm_num)
  exact low_fee m1 (by omega) (helper_low z)

theorem hh_res (z : ℕ) : hh z % 131072 = 131068 := (aff_mod (by norm_num)).trans (by norm_num)

/-- Every Remaining-scope member of the -4 cylinder is Paid (its parent is Shield, fee 2^30). -/
theorem paid {L z : ℕ}
    (tight : Row314TariffBottom.Tight Shield (Row314StratifiedPrice.Keep LowDonors Donors) (hh z)) :
    Row314CommonRank.Paid (weight L) (hh z) := by
  obtain ⟨one, even⟩ := caller_one (hh_res z)
  have high := shield_fee one (tight_one even tight)
  exact Row314IntegerAnchors.M4.paid_of_fees (price := fee) (mult := Row314TariffBottom.ceiling Row314FootRank.high)
    (guard_res (Or.inr (Or.inr (hh_res z)))) (helper_fee z) high

end A4

/-- The removed part of the three anchor cylinders. -/
def Cut (h : ℕ) : Prop :=
  (∃ z, h = Row314IntegerAnchors.M4.hh z) ∨
  (∃ z, h = Row314IntegerAnchors.M17.hh z ∧ ¬Row314StratifiedPrice.Floor LowDonors (82+288*h)) ∨
  (∃ z, h = Row314IntegerAnchors.M9.hh z ∧ ¬Row314StratifiedPrice.Floor LowDonors (82+288*h))

theorem cut_paid {L h : ℕ}
    (tight : Row314TariffBottom.Tight Shield (Row314StratifiedPrice.Keep LowDonors Donors) h)
    (cut : Cut h) : Row314CommonRank.Paid (weight L) h := by
  rcases cut with ⟨z,rfl⟩|⟨z,rfl,off⟩|⟨z,rfl,off⟩
  · exact A4.paid tight
  · exact A17.paid tight off
  · exact A9.paid tight off

/-- `Row314IndependentSynchronized.Remaining` with the anchor cut removed. -/
def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314TariffBottom.Tight Shield (Row314StratifiedPrice.Keep LowDonors
      Row314TwoFamilyIndependentFootprints.Donors) h →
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

#print axioms A17.paid
#print axioms A9.paid
#print axioms A4.paid
#print axioms remaining_iff
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314IntegerAnchorsIndependent
