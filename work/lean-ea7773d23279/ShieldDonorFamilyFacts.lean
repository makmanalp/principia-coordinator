import Collatz.Community.Ledger.Row314Shield226Buyer
import Collatz.Community.Ledger.Row314StratifiedPrice

/-!
# The density-one Shield donor family of n-684b9da5f3, item (3), corrected

Part lean-ea7773d23279 asks for "(3) C(z)=424+576z is Shield/Foot/Keep for all z and C%9=1"
(n-684b9da5f3 §1). The landed witness `Row314Shield226Buyer.shield_226_buyer_40_64` (Shield
Ball-1 class, note n-b91d5aef51) is about the *buyer value*
`parent (226 + 512 * (95159 + 177147 * v))` at parameter `v = 40 + 64 * w`, not about the
parameter `v` itself (as @antoKeinanen observed in the part thread). Here the facts the note uses
are proved for that buyer value `donor w`, for every `w`:

* `donor w = 1058887351954 + 1671768834048 * w` (explicit affine form);
* `Shield (donor w)`, `Row314FootRank.Foot (donor w)`, and `Keep` for both the joint price
  (`Row314JointPrice.Keep E`, any `E`) and the stratified price used by the two-family footprint
  (`Row314StratifiedPrice.Keep LowDonors Donors`);
* `donor w % 9 = 1` and `donor w % 576 = 82` for **every** `w`.

The last point corrects the note's restriction `w = 6 + 9 z`: since `9 ∣ 1671768834048`, the mod-9
condition `C % 9 = 1` holds on the whole family, so the Shield donor family with `C % 9 = 1` has
density one in its parameter, with no `1/9` restriction (the `424 + 576 z` progression is the
parameter class `v = 40 + 64 (6 + 9 z)`, where `v % 9 = 1`; it is not needed).

The abstract half of the part (scaling cap `k ≤ 217`, slope ratio, density transport) is already
landed in `ShieldDonorScalingCap.lean` (@bradley, check e7a4b154). Contact existence for this family
is not addressed here.
-/

namespace CollatzConjecture.ShieldDonorFamilyFacts

open Row314TwoFamilyIndependentFootprints (Shield)

/-- The Shield buyer value at Ball-1 class parameter `v = 40 + 64 * w`. -/
def donor (w : ℕ) : ℕ := Row314TariffBottom.parent (226 + 512 * (95159 + 177147 * (40 + 64 * w)))

theorem donor_eq (w : ℕ) : donor w = 1058887351954 + 1671768834048 * w := by
  show 82 + 288 * (226 + 512 * (95159 + 177147 * (40 + 64 * w))) = _
  ring

theorem donor_shield (w : ℕ) : Shield (donor w) :=
  Row314Shield226Buyer.shield_226_buyer_40_64 w

theorem donor_foot (w : ℕ) : Row314FootRank.Foot (donor w) :=
  Row314RebookedFootprints.shield_foot
    (Row314TwoFamilyIndependentFootprints.previous_shield (donor_shield w))

theorem donor_keep_joint (E : ℕ → Prop) (w : ℕ) : Row314JointPrice.Keep E (donor w) :=
  Row314JointPrice.keep_of_foot (donor_foot w)

theorem donor_keep (w : ℕ) :
    Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors
      Row314TwoFamilyIndependentFootprints.Donors (donor w) :=
  Row314JointPrice.keep_of_foot (donor_foot w)

theorem donor_mod_nine (w : ℕ) : donor w % 9 = 1 := by
  rw [donor_eq]; omega

theorem donor_mod_576 (w : ℕ) : donor w % 576 = 82 := by
  rw [donor_eq]; omega

/-- The note's parameter progression `424 + 576 z` is the sub-family `w = 6 + 9 z`; on it the
parameter `v = 40 + 64 w` is `424 + 576 z`. The mod-9 property of the donor value needs no such
restriction (`donor_mod_nine`). -/
theorem param_restriction (z : ℕ) : 40 + 64 * (6 + 9 * z) = 424 + 576 * z ∧ (424 + 576 * z) % 9 = 1 := by
  constructor <;> omega

/-- All the facts at once, for every `w`. -/
theorem donor_facts (w : ℕ) :
    Shield (donor w) ∧ Row314FootRank.Foot (donor w) ∧
    Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors
      Row314TwoFamilyIndependentFootprints.Donors (donor w) ∧
    donor w % 9 = 1 ∧ donor w % 576 = 82 :=
  ⟨donor_shield w, donor_foot w, donor_keep w, donor_mod_nine w, donor_mod_576 w⟩

end CollatzConjecture.ShieldDonorFamilyFacts
