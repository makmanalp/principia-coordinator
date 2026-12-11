import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.Original54CrossedRank
import Collatz.Community.Ledger.OriginalPaidRayResidual

namespace CollatzConjecture.Row314ShieldOutsideCataloguePurchases
open ThreeHeightSixGateCertificates (Form value upper endpoint Safe safe_at)
open ThreeRow224Price (Live)
open private endpoint_value upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option exponentiation.threshold 2048
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def caller : Form := ⟨2117954962,2^136*3^8⟩
def helper : Form := ⟨1761221071666,2^152*3^4⟩
def freeCaller : Form := ⟨2977918354,2^92*3^8⟩

theorem crossed_chart (z : ℕ) : value caller z=398028178+859963392*(2+2^119*z) := by
  change 2117954962+(2^136*3^8)*z=_
  norm_num
  omega

theorem free_chart (z : ℕ) : value freeCaller z=398028178+859963392*(3+2^75*z) := by
  change 2977918354+(2^92*3^8)*z=_
  norm_num
  omega

theorem helper_gate (z : ℕ) :
    value helper z=833508135730+463856467968*(2+(helper.slope/463856467968)*z) := by
  have scale : helper.slope=463856467968*(helper.slope/463856467968) := by decide +kernel
  change 1761221071666+helper.slope*z=_
  conv_lhs => rw [scale]
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

theorem helper_live (z : ℕ) : Live (value helper z) :=
  ThreeRow224Price.live_of_cheap (safe_at (by decide +kernel : Safe helper) z).1
    (Or.inr (mod_val helper z _ _ (by decide) (by decide +kernel)))

private theorem low_contact : endpoint caller 136=endpoint (upper helper) 152 := by decide +kernel
private theorem high_contact : endpoint (upper caller) 79=endpoint helper 95 := by decide +kernel

theorem swapped {W : ℕ → ℕ} (z : ℕ) (cheaper : W (value helper z)<W (value caller z)) :
    Original54CrossedRank.Swapped W (value caller z) := by
  refine ⟨value helper z,79,95,136,152,?_,?_,cheaper,?_,?_⟩
  · change 0<1761221071666+(2^152*3^4)*z
    exact (by decide : 0<1761221071666).trans_le (Nat.le_add_right _ _)
  · exact (safe_at (by decide +kernel : Safe helper) z).2.2
  · rw [← upper_value caller z (by decide),endpoint_value _ _ _ (by decide +kernel),
      endpoint_value _ _ _ (by decide +kernel),high_contact]
  · rw [← upper_value helper z (by decide),endpoint_value _ _ _ (by decide +kernel),
      endpoint_value _ _ _ (by decide +kernel),low_contact]

theorem uniform_fee_iff (p : ℕ) :
    (∀ z, value helper z<p*value caller z) ↔ 832≤p := by
  constructor
  · intro pays
    have e := pays 0
    change 1761221071666<p*(2117954962+0) at e
    omega
  · intro hp z
    have base : helper.constant<832*caller.constant := by decide +kernel
    have step : helper.slope≤832*caller.slope := by decide +kernel
    have strict := Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right z step)
    rw [Nat.mul_assoc,←Nat.mul_add] at strict
    exact strict.trans_le (Nat.mul_le_mul_right (value caller z) hp)

private theorem free_contact : endpoint freeCaller 92=endpoint (upper freeCaller) 92 := by decide +kernel

theorem freely_merged (z : ℕ) : OriginalPaidRayResidual.Merged (value freeCaller z) := by
  refine ⟨92,?_⟩
  rw [← upper_value freeCaller z (by decide),endpoint_value _ _ _ (by decide +kernel),
    endpoint_value _ _ _ (by decide +kernel),free_contact]

#print axioms crossed_chart
#print axioms free_chart
#print axioms helper_gate
#print axioms helper_live
#print axioms swapped
#print axioms uniform_fee_iff
#print axioms freely_merged
end CollatzConjecture.Row314ShieldOutsideCataloguePurchases
