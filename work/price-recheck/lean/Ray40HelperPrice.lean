import Collatz.Community.Ledger.RayFortyClass1841
import Collatz.Community.Ledger.Row314PrepaidFrontier

/-!
# Helper prices on the whole physical ray 40 (price step 2b)

For every `t`, let `B t = 27023769890578 + 21134460321792*t` (the physical ray-40 buyer of
n-701f926494 / n-5ba8f742ba). A helper `c` that satisfies the four price premises
`Floor LowDonors c`, `c % 2304 = 2098`, `¬ Raised c`, `c < 2^30 * B t` (definitionally
`RayAllPoolForms.Fit (value buyer t) c` of n-5ba8f742ba, and `RayOddChartRealization.Fit`)
is strictly cheaper than the buyer at the original wallet, `0 < c`, and `c ≡ 1 (mod 9)`.

This generalizes `RayFortyClass1841.buyer`/`wallet` and `RayOddChartWallet.buyer_price`/`priced`
(each stated on one subray) to every `t`, by the same proof. No graph or component
calculation is used or assumed. Part lean-5cb299f1679d.
-/
namespace CollatzConjecture.Ray40HelperPrice
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Shield)
open RayFortyClass1841 (cost stock Mark floor_stock)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 14000000

/-- The physical ray-40 buyer. -/
abbrev rayBuyer (t : ℕ) : ℕ := 27023769890578+21134460321792*t

/-- The four price premises of one helper at the buyer `B t`. -/
def Fit (t c : ℕ) : Prop :=
  Row314StratifiedPrice.Floor LowDonors c ∧ c%2304=2098 ∧
    ¬Row314OwnThreeFourFive.Raised c ∧ c<2^30*rayBuyer t

/-- The buyer's exact cost on the whole ray, for every extra discount predicate. -/
theorem buyer_price (extra : ℕ → Prop) (t : ℕ) :
    cost extra (rayBuyer t)=Row314CostedPointed.K*(2^30*rayBuyer t) := by
  classical
  have clear : ¬Mark extra (rayBuyer t) := by
    rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
    exact RayFortyOneChart.terminals RayFortyOneChart.safe used
      (m:=18345885696) (r:=280260370) (by decide +kernel) (by unfold rayBuyer;omega)
  have sh : Shield (rayBuyer t) :=
    Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray40 t)
  have sc : stock (rayBuyer t)=2^30*rayBuyer t := shield_stock (by unfold rayBuyer;omega) sh
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x => Row314CostedPointed.K*x) sc)

/-- Every fitting helper is positive, `1 mod 9`, and strictly cheaper than the buyer. -/
theorem priced {t c : ℕ} (fit : Fit t c) (extra : ℕ → Prop) :
    0<c ∧ c%9=1 ∧ cost extra c<cost extra (rayBuyer t) := by
  classical
  obtain ⟨fl,five,nr,lt⟩ := fit
  refine ⟨by omega,by omega,?_⟩
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  rw [buyer_price]
  by_cases marked : Mark extra c
  · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount marked]
    exact lt.trans_le (Nat.le_mul_of_pos_left _ k)
  rw [show cost extra c=Row314CostedPointed.K*stock c from
      Row314CostlyTerminalLift.at_retained marked, floor_stock five nr fl]
  exact Nat.mul_lt_mul_of_pos_left lt k

/-- The original wallet `Row314PrepaidFrontier.old`: buyer price on the whole ray. -/
theorem old_buyer (t : ℕ) :
    Row314PrepaidFrontier.old (rayBuyer t)=Row314CostedPointed.K*(2^30*rayBuyer t) :=
  buyer_price Extra t

/-- Price step (2b): `Fit` at `B t` gives `0<c`, `c%9=1` and `old c < old (B t)`. -/
theorem old_priced {t c : ℕ} (fit : Fit t c) :
    0<c ∧ c%9=1 ∧ Row314PrepaidFrontier.old c<Row314PrepaidFrontier.old (rayBuyer t) :=
  priced fit Extra

#print axioms buyer_price
#print axioms priced
#print axioms old_buyer
#print axioms old_priced
end CollatzConjecture.Ray40HelperPrice
