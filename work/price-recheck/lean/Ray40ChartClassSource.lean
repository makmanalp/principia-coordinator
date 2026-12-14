import Collatz.Community.Ledger.Ray40HelperPrice
import Collatz.Community.Ledger.Row314ResidualBuyerRank

/-!
# The ray-40 chart class 280260370 mod 18345885696

Every `b ≡ 280260370 (mod 18345885696)` is unmarked (`RayFortyOneChart.terminals` with
the chart `(18345885696, 280260370)` of `RayFortyOneChart.charts`), so a Shield there has the
exact retained price `K * (2^30 * b)`, and a non-Shield parent in the class is never a
`Row314ResidualBuyerRank.Source`. The class contains both 3-adic neighbour rays
`27023769890578 + 2^30*3^8*e + 2^30*3^9*n` (note n-5527af8e25). The `clear` step mirrors
`Ray40HelperPrice.buyer_price`. Part lean-45464d2b6381 (statements by Dingus28, n-5527af8e25).
-/
namespace CollatzConjecture.Ray40ChartClassSource
open Row314TwoFamilyIndependentFootprints (Shield)
open RayFortyClass1841 (cost stock Mark)
open Row314CommonRank (parent)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 14000000

/-- (a) The chart class is unmarked, for every extra discount predicate. -/
theorem unmarked (extra : ℕ → Prop) {b : ℕ} (chart : b % 18345885696 = 280260370) :
    ¬ Mark extra b := by
  rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
  exact RayFortyOneChart.terminals RayFortyOneChart.safe used
    (m:=18345885696) (r:=280260370) (by decide +kernel) chart

/-- (b) A Shield in the chart class has the exact retained price. -/
theorem shield_price (extra : ℕ → Prop) {b : ℕ} (chart : b % 18345885696 = 280260370)
    (sh : Shield b) : cost extra b = Row314CostedPointed.K * (2^30 * b) := by
  classical
  have sc : stock b = 2^30*b := shield_stock (by omega) sh
  exact (Row314CostlyTerminalLift.at_retained (unmarked extra chart)).trans
    (congrArg (fun x => Row314CostedPointed.K*x) sc)

/-- (c) A non-Shield parent in the chart class is not a residual-buyer source. -/
theorem not_source {h : ℕ} (chart : parent h % 18345885696 = 280260370)
    (ns : ¬ Shield (parent h)) : ¬ Row314ResidualBuyerRank.Source h := by
  intro src
  rcases src.stalled with ⟨_,sh⟩ | ⟨m,_⟩
  · exact ns sh
  · exact unmarked Extra chart m

/-- (d) Both 3-adic neighbour rays lie in the chart class. -/
theorem neighbour_chart (e n : ℕ) :
    (27023769890578 + 2^30*3^8*e + 2^30*3^9*n) % 18345885696 = 280260370 := by
  have k : 2^30*3^8*e + 2^30*3^9*n = 18345885696*(384*e+1152*n) := by ring
  rw [add_assoc, k, Nat.add_mul_mod_self_left]

/-- A non-Shield parent on a neighbour ray is not a source. -/
theorem neighbour_not_source {h e n : ℕ}
    (hp : parent h = 27023769890578 + 2^30*3^8*e + 2^30*3^9*n)
    (ns : ¬ Shield (parent h)) : ¬ Row314ResidualBuyerRank.Source h :=
  not_source (by rw [hp]; exact neighbour_chart e n) ns

#print axioms unmarked
#print axioms shield_price
#print axioms not_source
#print axioms neighbour_chart
#print axioms neighbour_not_source
end CollatzConjecture.Ray40ChartClassSource
