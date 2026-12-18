import Collatz.Community.Ledger.Row314OwnerFloorDiscount
import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

/-! # Original-price payment on the off-Foot lane `24999058 + 21134460321792 z`

Formalizes the owner exclusion of n-ef302b70b7 (kelvinleung) on its explicit example class.
For `c = 24999058 + 21134460321792 z` (the parameter-zero class mod 497664 of the parent lane
`24999058 + 42467328 t`):

* `lane_own`: `OwnOne c`; `lane_off_foot`: `¬ Row314FootRank.Foot c`.
* `used_owner`: an independent census of the whole `Row314CompFiveGraph.book`, checked node by node
  with `Row314GraphModularAvoid.safe`: a terminal `Used i u c` exists only at the headers
  87, 1960, 1987, and then the physical owner `value (header i).form u` lies on
  `1757746 + 1486016741376 w`. No inversion of `pick` is needed.
* `owner_not_keep`: the original `Keep` (via `protected_five_iff`) fails on that whole owner
  progression (Foot, LowDonors and both images).
* `not_mark`: `¬ Row314NestedSiblingRule.Mark extra c` for every `extra`.
* `pay`: `Below (price extra) P c → Q P c` through `Row314OwnerFloorDiscount.unmarked_unshielded`.
-/

namespace CollatzConjecture.Row314OffFootOwnerLane
open ThreeHeightSixGateCertificates (Gate value)
open Row314GraphModularAvoid (Ray In Checks ofList_checks append_checks)
open Row314FootRank (Foot CompanionBook)
open Row314CommonRank (Below parent)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314OwnTwoLift (OwnOne)
open Row314EnvelopePaths (Claim)
open Row314CompFiveData
open ThreeLowPairRank (Q)
set_option maxRecDepth 100000
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 4096

/-- The target lane. -/
def lane (z : ℕ) : ℕ := 24999058 + 21134460321792*z

/-- The target ray in the sense of `Row314GraphModularAvoid`. -/
def target : Ray := (24999058, 21134460321792)

/-- Parameter classes at which a book node can reach the target lane. -/
def bad (i : ℕ) : List Ray :=
  if i = 87 then [(14,11943936)] else if i = 1960 then [(2,1990656)]
  else if i = 1987 then [(14,11943936)] else []

