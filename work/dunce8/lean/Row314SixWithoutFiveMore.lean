import Collatz.Community.Ledger.Row314SixWithoutFiveMorePage000
import Collatz.Community.Ledger.Row314SixWithoutFiveMorePage001
import Collatz.Community.Ledger.Row314SixWithoutFiveMorePage002
namespace CollatzConjecture.Row314SixWithoutFiveMore
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open Row314SixWithoutFive (Tariff leaf)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxRecDepth 70000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
inductive Selected : ℕ → Prop where
  | of0 {v} (h : Part0 v) : Selected v
  | of1 {v} (h : Part1 v) : Selected v
  | of2 {v} (h : Part2 v) : Selected v
theorem paid {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} {v : ℕ} (tag : Selected v) (live : Live (946+4608*v)) (large : 2^600≤fee (946+4608*v))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (946+4608*v)) : Q P (946+4608*v) := by
  cases tag with
  | of0 h => exact part0 tar inv h live large below
  | of1 h => exact part1 tar inv h live large below
  | of2 h => exact part2 tar inv h live large below

#print axioms paid

end CollatzConjecture.Row314SixWithoutFiveMore
