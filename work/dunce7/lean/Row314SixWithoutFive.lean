import Collatz.Community.Ledger.Row314SixWithoutFivePage000
import Collatz.Community.Ledger.Row314SixWithoutFivePage001
import Collatz.Community.Ledger.Row314SixWithoutFivePage002
import Collatz.Community.Ledger.Row314SixWithoutFivePage003
import Collatz.Community.Ledger.Row314SixWithoutFivePage004
import Collatz.Community.Ledger.Row314SixWithoutFivePage005
import Collatz.Community.Ledger.Row314SixWithoutFivePage006
import Collatz.Community.Ledger.Row314SixWithoutFivePage007
import Collatz.Community.Ledger.Row314SixWithoutFivePage008
import Collatz.Community.Ledger.Row314SixWithoutFivePage009
import Collatz.Community.Ledger.Row314SixWithoutFivePage010
import Collatz.Community.Ledger.Row314SixWithoutFivePage011
import Collatz.Community.Ledger.Row314SixWithoutFivePage012
import Collatz.Community.Ledger.Row314SixWithoutFivePage013
import Collatz.Community.Ledger.Row314SixWithoutFivePage014
import Collatz.Community.Ledger.Row314SixWithoutFivePage015
import Collatz.Community.Ledger.Row314SixWithoutFivePage016
import Collatz.Community.Ledger.Row314SixWithoutFivePage017
import Collatz.Community.Ledger.Row314SixWithoutFivePage018
import Collatz.Community.Ledger.Row314SixWithoutFivePage019
import Collatz.Community.Ledger.Row314SixWithoutFivePage020
import Collatz.Community.Ledger.Row314SixWithoutFivePage021
import Collatz.Community.Ledger.Row314SixWithoutFivePage022
import Collatz.Community.Ledger.Row314SixWithoutFivePage023
import Collatz.Community.Ledger.Row314SixWithoutFivePage024
import Collatz.Community.Ledger.Row314SixWithoutFivePage025
import Collatz.Community.Ledger.Row314SixWithoutFivePage026
import Collatz.Community.Ledger.Row314SixWithoutFivePage027
import Collatz.Community.Ledger.Row314SixWithoutFivePage028
import Collatz.Community.Ledger.Row314SixWithoutFivePage029
import Collatz.Community.Ledger.Row314SixWithoutFivePage030
import Collatz.Community.Ledger.Row314SixWithoutFivePage031
import Collatz.Community.Ledger.Row314SixWithoutFivePage032
import Collatz.Community.Ledger.Row314SixWithoutFivePage033
import Collatz.Community.Ledger.Row314SixWithoutFivePage034
import Collatz.Community.Ledger.Row314SixWithoutFivePage035
namespace CollatzConjecture.Row314SixWithoutFive
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open private meet from Collatz.Community.Ledger.Row314CompSixCore
set_option maxRecDepth 70000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 2048
inductive Selected : ℕ → Prop where
  | of0 {v} (h : Part0 v) : Selected v
  | of1 {v} (h : Part1 v) : Selected v
  | of2 {v} (h : Part2 v) : Selected v
  | of3 {v} (h : Part3 v) : Selected v
  | of4 {v} (h : Part4 v) : Selected v
  | of5 {v} (h : Part5 v) : Selected v
  | of6 {v} (h : Part6 v) : Selected v
  | of7 {v} (h : Part7 v) : Selected v
  | of8 {v} (h : Part8 v) : Selected v
  | of9 {v} (h : Part9 v) : Selected v
  | of10 {v} (h : Part10 v) : Selected v
  | of11 {v} (h : Part11 v) : Selected v
  | of12 {v} (h : Part12 v) : Selected v
  | of13 {v} (h : Part13 v) : Selected v
  | of14 {v} (h : Part14 v) : Selected v
  | of15 {v} (h : Part15 v) : Selected v
  | of16 {v} (h : Part16 v) : Selected v
  | of17 {v} (h : Part17 v) : Selected v
  | of18 {v} (h : Part18 v) : Selected v
  | of19 {v} (h : Part19 v) : Selected v
  | of20 {v} (h : Part20 v) : Selected v
  | of21 {v} (h : Part21 v) : Selected v
  | of22 {v} (h : Part22 v) : Selected v
  | of23 {v} (h : Part23 v) : Selected v
  | of24 {v} (h : Part24 v) : Selected v
  | of25 {v} (h : Part25 v) : Selected v
  | of26 {v} (h : Part26 v) : Selected v
  | of27 {v} (h : Part27 v) : Selected v
  | of28 {v} (h : Part28 v) : Selected v
  | of29 {v} (h : Part29 v) : Selected v
  | of30 {v} (h : Part30 v) : Selected v
  | of31 {v} (h : Part31 v) : Selected v
  | of32 {v} (h : Part32 v) : Selected v
  | of33 {v} (h : Part33 v) : Selected v
  | of34 {v} (h : Part34 v) : Selected v
  | of35 {v} (h : Part35 v) : Selected v
theorem paid {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} {v : ℕ} (tag : Selected v) (live : Live (946+4608*v)) (large : 2^600≤fee (946+4608*v))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (946+4608*v)) : Q P (946+4608*v) := by
  cases tag with
  | of0 h => exact part0 tar inv h live large below
  | of1 h => exact part1 tar inv h live large below
  | of2 h => exact part2 tar inv h live large below
  | of3 h => exact part3 tar inv h live large below
  | of4 h => exact part4 tar inv h live large below
  | of5 h => exact part5 tar inv h live large below
  | of6 h => exact part6 tar inv h live large below
  | of7 h => exact part7 tar inv h live large below
  | of8 h => exact part8 tar inv h live large below
  | of9 h => exact part9 tar inv h live large below
  | of10 h => exact part10 tar inv h live large below
  | of11 h => exact part11 tar inv h live large below
  | of12 h => exact part12 tar inv h live large below
  | of13 h => exact part13 tar inv h live large below
  | of14 h => exact part14 tar inv h live large below
  | of15 h => exact part15 tar inv h live large below
  | of16 h => exact part16 tar inv h live large below
  | of17 h => exact part17 tar inv h live large below
  | of18 h => exact part18 tar inv h live large below
  | of19 h => exact part19 tar inv h live large below
  | of20 h => exact part20 tar inv h live large below
  | of21 h => exact part21 tar inv h live large below
  | of22 h => exact part22 tar inv h live large below
  | of23 h => exact part23 tar inv h live large below
  | of24 h => exact part24 tar inv h live large below
  | of25 h => exact part25 tar inv h live large below
  | of26 h => exact part26 tar inv h live large below
  | of27 h => exact part27 tar inv h live large below
  | of28 h => exact part28 tar inv h live large below
  | of29 h => exact part29 tar inv h live large below
  | of30 h => exact part30 tar inv h live large below
  | of31 h => exact part31 tar inv h live large below
  | of32 h => exact part32 tar inv h live large below
  | of33 h => exact part33 tar inv h live large below
  | of34 h => exact part34 tar inv h live large below
  | of35 h => exact part35 tar inv h live large below

#print axioms paid

end CollatzConjecture.Row314SixWithoutFive
