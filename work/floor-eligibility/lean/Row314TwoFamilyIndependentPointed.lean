import Collatz.Community.Ledger.Row314CostedPointed
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314TwoFamilyIndependentPointed

open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors Checked)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open ThreeLowPairRank (Q)
open private purchases from Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

noncomputable abbrev fee := Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade
abbrev Keep := Row314StratifiedPrice.Keep LowDonors Donors
abbrev Remaining := Row314CostedPointed.Remaining Row314FootRank.high fee Shield Keep Checked
noncomputable abbrev weight := Row314CostedPointed.weight Row314FootRank.high fee Shield Keep Checked

private theorem tariff : Row314TariffBottom.Protected Row314FootRank.high fee :=
  Row314TwoFamilyPrice.protected_tariff CheapSix Shield LowDonors Donors grade

private theorem positive : ∀ b, 0 < fee b :=
  Row314TwoFamilyPrice.positive CheapSix Shield LowDonors Donors grade

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0 < n → n % 9 = 1 → Q P n) ↔ Remaining P :=
  Row314CostedPointed.criterion inv tariff positive (purchases inv)

theorem collatz_iff : (∀ n : ℕ, 0 < n → ReachesOne n) ↔ Remaining ReachesOne :=
  Row314CostedPointed.collatz_iff tariff positive (purchases invariant)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314CostedPointed.open_steps_iff tariff positive (purchases invariant)

#print axioms collatz_iff
#print axioms open_steps_iff
end CollatzConjecture.Row314TwoFamilyIndependentPointed
