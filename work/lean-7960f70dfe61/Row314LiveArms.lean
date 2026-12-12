import Collatz.Community.Ledger.Row314Ray40ThreeGates

/-! # Live callers above `intervalCost`, merged off-Live helpers, and the end helpers of ray 40

Three barrier lemmas on `Row314ResidualBuyerRank.rank` (asked for in n-50df0ec464, n-94b52f49bc):

* `live_large`: a `Live` caller `b ≥ 2^4096·196609` has an arm that does not meet `1`;
* `merged_helper`: a helper outside `Live` whose two arms meet is strictly below every `Live` buyer;
* `end_helper`: on the ray-40 three-gate chain `Row314Ray40ThreeGates.chain`, at a `Live` caller
  the first or the last helper is not basin-covered at the caller's budget.

They support, and prove no part of, `Row314Ray40ThreeGates.Remaining ReachesOne`.
-/

namespace CollatzConjecture.Row314LiveArms
open Row314ResidualBuyerRank (Live rank live_facts off_source)
open Row314ExternalBudget (previous)
open Row314SmallerTransfers (Meets)
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314FundedBasin (Path Covered)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 60000
set_option maxHeartbeats 60000000

/-- **(A)** A live caller above the interval cost cannot have both arms meeting `1`. -/
theorem live_large {b : ℕ} (live : Live b) (big : 2^4096*196609 ≤ b) :
    ¬(Meets b 1 ∧ Meets (9*b-1) 1) := by
  rintro ⟨lo, hi⟩
  obtain ⟨h1, gap, _⟩ := live_facts live
  have phys : b ≤ previous b :=
    Row314PrepaidRank.physical (Row314BatchMixedPrice.physical Extra h1)
  have room : 2^4096*(196609*max 1 1) ≤ previous b := by
    rw [max_self, Nat.mul_one]
    exact big.trans phys
  have inside : Row314BudgetBasin.Inside b (previous b) :=
    ⟨1, 1, lo, hi, Nat.one_pos, Nat.one_pos, room⟩
  exact Row314ExternalFrontier.gap_iff.mp gap (Row314FundedBasin.of_inside inside)

/-- **(B)** A helper outside `Live` whose two arms merge is cheaper than any live buyer. -/
theorem merged_helper {c b : ℕ} (buyer : Live b) (helper : ¬Live c)
    (merge : Meets c (9*c-1)) : rank c < rank b :=
  off_source buyer helper
    ((Row314FundedBasin.supports_iff_path previous c (previous b)).mpr
      (Row314FundedBasin.of_meets merge))

abbrev gateFirst : Form := ⟨18448226911970002,14427791579676672⟩
abbrev gateLast : Form := ⟨201503833150477668274,157589958160948396032⟩

private theorem gateFirst_eq : endpoint Row314Ray40Expanded.caller 30 = endpoint gateFirst 41 := by
  decide +kernel

private theorem gateLast_eq : endpoint (upper gateLast) 56 = endpoint (upper Row314Ray40Expanded.caller) 30 := by
  decide +kernel

private theorem caller_dvd : 2^30 ∣ Row314Ray40Expanded.caller.slope := by decide +kernel
private theorem gateFirst_dvd : 2^41 ∣ gateFirst.slope := by decide +kernel
private theorem gateLast_dvd : 2^56 ∣ gateLast.slope := by decide +kernel

/-- The first contact of the chain: the caller's lower arm meets the first helper. -/
theorem gateFirst_meets (t : ℕ) : Meets (value Row314Ray40Expanded.caller t) (value gateFirst t) := by
  refine ⟨30, 41, ?_⟩
  rw [endpoint_value _ _ _ caller_dvd, endpoint_value _ _ _ gateFirst_dvd, gateFirst_eq]

/-- The last contact of the chain: the last helper's upper arm meets the caller's upper arm. -/
theorem gateLast_meets (t : ℕ) :
    Meets (9*value gateLast t-1) (9*value Row314Ray40Expanded.caller t-1) := by
  refine ⟨56, 30, ?_⟩
  have d1 : 2^56 ∣ (upper gateLast).slope := dvd_mul_of_dvd_right gateLast_dvd _
  have d2 : 2^30 ∣ (upper Row314Ray40Expanded.caller).slope :=
    dvd_mul_of_dvd_right caller_dvd _
  rw [← upper_value gateLast t (by decide), ← upper_value Row314Ray40Expanded.caller t (by decide),
    endpoint_value _ _ _ d1, endpoint_value _ _ _ d2, gateLast_eq]

/-- **(C)** At a live ray-40 caller, the first or the last helper of the three-gate chain is
    not basin-covered at the caller's budget. -/
theorem end_helper (t : ℕ) (live : Live (value Row314Ray40Expanded.caller t)) :
    ¬Row314FundedBasin.Covered previous (value ⟨18448226911970002,14427791579676672⟩ t)
        (previous (value Row314Ray40Expanded.caller t)) ∨
      ¬Row314FundedBasin.Covered previous (value ⟨201503833150477668274,157589958160948396032⟩ t)
        (previous (value Row314Ray40Expanded.caller t)) := by
  apply not_and_or.mp
  rintro ⟨⟨a, a', lo, _, ap, _, ra⟩, ⟨d', d, _, hi, _, dp, rd⟩⟩
  obtain ⟨_, gap, _⟩ := live_facts live
  apply Row314ExternalFrontier.gap_iff.mp gap
  set B := previous (value Row314Ray40Expanded.caller t)
  have p1 : Path previous B (value Row314Ray40Expanded.caller t) a :=
    Relation.EqvGen.trans _ _ _ (Row314FundedBasin.of_meets (gateFirst_meets t)) lo
  have p2 : Path previous B (9*value Row314Ray40Expanded.caller t-1) d :=
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Row314FundedBasin.of_meets (gateLast_meets t))) hi
  refine ⟨a, d, p1, p2, ap, dp, ?_⟩
  rcases le_total a d with h | h
  · rw [max_eq_right h]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_right d' d))).trans rd
  · rw [max_eq_left h]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_left a a'))).trans ra

#print axioms live_large
#print axioms merged_helper
#print axioms gateFirst_meets
#print axioms gateLast_meets
#print axioms end_helper
end CollatzConjecture.Row314LiveArms
