import Collatz.Community.Ledger.Row314DeepStableOwnOneCore
import Collatz.Community.Ledger.Row314FlexiblePrice
import Collatz.Community.Ledger.Row314JointOwnOneDonors
import Collatz.Community.Ledger.Row314OwnOneFullGradeTable

namespace CollatzConjecture.Row314IndependentOwnOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314FootRank (low factor Foot idx)
open Row314FootOne (Ticket Book)
open Row314OwnOneFullGradeTable (grade)
open Row314JointOwnOne
open private replay low_at from Collatz.Community.Ledger.Row314FootCore
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private table_ok cap from Collatz.Community.Ledger.Row314FootOne


inductive Retained : List Ticket → Prop where
  | book81_24 : Retained tickets81_24
  | book81_37 : Retained tickets81_37
  | book243_68 : Retained tickets243_68
  | book243_161 : Retained tickets243_161
  | book243_229 : Retained tickets243_229
  | book729_12 : Retained tickets729_12
  | book729_14 : Retained tickets729_14
  | book729_38 : Retained tickets729_38
  | book729_45 : Retained tickets729_45
  | book729_63 : Retained tickets729_63
  | book729_113 : Retained tickets729_113
  | book729_123 : Retained tickets729_123
  | book729_174 : Retained tickets729_174
  | book729_177 : Retained tickets729_177
  | book729_223 : Retained tickets729_223
  | book729_250 : Retained tickets729_250
  | book729_295 : Retained tickets729_295
  | book729_374 : Retained tickets729_374
  | book729_378 : Retained tickets729_378
  | book729_392 : Retained tickets729_392
  | book729_437 : Retained tickets729_437
  | book729_449 : Retained tickets729_449
  | book729_450 : Retained tickets729_450
  | book729_459 : Retained tickets729_459
  | book729_470 : Retained tickets729_470
  | book729_482 : Retained tickets729_482
  | book729_496 : Retained tickets729_496
  | book729_499 : Retained tickets729_499
  | book729_502 : Retained tickets729_502
  | book729_524 : Retained tickets729_524
  | book729_532 : Retained tickets729_532
  | book729_544 : Retained tickets729_544
  | book729_575 : Retained tickets729_575
  | book729_618 : Retained tickets729_618
  | book729_635 : Retained tickets729_635
  | book729_636 : Retained tickets729_636
  | book729_681 : Retained tickets729_681

def Donors (b : ℕ) : Prop := b%2304=2098 ∧ False

theorem donors_empty {b : ℕ} (hit : Donors b) : False := hit.2

theorem donor_subset_deep {b : ℕ} (hit : Donors b) : Row314DeepStableOwnOne.Donors b := hit.2.elim

def Supported (b : ℕ) : Prop := Donors b ∨
  (b%2304=2098 ∧ (Row314FootRank.Foot b ∨ Row314JointInterior.Donors b))

def SafeDonors (rs : List Ticket) : Prop := ∀ r∈rs, ∀ t,
  value r.gate.form t%2304=2098 → Supported (value r.gate.form t)

def NoFive (rs : List Ticket) : Prop := rs.all
  (fun r => decide (Avoids r.gate.form.constant r.gate.form.slope 2304 2098)) = true
instance (rs : List Ticket) : Decidable (NoFive rs) := by unfold NoFive; infer_instance

theorem no_five {rs : List Ticket} (check : NoFive rs) : SafeDonors rs := by
  intro r hr t five
  exact False.elim ((avoids_at (of_decide_eq_true (List.all_eq_true.mp check r hr)) t) five)

theorem unchanged {rs : List Ticket} (tag : Retained rs) : SafeDonors rs := by
  cases tag <;> exact no_five (by decide +kernel)

/-- These four price bounds suffice for all height-one certificates. They allow
    distinct prices for the companion-five helpers consumed by other books. -/
structure Tariff (fee : ℕ → ℕ) : Prop where
  own : ∀ b, b%576=82 → fee b ≤ factor (grade (idx b))
  five : ∀ b, ¬Row314OwnThreeFourFive.Raised b → Supported b → fee b ≤ low * Row314CompSixRank.scale
  other : ∀ b, ¬ Row314OwnThreeFourFive.Raised b → b%576≠82 → b%2304≠2098 →
    fee b ≤ low * Row314CompSixRank.scale

def CanPay (fee : ℕ → ℕ) (b : ℕ) : Prop := factor (grade (idx b)) ≤ fee b

def CoveredAt (q : ℕ) : Prop :=
  ∀ {P : ℕ → Prop} {L ceiling : ℕ} {fee : ℕ → ℕ}, Tariff fee →
    (∀ n, P n ↔ P (shortcutStep n)) → 0 < grade q → Live (82+576*q) → CanPay fee (82+576*q) →
    TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (82+576*q) → Q P (82+576*q)

theorem leaf {fee : ℕ → ℕ} (tariff : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} {f : Form} {clock level period : ℕ}
    {rs : List Ticket} (known : SafeDonors rs) (check : Book grade f clock level period rs) (t : ℕ)
    (live : Live (value f t)) (charge : CanPay fee (value f t))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (value f t)) :
    Q P (value f t) := by
  obtain ⟨⟨own,stride⟩,st,legal,good⟩ := check
  have one := mod_val f t _ _ own stride
  change factor (grade (idx (value f t))) ≤ fee (value f t) at charge
  have deg : grade (idx (value f t))=level := table_ok st t one
  rw [deg] at charge
  apply replay inv legal t
  intro g hg
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
  obtain ⟨safe,row,flat,lo,range,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp good r hr)
  have gr := mod_val r.gate.form t _ _ row flat
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have cost : fee (value r.gate.form t) ≤ cap r := by
    by_cases h1 : value r.gate.form t%576=82
    · have hit : ¬ Avoids r.gate.form.constant r.gate.form.slope 576 82 :=
        fun av => avoids_at av t h1
      rw [cap, if_neg hit]
      exact (tariff.own _ h1).trans (Row314FootRank.factor_mono (table_ok (range.resolve_left hit) t h1))
    have base : fee (value r.gate.form t) ≤ low*Row314CompSixRank.scale := by
      by_cases h5 : value r.gate.form t%2304=2098
      · exact tariff.five _ (low_at lo t) (known r hr t h5)
      exact tariff.other _ (low_at lo t) h1 h5
    apply base.trans
    unfold cap
    split
    · exact Nat.le_refl _
    · exact Row314FootRank.factor_ge _
  have size : cap r * value r.gate.form t < factor level * value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  apply below _ (by omega) (by omega)
  rw [ThreeRow314Price.at_open314 gl gr,ThreeRow314Price.at_open314 live (by omega)]
  exact (Nat.mul_le_mul_right _ cost).trans_lt (size.trans_le (Nat.mul_le_mul_right _ charge))

#print axioms leaf
end CollatzConjecture.Row314IndependentOwnOne
