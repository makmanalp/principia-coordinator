import Collatz.Community.Ledger.Row314InteriorBooks00
import Collatz.Community.Ledger.Row314InteriorBooks01
import Collatz.Community.Ledger.Row314JointPrice

namespace CollatzConjecture.Row314JointInterior
open Row314FootInterior (Receipt)
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314FootRank (Foot price low)
open private Legal replay low_at from Collatz.Community.Ledger.Row314FootCore
open private source supported cap from Collatz.Community.Ledger.Row314FootInterior
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
inductive PathData : List Receipt → Prop where
  | b4608_1202Path : PathData b4608_1202
  | b4608_2738Path : PathData b4608_2738
  | b13824_178Path : PathData b13824_178
  | b13824_10930Path : PathData b13824_10930
  | b13824_12466Path : PathData b13824_12466
  | b13824_11442Path : PathData b13824_11442
  | b13824_12978Path : PathData b13824_12978
  | b13824_4274Path : PathData b13824_4274
  | b13824_8882Path : PathData b13824_8882
  | b41472_18610Path : PathData b41472_18610
  | b41472_9394Path : PathData b41472_9394
  | b41472_23218Path : PathData b41472_23218
  | b41472_37042Path : PathData b41472_37042
  | b41472_1714Path : PathData b41472_1714
  | b41472_15538Path : PathData b41472_15538
  | b41472_17074Path : PathData b41472_17074
  | b41472_7858Path : PathData b41472_7858
  | b41472_21682Path : PathData b41472_21682
  | b41472_35506Path : PathData b41472_35506
  | b41472_28338Path : PathData b41472_28338
  | b41472_16050Path : PathData b41472_16050
  | b41472_29874Path : PathData b41472_29874
  | b41472_6834Path : PathData b41472_6834
  | b41472_3762Path : PathData b41472_3762
  | b41472_17586Path : PathData b41472_17586
  | b41472_22194Path : PathData b41472_22194
  | b41472_13490Path : PathData b41472_13490
  | b41472_41138Path : PathData b41472_41138
  | b124416_46258Path : PathData b124416_46258
  | b124416_73906Path : PathData b124416_73906
  | b124416_115378Path : PathData b124416_115378
  | b124416_6322Path : PathData b124416_6322
  | b124416_89266Path : PathData b124416_89266
  | b124416_20146Path : PathData b124416_20146
  | b124416_103090Path : PathData b124416_103090
  | b124416_33970Path : PathData b124416_33970
  | b124416_44722Path : PathData b124416_44722
  | b124416_86194Path : PathData b124416_86194
  | b124416_113842Path : PathData b124416_113842
  | b124416_42162Path : PathData b124416_42162
  | b124416_60594Path : PathData b124416_60594
  | b124416_32946Path : PathData b124416_32946
  | b124416_9906Path : PathData b124416_9906
  | b124416_51378Path : PathData b124416_51378
  | b124416_23730Path : PathData b124416_23730
  | b124416_65202Path : PathData b124416_65202
  | b124416_106674Path : PathData b124416_106674
  | b124416_37554Path : PathData b124416_37554
  | b124416_79026Path : PathData b124416_79026
  | b124416_20658Path : PathData b124416_20658
  | b124416_103602Path : PathData b124416_103602
  | b124416_75954Path : PathData b124416_75954
  | b124416_31410Path : PathData b124416_31410
  | b124416_114354Path : PathData b124416_114354
  | b124416_8370Path : PathData b124416_8370
  | b124416_49842Path : PathData b124416_49842
  | b124416_77490Path : PathData b124416_77490
  | b124416_27314Path : PathData b124416_27314
  | b41472_100Path : PathData b41472_100
  | b41472_9316Path : PathData b41472_9316
  | b41472_23140Path : PathData b41472_23140
  | b41472_2404Path : PathData b41472_2404
  | b41472_30052Path : PathData b41472_30052
  | b41472_34660Path : PathData b41472_34660
  | b41472_19684Path : PathData b41472_19684
  | b41472_33508Path : PathData b41472_33508
  | b41472_10468Path : PathData b41472_10468
  | b41472_31204Path : PathData b41472_31204
  | b41472_12772Path : PathData b41472_12772
  | b41472_26596Path : PathData b41472_26596
  | b41472_40420Path : PathData b41472_40420

def Donors (b : ℕ) : Prop := ∃ rs, PathData rs ∧ ∃ r∈rs, b%r.gate.form.slope=r.gate.form.constant%r.gate.form.slope
private theorem found {rs : List Receipt} (tag : PathData rs) {r : Receipt} (member : r∈rs) (t : ℕ) :
    Donors (value r.gate.form t) := by
  exact ⟨rs,tag,r,member,by simp [value,Nat.add_mod]⟩
theorem leaf {E : ℕ → Prop} (includeD : ∀ b, Donors b → E b) {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {f : Form} {clock : ℕ} {rs : List Receipt} (tag : PathData rs) (check : Row314FootInterior.Book f clock rs) (t : ℕ) (live : Live (value f t))
    (below : TriplingAgreementBelowWith (Row314JointPrice.weight E G L) P (value f t)) : Q P (value f t) := by
  obtain ⟨⟨row,flat⟩,legal,good⟩ := check
  have one := mod_val f t _ _ row flat
  apply replay inv legal t
  intro k hk
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  obtain ⟨safe,gr,gflat,glo,six,witness,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp good r hr)
  have rr := mod_val r.gate.form t _ _ gr gflat
  have act := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr rr)
  have no6 : value r.gate.form t%4608≠946 := avoids_at six t
  have cost : price G (value r.gate.form t)≤cap r := by
    classical
    simp only [price,if_neg (low_at glo t),if_neg no6]
    cases h : r.witness with
    | none =>
      rw [h] at witness
      have no1 : value r.gate.form t%576≠82 := avoids_at witness t
      simp [cap,h,no1]
    | some s =>
      rw [h] at witness
      by_cases own : value r.gate.form t%576=82
      · have inside := s.applies _ (supported witness gflat t own)
        simp [cap,h,own,inside]
      · simp [cap,h,own,low]
  have size : cap r*value r.gate.form t < low*value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  apply below _ (by omega) (by omega)
  have kept := Row314JointPrice.keep_of_extra (includeD _ (found tag hr t))
  rw [Row314JointPrice.weight,ThreeRow314Price.at_open314 act rr,ThreeRow314Price.at_open314 live (by omega),
    Row314JointPrice.at_keep G kept,Row314JointPrice.at_noncomp5 G (by omega)]
  exact (Nat.mul_le_mul_right _ cost).trans_lt
    (size.trans_le (Nat.mul_le_mul_right _ (source one)))
#print axioms leaf
end CollatzConjecture.Row314JointInterior
