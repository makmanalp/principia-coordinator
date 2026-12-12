import Collatz.Community.Ledger.Row314LocalizedFootprints
namespace CollatzConjecture.Row314RepriceLower
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314StratifiedPrice (weight price)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option exponentiation.threshold 2048

/-- Actual height-one callers among the helpers of the 46 direct companion-five paths. -/
inductive DirectImages : ℕ → Prop where
  | ray0 (t : ℕ) : DirectImages (169400530+143327232*t)
  | ray1 (t : ℕ) : DirectImages (217176274+143327232*t)
  | ray2 (t : ℕ) : DirectImages (301156498+254803968*t)
  | ray3 (t : ℕ) : DirectImages (386091154+254803968*t)
  | ray4 (t : ℕ) : DirectImages (5086988434+4831838208*t)
  | ray5 (t : ℕ) : DirectImages (5144340754+2579890176*t)
  | ray6 (t : ℕ) : DirectImages (23149533394+11609505792*t)
  | ray7 (t : ℕ) : DirectImages (41154726034+20639121408*t)
  | ray8 (t : ℕ) : DirectImages (94931992018+77309411328*t)
  | ray9 (t : ℕ) : DirectImages (136744552594+77309411328*t)
  | ray10 (t : ℕ) : DirectImages (154156157074+77309411328*t)
  | ray11 (t : ℕ) : DirectImages (161728380370+154618822656*t)
  | ray12 (t : ℕ) : DirectImages (173067324562+97844723712*t)
  | ray13 (t : ℕ) : DirectImages (200822465746+173946175488*t)
  | ray14 (t : ℕ) : DirectImages (280554874066+173946175488*t)
  | ray15 (t : ℕ) : DirectImages (357017716882+309237645312*t)
  | ray16 (t : ℕ) : DirectImages (498764220562+309237645312*t)
  | ray17 (t : ℕ) : DirectImages (1112012375698+660451885056*t)
  | ray18 (t : ℕ) : DirectImages (1387729143442+1174136684544*t)
  | ray19 (t : ℕ) : DirectImages (1451960903314+1391569403904*t)
  | ray20 (t : ℕ) : DirectImages (1471344879250+1391569403904*t)
  | ray21 (t : ℕ) : DirectImages (1625963701906+1391569403904*t)
  | ray22 (t : ℕ) : DirectImages (1761198548626+1391569403904*t)
  | ray23 (t : ℕ) : DirectImages (1779108038290+1174136684544*t)
  | ray24 (t : ℕ) : DirectImages (1779342873490+1391569403904*t)
  | ray25 (t : ℕ) : DirectImages (2089820169874+1391569403904*t)
  | ray26 (t : ℕ) : DirectImages (2225055016594+1391569403904*t)
  | ray27 (t : ℕ) : DirectImages (2379673839250+1391569403904*t)
  | ray28 (t : ℕ) : DirectImages (2399057815186+1391569403904*t)
  | ray29 (t : ℕ) : DirectImages (5004055690642+2972033482752*t)
  | ray30 (t : ℕ) : DirectImages (6005282197906+4696546738176*t)
  | ray31 (t : ℕ) : DirectImages (6244781145490+5283615080448*t)
  | ray32 (t : ℕ) : DirectImages (6728384849554+4174708211712*t)
  | ray33 (t : ℕ) : DirectImages (7346860140178+4174708211712*t)
  | ray34 (t : ℕ) : DirectImages (7482094986898+4174708211712*t)
  | ray35 (t : ℕ) : DirectImages (8005986172306+5283615080448*t)
  | ray36 (t : ℕ) : DirectImages (8100570277522+4174708211712*t)
  | ray37 (t : ℕ) : DirectImages (8896099005586+5283615080448*t)
  | ray38 (t : ℕ) : DirectImages (11101833147538+9393093476352*t)
  | ray39 (t : ℕ) : DirectImages (14232864306322+9393093476352*t)
  | ray40 (t : ℕ) : DirectImages (27023769890578+21134460321792*t)
  | ray41 (t : ℕ) : DirectImages (189640977565330+95105071448064*t)
  | ray42 (t : ℕ) : DirectImages (853384399043986+427972821516288*t)
  | ray43 (t : ℕ) : DirectImages (1517127820522642+760840571584512*t)

/-- Actual, rather than congruence-hull, interior helper requests at height one. -/
def InteriorImages (b : ℕ) : Prop := b%576=82 ∧ ∃ rs, Row314JointInterior.PathData rs ∧
  ∃ r∈rs, ∃ t, b=value r.gate.form t
structure Menu (A X : ℕ → Prop) (G : ℕ → ℕ) (L : ℕ) (W : ℕ → ℕ) : Prop where
  non_one : ∀ b, Live b → b%576≠82 → W b=weight A X G L b
  low : ∀ b, Live b → DirectImages b → W b≤weight A X G L b

theorem pay {A X : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} {L : ℕ} {W : ℕ → ℕ} (menu : Menu A X G L W)
    {f g : Form} {amount limit t : ℕ}
    (classified : g.constant%576≠82 ∧ g.slope%576=0 ∨ DirectImages (value g t))
    (right : f.constant%2304=2098 ∧ f.slope%2304=0) (gright : g.constant%288=82 ∧ g.slope%288=0) (safe : Safe g)
    (fits : amount*g.constant < limit*f.constant ∧ amount*g.slope ≤ limit*f.slope)
    (grow : limit ≤ price A X G (value f t)) (cost : price A X G (value g t) ≤ amount)
    (live : Live (value f t)) (below : TriplingAgreementBelowWith W P (value f t)) :
    Q P (value g t) := by
  have br := mod_val f t _ _ right.1 right.2
  have gr := mod_val g t _ _ gright.1 gright.2
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have cap : W (value g t) ≤ weight A X G L (value g t) := by
    rcases classified with ⟨off,flat⟩|own
    · have x := mod_val g t 576 _ rfl flat
      exact (menu.non_one _ gl (by omega)).le
    · exact menu.low _ gl own
  have bound : amount *value g t < limit*value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le fits.1 (Nat.mul_le_mul_right t fits.2)
  apply below _ (by omega) (by omega)
  rw [menu.non_one _ live (by omega)]
  apply cap.trans_lt
  rw [weight,ThreeRow314Price.at_open314 gl gr,ThreeRow314Price.at_open314 live (by omega)]
  exact (Nat.mul_le_mul_right _ cost).trans_lt (bound.trans_le (Nat.mul_le_mul_right _ grow))
end CollatzConjecture.Row314RepriceLower
