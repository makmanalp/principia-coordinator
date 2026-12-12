import Collatz.Community.Ledger.Row314CompSixCuts

namespace CollatzConjecture.Row314TariffBottom
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314CommonRank (Paid)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 2048

abbrev parent (h : ℕ) := 82+288*h
abbrev ceiling (scale : ℕ) := scale*Row314CompSixRank.ceiling
noncomputable abbrev weight (scale : ℕ) (fee : ℕ → ℕ) (L : ℕ) := ThreeRow314Price.weight L fee (ceiling scale)

/-- The complementary fractions can be repriced independently while preserving the old protected rows. -/
structure Protected (scale : ℕ) (fee : ℕ → ℕ) : Prop where
  positive : 0<scale
  dominated : ∀ b, fee b ≤ scale*Row314CompSixRank.price b
  fixed : ∀ b, Row314OwnThreeFourFive.Raised b → fee b = scale*Row314CompSixRank.price b

theorem Protected.bounded {s fee} (tariff : Protected s fee) (b : ℕ) : fee b ≤ ceiling s :=
  (tariff.dominated b).trans (Nat.mul_le_mul_left _ (Row314CompSixRank.bounded b))

theorem Protected.weight_le {s fee} (tariff : Protected s fee) (L b : ℕ) :
    weight s fee L b ≤ s*Row314CompSixRank.weight L b := by
  by_cases act : Live b ∧ b%288=82
  · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_open314 act.1 act.2,
      ThreeRow314Price.at_open314 act.1 act.2,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (tariff.dominated b)
  · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_protected act,ThreeRow314Price.at_protected act,ceiling,Nat.mul_assoc]

theorem Protected.retain {s fee} (tariff : Protected s fee) {P : ℕ → Prop} {L b : ℕ}
    (fixed : Row314OwnThreeFourFive.Raised b) (below : TriplingAgreementBelowWith (weight s fee L) P b) :
    TriplingAgreementBelowWith (Row314CompSixRank.weight L) P b := by
  have eq : s*Row314CompSixRank.weight L b=weight s fee L b := by
    by_cases act : Live b ∧ b%288=82
    · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_open314 act.1 act.2,
        ThreeRow314Price.at_open314 act.1 act.2,tariff.fixed b fixed,Nat.mul_assoc]
    · rw [weight,Row314CompSixRank.weight,ThreeRow314Price.at_protected act,ThreeRow314Price.at_protected act,ceiling,Nat.mul_assoc]
  intro c cp cr smaller
  exact below c cp cr ((tariff.weight_le L c).trans_lt ((Nat.mul_lt_mul_of_pos_left smaller tariff.positive).trans_eq eq))

def Tight (F K : ℕ → Prop) (h : ℕ) : Prop := (h%2=0 ∧ F (parent h)) ∨ (h%8=7 ∧ K (parent h))

abbrev Goal (W : ℕ → ℕ) (P : ℕ → Prop) (h : ℕ) :=
  TriplingAgreementBelowWith W P (parent h) → Q P (parent h)

structure Purchases (W : ℕ → ℕ) (F K Extra P : ℕ → Prop) : Prop where
  six : ∀ h, h%16=3 → Live (parent h) → Goal W P h
  one : ∀ h, h%2=0 → ¬F (parent h) → Live (parent h) → Goal W P h
  five : ∀ h, h%8=7 → h%32768≠20871 → ¬K (parent h) → Live (parent h) → Goal W P h
  legacy : ∀ h, Tight F K h → Row314CompSixCuts.Six h → Live (parent h) → Goal W P h
  extra : ∀ h, Extra h → Live (parent h) → Goal W P h

def Sparse (W : ℕ → ℕ) (F K Extra P : ℕ → Prop) : Prop :=
  ∀ h, Tight F K h → h%32768≠20871 → ¬Row314CompSixCuts.Six h → ¬Paid W h → ¬Extra h → Goal W P h

theorem agreement_iff_sparse {s fee F K Extra P} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    (big : 2^77<L) (tariff : Protected s fee) (pay : Purchases (weight s fee L) F K Extra P) :
    (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ Sparse (weight s fee L) F K Extra P := by
  constructor
  · intro all h _ _ _ _ _ _
    exact all _ (by unfold parent; omega) (by unfold parent; omega)
  intro sparse
  have lp : 0<L := by omega
  have hi : 2^30<L := by omega
  have sc : 0<ceiling s := Nat.mul_pos tariff.positive (by decide)
  have cap (c : ℕ) : ThreeRow314Price.coefficient L fee (ceiling s) c ≤ ceiling s*L^4 := by
    unfold ThreeRow314Price.coefficient
    split
    · exact (tariff.bounded c).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos lp))
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right lp (Row224FourHeights.grade_le c))
  apply (ThreeRow224Price.criterion inv (Nat.mul_pos sc (Nat.pow_pos lp)) cap).mpr
  intro b liveB below
  rcases liveB.1 with ⟨k,rfl,lo⟩ | ⟨i,rfl,_⟩ | ⟨h,rfl,need⟩
  · have old := ThreeRow314Price.below_preserved sc tariff.bounded
      (by rintro ⟨_,bad⟩; omega : ¬(Live (244+288*k) ∧ (244+288*k)%288=82)) below
    by_cases a : k%2=0
    · have e : 244+288*k=244+576*(k/2) := by omega
      rw [e] at old ⊢
      exact Row314OwnFourFive.height_three inv big _ old
    by_cases d : k%4=3
    · have e : 244+288*k=1108+1152*(k/4) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.four inv hi _ old
    by_cases f : k%8=5
    · have e : 244+288*k=1684+2304*(k/8) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.five inv hi _ old
    by_cases d : k%16=9
    · have e : 244+288*k=2836+4608*(k/16) := by omega
      rw [e] at old ⊢
      exact Row224FourHeights.six inv hi _ old
    have e : 244+288*k=532+9216*(k/32) := by omega
    rw [e] at old ⊢
    exact Row224FourHeights.seven inv hi _ old
  · rcases liveB.2 with r|r <;> omega
  · have live : Live (parent h) := ⟨Or.inr (Or.inr ⟨h,rfl,need⟩),Or.inr (by unfold parent; omega)⟩
    have old := fun (r : Row314OwnThreeFourFive.Raised (parent h)) => tariff.retain r below
    by_cases special : h%32768=20871
    · exact Row314CompSixRank.special_paid inv special (old (by unfold Row314OwnThreeFourFive.Raised parent; omega))
    by_cases five : h%32=9
    · exact Row314CompSixRank.ownFive_paid inv five (old (by unfold Row314OwnThreeFourFive.Raised parent; omega))
    by_cases four : h%16=1
    · exact Row314CompSixRank.ownFour_paid inv four (old (by unfold Row314OwnThreeFourFive.Raised parent; omega))
    by_cases third : h%8=5
    · exact Row314CompSixRank.ownThree_paid inv third (old (by unfold Row314OwnThreeFourFive.Raised parent; omega))
    by_cases six : h%16=3
    · exact pay.six h six live below
    by_cases checked : Paid (weight s fee L) h
    · exact Row314CommonRank.pay inv checked below
    by_cases done : Extra h
    · exact pay.extra h done live below
    by_cases left : Tight F K h
    · by_cases named : Row314CompSixCuts.Six h
      · exact pay.legacy h left named live below
      · exact sparse h left special named checked done below
    have family : h%2=0 ∨ h%8=7 := by
      have own : ¬ (64∣46+162*h) := fun hit => need (Or.inl hit)
      have comp : ¬ (128∣56+216*h) := fun hit => need (Or.inr (Or.inl hit))
      by_contra! no
      by_cases a : h%16=11
      · exact comp (by omega)
      by_cases b : h%32=25
      · exact own (by omega)
      omega
    rcases family with even|comp
    · exact pay.one h even (fun hit=>left (.inl ⟨even,hit⟩)) live below
    · exact pay.five h comp special (fun hit=>left (.inr ⟨comp,hit⟩)) live below

theorem collatz_iff_sparse {s fee F K Extra} {L : ℕ} (big : 2^77<L)
    (tariff : Protected s fee) (pay : Purchases (weight s fee L) F K Extra ReachesOne) :
    (∀ n : ℕ, 0<n → ReachesOne n) ↔ Sparse (weight s fee L) F K Extra ReachesOne :=
  ⟨fun all => (agreement_iff_sparse invariant big tariff pay).mp
    (fun n pos _ => ⟨fun _ => all (9*n-1) (by omega),fun _ => all n pos⟩),
   fun h => EvenCoverCert.collatz_iff_low0.mpr fun k =>
    (agreement_iff_sparse invariant big tariff pay).mpr h (10+288*k) (by omega) (by omega)⟩

theorem open_steps_iff_sparse {s fee F K Extra} {L : ℕ} (big : 2^77<L)
    (tariff : Protected s fee) (pay : Purchases (weight s fee L) F K Extra ReachesOne) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Sparse (weight s fee L) F K Extra ReachesOne :=
  ⟨fun h => (collatz_iff_sparse big tariff pay).mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz ((collatz_iff_sparse big tariff pay).mpr h)⟩

#print axioms agreement_iff_sparse
#print axioms collatz_iff_sparse
#print axioms open_steps_iff_sparse
end CollatzConjecture.Row314TariffBottom
