import Collatz.Ledger.TriplingRevisedRank
namespace CollatzConjecture.TwoHelperRankReplay

abbrev Q (P : ℕ → Prop) (n : ℕ) := P n ↔ P (9*n-1)

theorem old_below {P S : ℕ → Prop} {W V : ℕ → ℕ}
    (grows : ∀ n,W n≤V n) (same : ∀ n, ¬S n → V n=W n)
    (covered : ∀ n,S n → TriplingAgreementBelowWith W P n → Q P n)
    (x : ℕ) (below : TriplingAgreementBelowWith V P x) : TriplingAgreementBelowWith W P x := by
  have replay (k : ℕ) : ∀ n, W n=k → 0<n → n%9=1 → W n<W x → Q P n := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro n eq pos row small
      by_cases hit : S n
      · apply covered n hit
        intro d dp dr less
        exact ih (W d) (lt_of_lt_of_eq less eq) d rfl dp dr (less.trans small)
      · exact below n pos row ((same n hit).symm ▸ small.trans_le (grows x))
  intro n pos row smaller
  exact replay _ n rfl pos row smaller

theorem unchanged_iff {P S : ℕ → Prop} {W V : ℕ → ℕ}
    (grows : ∀ n,W n≤V n) (same : ∀ n, ¬S n → V n=W n)
    (covered : ∀ n,S n → TriplingAgreementBelowWith W P n → Q P n)
    {x : ℕ} (off : ¬S x) :
    TriplingAgreementBelowWith W P x ↔ TriplingAgreementBelowWith V P x := by
  refine ⟨?_,old_below grows same covered x⟩
  intro below n pos row less
  rw [same x off] at less
  exact below n pos row ((grows n).trans_lt less)

theorem residual_iff {P S G : ℕ → Prop} {W V : ℕ → ℕ}
    (grows : ∀ n,W n≤V n) (same : ∀ n, ¬S n → V n=W n)
    (covered : ∀ n,S n → TriplingAgreementBelowWith W P n → Q P n) :
    (∀ n,G n → TriplingAgreementBelowWith W P n → Q P n) ↔
    (∀ n,G n → ¬S n → TriplingAgreementBelowWith V P n → Q P n) := by
  constructor
  · intro old n gn _ below
    exact old n gn (old_below grows same covered n below)
  · intro rest n gn below
    by_cases hit : S n
    · exact covered n hit below
    · exact rest n gn hit ((unchanged_iff grows same covered hit).mp below)

#print axioms old_below
#print axioms unchanged_iff
#print axioms residual_iff
end CollatzConjecture.TwoHelperRankReplay
