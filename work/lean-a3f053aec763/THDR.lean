import Collatz.Community.Ledger.TriplingChargedClassRank

/-! # Discounting helper rows: a successor rank that keeps every other parent's old `Below`

For a class list `bl` with an accepted 38-interval cover and a decidable set `U` of `bl`-free
numbers (the helper rows), put

  `rank bl U K n = n` on `U`, and `K * (TriplingChargedClassRank.rank bl n)` elsewhere.

* `below_old`: every parent outside `U`, free or charged, keeps its whole `Below` of `rank bl`.
  So every comparison proved at `rank bl` for a parent outside `U`, with that parent's own
  `Below`, holds unchanged at the new rank; `interval_old` is the old 38-interval there and
  `charged_closed` the old closure of the charged parents.
* `helper_below`: in addition such a parent `B` now has every helper `c` in `U` with
  `c < K * rank bl B`.  This is what a relative cover with helpers above the parent needs.
* `helper_parent_helper`, `helper_parent_other`: the cost sits on the helper rows alone.  At a
  parent `B` in `U` a helper in `U` is below `B` exactly when `c < B`, and any other number exactly
  when `K * rank bl c < B`.  `below_helper_parent`, `interval_helper_parent`: such a parent keeps
  the old `Below` and the old 38-interval of every `R` with `K * rank bl R ≤ B`.
* `agreement_of`, `collatz_of`: with the accepted cover, the comparisons at the free parents, each
  under `Below` at the new rank, give every comparison and `ReachesOne n` for all positive `n`.

No certificate and no row comparison is proved here. -/

namespace CollatzConjecture.TriplingHelperDiscountRank
open TriplingLowClockTree (NCover)

/-- Helper rows cost `n`; every other number costs `K` times its old price. -/
def rank (bl : List (ℕ × ℕ)) (U : ℕ → Prop) [DecidablePred U] (K n : ℕ) : ℕ :=
  if U n then n else K * TriplingChargedClassRank.rank bl n

section
variable {bl : List (ℕ × ℕ)} {U : ℕ → Prop} [DecidablePred U] {K : ℕ}

theorem rank_helper {n : ℕ} (h : U n) : rank bl U K n = n := by
  unfold rank; rw [if_pos h]

theorem rank_other {n : ℕ} (h : ¬U n) :
    rank bl U K n = K * TriplingChargedClassRank.rank bl n := by
  unfold rank; rw [if_neg h]

/-- The new rank is at most `K` times the old one. -/
theorem rank_le (hK : 0 < K) (hU : ∀ n, U n → TriplingChargedClassRank.Free bl n) (n : ℕ) :
    rank bl U K n ≤ K * TriplingChargedClassRank.rank bl n := by
  by_cases u : U n
  · rw [rank_helper u, TriplingChargedClassRank.rank_free (hU n u)]
    exact Nat.le_mul_of_pos_left n hK
  · rw [rank_other u]

/-- A parent outside the helper rows keeps every helper of the old rank. -/
theorem below_old (hK : 0 < K) (hU : ∀ n, U n → TriplingChargedClassRank.Free bl n)
    {P : ℕ → Prop} {B : ℕ} (nu : ¬U B)
    (below : TriplingAgreementBelowWith (rank bl U K) P B) :
    TriplingAgreementBelowWith (TriplingChargedClassRank.rank bl) P B := by
  intro c pc ac lt
  apply below c pc ac
  calc rank bl U K c ≤ K * TriplingChargedClassRank.rank bl c := rank_le hK hU c
    _ < K * TriplingChargedClassRank.rank bl B := Nat.mul_lt_mul_of_pos_left lt hK
    _ = rank bl U K B := (rank_other nu).symm

/-- A parent outside the helper rows also has every helper row up to `K` times its old price. -/
theorem helper_below {B c : ℕ} (nu : ¬U B) (uc : U c)
    (lt : c < K * TriplingChargedClassRank.rank bl B) : rank bl U K c < rank bl U K B := by
  rw [rank_helper uc, rank_other nu]; exact lt

/-- The old 38-interval at every parent outside the helper rows. -/
theorem interval_old {t : NCover}
    (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    (hK : 0 < K) (hU : ∀ n, U n → TriplingChargedClassRank.Free bl n)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ} (nu : ¬U B)
    (below : TriplingAgreementBelowWith (rank bl U K) P B)
    (pos : 0 < n) (fee : 38*n < TriplingChargedClassRank.rank bl B) : P n ↔ P 1 :=
  TriplingChargedClassRank.interval_of ht hp (TriplingChargedClassRank.prices bl)
    (below_old hK hU nu below) pos fee

/-- Every profile closed at `rank bl` stays closed, with `Below` at the same parent. -/
theorem charged_closed {t : NCover}
    (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    (hK : 0 < K) (hU : ∀ n, U n → TriplingChargedClassRank.Free bl n)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ} (pos : 0 < B)
    (charged : ¬TriplingChargedClassRank.Free bl B)
    (below : TriplingAgreementBelowWith (rank bl U K) P B) : P B ↔ P (9*B-1) :=
  TriplingLowClockRank.charged hp pos (TriplingChargedClassRank.rank_charged charged).ge
    (fun _ pn fee => interval_old ht hK hU hp (fun u => charged (hU B u)) below pn fee)

/-- At a helper-row parent, a helper-row number is below it exactly as numbers. -/
theorem helper_parent_helper {B c : ℕ} (uB : U B) (uc : U c) :
    rank bl U K c < rank bl U K B ↔ c < B := by
  rw [rank_helper uc, rank_helper uB]

/-- At a helper-row parent, any other number is below it exactly when `K` times its old price
is: this is the whole cost of the successor rank. -/
theorem helper_parent_other {B c : ℕ} (uB : U B) (nc : ¬U c) :
    rank bl U K c < rank bl U K B ↔ K * TriplingChargedClassRank.rank bl c < B := by
  rw [rank_other nc, rank_helper uB]

/-- What a helper-row parent `B` keeps: the whole old `Below` of any number `R` whose old price
is at most `B / K`. -/
theorem below_helper_parent (hK : 0 < K) (hU : ∀ n, U n → TriplingChargedClassRank.Free bl n)
    {P : ℕ → Prop} {B R : ℕ} (uB : U B)
    (hR : K * TriplingChargedClassRank.rank bl R ≤ B)
    (below : TriplingAgreementBelowWith (rank bl U K) P B) :
    TriplingAgreementBelowWith (TriplingChargedClassRank.rank bl) P R := by
  intro c pc ac lt
  apply below c pc ac
  calc rank bl U K c ≤ K * TriplingChargedClassRank.rank bl c := rank_le hK hU c
    _ < K * TriplingChargedClassRank.rank bl R := Nat.mul_lt_mul_of_pos_left lt hK
    _ ≤ B := hR
    _ = rank bl U K B := (rank_helper uB).symm

/-- So a helper-row parent `B` keeps the 38-interval up to the old price of such an `R`, that is
up to about `B / (38 K)`. -/
theorem interval_helper_parent {t : NCover}
    (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    (hK : 0 < K) (hU : ∀ n, U n → TriplingChargedClassRank.Free bl n)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B R n : ℕ} (uB : U B)
    (hR : K * TriplingChargedClassRank.rank bl R ≤ B)
    (below : TriplingAgreementBelowWith (rank bl U K) P B)
    (pos : 0 < n) (fee : 38*n < TriplingChargedClassRank.rank bl R) : P n ↔ P 1 :=
  TriplingChargedClassRank.interval_of ht hp (TriplingChargedClassRank.prices bl)
    (below_helper_parent hK hU uB hR below) pos fee

/-- With the accepted cover of `bl`, the comparisons at the free parents under `Below` at the
successor rank give every comparison. -/
theorem agreement_of {t : NCover}
    (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    (hK : 0 < K) (hU : ∀ n, U n → TriplingChargedClassRank.Free bl n)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ b, 0 < b → b%9 = 1 → TriplingChargedClassRank.Free bl b →
      TriplingAgreementBelowWith (rank bl U K) P b → (P b ↔ P (9*b-1)))
    {b : ℕ} (pos : 0 < b) (adm : b%9 = 1) : P b ↔ P (9*b-1) := by
  refine TriplingLowClockRank.agreement_of_rank_step (V := rank bl U K) ?_ pos adm
  intro c pc ac below
  by_cases free : TriplingChargedClassRank.Free bl c
  · exact callback c pc ac free below
  · exact charged_closed ht hK hU hp pc free below

/-- With the accepted cover of `bl`, the whole conjecture from the free parents at the
successor rank. -/
theorem collatz_of {t : NCover}
    (ht : TriplingChargedClassRank.gSafe bl 38 38 t 2 1 = true)
    (hK : 0 < K) (hU : ∀ n, U n → TriplingChargedClassRank.Free bl n)
    (callback : ∀ b, 0 < b → b%9 = 1 → TriplingChargedClassRank.Free bl b →
      TriplingAgreementBelowWith (rank bl U K) ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact collatz_of_shallow_weighted_tripling
    (fun b hb hb9 _ _ => agreement_of ht hK hU hp callback hb hb9) n pos

end

#print axioms below_old
#print axioms interval_old
#print axioms charged_closed
#print axioms helper_parent_other
#print axioms interval_helper_parent
#print axioms agreement_of
#print axioms collatz_of
end CollatzConjecture.TriplingHelperDiscountRank
