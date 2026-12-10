import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

namespace CollatzConjecture.TriplingUnpaidSparseResidual

open Function TriplingOneFamilySparseRequests

/-- The two original physical arms meet after arbitrary independent ordinary
shortcut-clock times. This predicate places no upper bound on either clock. -/
def Meet (B : ℕ) : Prop := ∃ i j : ℕ, shortcutStep^[i] B = shortcutStep^[j] (9*B-1)

/-- The policy may use a parameter-dependent receiver or the union of many.
Each accepted certificate consumes only the original parent's sparse Below. -/
def Sound (fuel : ℕ → ℕ) (rays : List RequestRay) (K : ℕ) (Paid : ℕ → Prop) : Prop :=
  ∀ B, 0<B → sparse fuel rays B=true → Paid B →
    TriplingAgreementBelowWith (rank fuel rays K) ReachesOne B → Q ReachesOne B

private theorem invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
  rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
  exact (shortcutReachesOne_step_iff n).symm

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ) :
    P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => exact (hp n).trans (ih (shortcutStep n))

theorem meet_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (meeting : Meet B) : Q P B := by
  obtain ⟨i,j,h⟩ := meeting
  exact (label hp i B).trans (h ▸ (label hp j (9*B-1)).symm)

theorem meet_of_convergence {B : ℕ} (left : ReachesOne B) (right : ReachesOne (9*B-1)) :
    Meet B := by
  obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut _).mp left
  obtain ⟨j,hj⟩ := (reachesOne_iff_shortcut _).mp right
  exact ⟨i,j,hi.trans hj.symm⟩

/-- Failure to certify both arms cannot occur at any actual natural parent at
which they both converge, if the policy admits every pointwise ordinary meeting. -/
theorem unpaid_counterexample {fuel : ℕ → ℕ} {rays : List RequestRay} {Paid : ℕ → Prop}
    (includes : ∀ B, 0<B → sparse fuel rays B=true → Meet B → Paid B)
    {B : ℕ} (pos : 0<B) (hit : sparse fuel rays B=true) (unpaid : ¬Paid B) :
    ¬ReachesOne B ∨ ¬ReachesOne (9*B-1) := by
  classical
  by_cases h : ReachesOne B
  · exact Or.inr (fun v => unpaid (includes B pos hit (meet_of_convergence h v)))
  · exact Or.inl h

/-- For any previously proved receiver family, unrestricted merger at just the
remaining paper requests has the strength of global positive Collatz convergence.
The logical direction from those mergers to convergence uses the original sparse
rank throughout; in particular soundness does not grant free use of all 214
helpers. SourceRule and RayBounds are the exact two finite-certificate inputs. -/
theorem collatz_iff_residual_meet {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    {Paid : ℕ → Prop} (raw : SourceRule rays) (bounds : RayBounds rays K)
    (cert : Sound fuel rays K Paid) :
    (∀ n, 0<n → ReachesOne n) ↔
      ∀ B, 0<B → sparse fuel rays B=true → ¬Paid B → Meet B := by
  constructor
  · intro all B pos _ _
    exact meet_of_convergence (all _ pos) (all _ (by omega))
  · intro residual n pn
    have step : ∀ B, 0<B → sparse fuel rays B=true →
        TriplingAgreementBelowWith (rank fuel rays K) ReachesOne B → Q ReachesOne B := by
      intro B pos hit below
      by_cases p : Paid B
      · exact cert B pos hit p below
      · exact meet_sound invariant (residual B pos hit p)
    have gates : ∀ B, 0<B → sparse fuel rays B=true → Q ReachesOne B := by
      intro B pos hit
      obtain ⟨_,_,_,_,_,pr,_⟩ := sparse_iff.mp hit
      exact agreement raw bounds invariant step pos (by omega)
    exact (constant_of_sparse raw bounds invariant gates n pn).mpr
      ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩)

/-- For policies that include every actual direct meeting, absence of any
unpaid sparse parent is equivalent to the conjecture. This conclusion concerns
natural parents and uses no compactness or uniform clock bound. -/
theorem collatz_iff_paid {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    {Paid : ℕ → Prop} (raw : SourceRule rays) (bounds : RayBounds rays K)
    (cert : Sound fuel rays K Paid)
    (includes : ∀ B, 0<B → sparse fuel rays B=true → Meet B → Paid B) :
    (∀ n, 0<n → ReachesOne n) ↔ ∀ B, 0<B → sparse fuel rays B=true → Paid B := by
  constructor
  · intro all B pos hit
    exact includes _ pos hit (meet_of_convergence (all _ pos) (all _ (by omega)))
  · intro paid
    exact (collatz_iff_residual_meet raw bounds cert).mpr
      (fun B pos hit h => (h (paid B pos hit)).elim)

#print axioms meet_sound
#print axioms unpaid_counterexample
#print axioms collatz_iff_residual_meet
#print axioms collatz_iff_paid
end CollatzConjecture.TriplingUnpaidSparseResidual

namespace CollatzConjecture.TriplingUnpaidSparseResidual

open TriplingOneFamilySparseRequests

/-- Failure of global convergence is witnessed by an unpaid natural sparse
parent at which all legitimately lower-rank comparisons hold and exactly one
of the two physical arms reaches one. The policy need not admit all meetings. -/
theorem failure_iff_critical {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    {Paid : ℕ → Prop} (raw : SourceRule rays) (bounds : RayBounds rays K)
    (cert : Sound fuel rays K Paid) :
    (¬ ∀ n, 0<n → ReachesOne n) ↔
      ∃ B, 0<B ∧ sparse fuel rays B=true ∧ ¬Paid B ∧
        TriplingAgreementBelowWith (rank fuel rays K) ReachesOne B ∧ ¬Q ReachesOne B := by
  let Ready := fun B => TriplingAgreementBelowWith (rank fuel rays K) ReachesOne B → Q ReachesOne B
  have ready_sound : Sound fuel rays K Ready := fun _ _ _ h => h
  have ri (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
    rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm
  have complete : ∀ B, 0<B → sparse fuel rays B=true → Meet B → Ready B :=
    fun _ _ _ m _ => meet_sound ri m
  constructor
  · intro failure
    by_contra none
    apply failure
    apply (collatz_iff_paid raw bounds ready_sound complete).mpr
    intro B hB live below
    by_contra bad
    exact none ⟨B,hB,live,fun paid => bad (cert B hB live paid below),below,bad⟩
  · rintro ⟨B,pB,_,_,_,bad⟩ all
    exact bad ⟨fun _ => all _ (by omega), fun _ => all _ pB⟩

#print axioms failure_iff_critical
end CollatzConjecture.TriplingUnpaidSparseResidual
