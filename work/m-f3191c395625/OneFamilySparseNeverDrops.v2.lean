import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-!
# The sparse one-family callback is needed only at parents of never-dropping sources

Part m-f3191c395625 (thinking track, @mali). `TriplingOneFamilySparseRequests` proves its
pruning theorems (`descent_of_sparse`, `interval`, `outside`, `agreement`) for an arbitrary fuel
function; the paper set `S` is the case `fuel = Nat.size`. Here the fuel is the first drop time of
the source (a classical choice, `stopFuel`). Then the sparse set is exactly `Residual`: the parents
`parent r t` of request rays whose source `source r t` never returns strictly below itself.

* `drops_iff`: `drops n f x` says some iterate `shortcutStep^[j] x`, `j ≤ f`, is in `(0, n)`.
* `sparse_stopFuel_iff`: `sparse stopFuel rays c = true ↔ Residual rays c`.
* `agreement_residual`: the callback of `agreement` is needed only on `Residual`.
* `constant_of_all_drop`, `constant_of_residual_empty`: if every request source drops below itself
  (equivalently `Residual` is empty), `P n ↔ P 1` for all `n > 0`.

This file supplies no certificate data and proves no comparison on `Residual`. It does not say
`Residual` is empty: that statement contains the finite-stopping-time form of the conjecture on the
request sources.
-/

namespace CollatzConjecture.OneFamilySparseNeverDrops

open TriplingAffineRoute TriplingOneFamilySparseRequests

/-- `drops n f x` holds exactly when an iterate of `x` within `f` steps lies in `(0, n)`. -/
theorem drops_iff (n : ℕ) : ∀ f x, drops n f x = true ↔
    ∃ j, j ≤ f ∧ 0 < shortcutStep^[j] x ∧ shortcutStep^[j] x < n
  | 0, x => by
      simp only [drops, decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨0, le_rfl, h⟩
      · rintro ⟨j, hj, h⟩
        have j0 : j = 0 := by omega
        subst j0
        exact h
  | f+1, x => by
      simp only [drops, Bool.or_eq_true, decide_eq_true_eq]
      rw [drops_iff n f (shortcutStep x)]
      constructor
      · rintro (h | ⟨j, hj, h⟩)
        · exact ⟨0, by omega, h⟩
        · exact ⟨j+1, by omega, h⟩
      · rintro ⟨j, hj, h⟩
        cases j with
        | zero => exact Or.inl h
        | succ j => exact Or.inr ⟨j, by omega, h⟩

/-- The source never returns strictly below itself (at a positive value). -/
def NeverDrops (n : ℕ) : Prop := ∀ f, drops n f n = false

theorem neverDrops_iff (n : ℕ) :
    NeverDrops n ↔ ∀ j, ¬(0 < shortcutStep^[j] n ∧ shortcutStep^[j] n < n) := by
  constructor
  · intro h j hit
    have t : drops n j n = true := (drops_iff n j n).mpr ⟨j, le_rfl, hit⟩
    rw [h j] at t
    exact Bool.false_ne_true t
  · intro h f
    cases t : drops n f n with
    | false => rfl
    | true =>
      obtain ⟨j, _, hit⟩ := (drops_iff n f n).mp t
      exact absurd hit (h j)

open Classical in
/-- The first drop time of `n`, or `0` when `n` never drops. -/
noncomputable def stopFuel (n : ℕ) : ℕ :=
  if h : ∃ f, drops n f n = true then Nat.find h else 0

theorem drops_stopFuel {n f : ℕ} (h : drops n f n = true) :
    drops n (stopFuel n) n = true := by
  classical
  have ex : ∃ f, drops n f n = true := ⟨f, h⟩
  unfold stopFuel
  rw [dif_pos ex]
  exact Nat.find_spec ex

theorem neverDrops_of_survives {n : ℕ} (h : drops n (stopFuel n) n = false) :
    NeverDrops n := by
  intro f
  cases t : drops n f n with
  | false => rfl
  | true =>
    rw [drops_stopFuel t] at h
    exact absurd h (by decide)

/-- The residual set: (2;1,4) parents requested by a source that never drops. -/
def Residual (rays : List RequestRay) (c : ℕ) : Prop :=
  ∃ r ∈ rays, ∃ t, 0 < r.parentStride ∧ parent r t = c ∧ c % 144 = 10 ∧
    NeverDrops (source r t)

theorem sparse_stopFuel_iff {rays : List RequestRay} {c : ℕ} :
    sparse stopFuel rays c = true ↔ Residual rays c := by
  constructor
  · intro h
    obtain ⟨r, mem, t, stride, eq, profile, live⟩ := sparse_iff.mp h
    exact ⟨r, mem, t, stride, eq, profile, neverDrops_of_survives live⟩
  · rintro ⟨r, mem, t, stride, eq, profile, nd⟩
    exact sparse_iff.mpr ⟨r, mem, t, stride, eq, profile, nd _⟩

/-- The residual set lies inside the sparse set of every fuel, in particular the paper `S`. -/
theorem sparse_of_residual {fuel : ℕ → ℕ} {rays : List RequestRay} {c : ℕ}
    (h : Residual rays c) : sparse fuel rays c = true := by
  obtain ⟨r, mem, t, stride, eq, profile, nd⟩ := h
  exact sparse_iff.mpr ⟨r, mem, t, stride, eq, profile, nd _⟩

/-- **The callback is needed only on the residual set.** Same hypotheses as
`TriplingOneFamilySparseRequests.agreement`, with the rank of the fuel `stopFuel`
(the parent itself on `Residual`, `9 K c` elsewhere). -/
theorem agreement_residual {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ B, 0 < B → Residual rays B →
      TriplingAgreementBelowWith (rank stopFuel rays K) P B → Q P B)
    {B : ℕ} (pB : 0 < B) (adm : B % 9 = 1) : Q P B :=
  agreement (fuel := stopFuel) raw bounds hp
    (fun c pc hit below => callback c pc (sparse_stopFuel_iff.mp hit) below) pB adm

/-- If every request source drops below itself, no comparison is left. -/
theorem constant_of_all_drop {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (alldrop : ∀ r ∈ rays, ∀ t, ∃ f, drops (source r t) f (source r t) = true)
    (n : ℕ) (pn : 0 < n) : P n ↔ P 1 := by
  refine constant_of_sparse (fuel := stopFuel) raw bounds hp ?_ n pn
  intro c _ hit
  obtain ⟨r, mem, t, _, _, _, nd⟩ := sparse_stopFuel_iff.mp hit
  obtain ⟨f, hf⟩ := alldrop r mem t
  rw [nd f] at hf
  exact absurd hf Bool.false_ne_true

/-- A source above 1 that reaches 1 is not never-dropping. -/
theorem not_neverDrops_of_reaches {n j : ℕ} (h1 : 1 < n) (h : shortcutStep^[j] n = 1) :
    ¬NeverDrops n := by
  intro nd
  refine (neverDrops_iff n).mp nd j ?_
  rw [h]
  exact ⟨Nat.one_pos, h1⟩

/-- If the residual set is empty, no comparison is left. -/
theorem constant_of_residual_empty {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (empty : ∀ c, ¬Residual rays c) (n : ℕ) (pn : 0 < n) : P n ↔ P 1 := by
  refine constant_of_all_drop raw bounds hp ?_ n pn
  intro r mem t
  by_contra no
  obtain ⟨stride, h⟩ := bounds r mem
  obtain ⟨_, profile, _⟩ := h t
  refine empty (parent r t) ⟨r, mem, t, stride, rfl, profile, ?_⟩
  intro f
  cases d : drops (source r t) f (source r t) with
  | false => rfl
  | true => exact (no ⟨f, d⟩).elim

#print axioms drops_iff
#print axioms neverDrops_iff
#print axioms sparse_stopFuel_iff
#print axioms sparse_of_residual
#print axioms agreement_residual
#print axioms constant_of_all_drop
#print axioms not_neverDrops_of_reaches
#print axioms constant_of_residual_empty

end CollatzConjecture.OneFamilySparseNeverDrops
