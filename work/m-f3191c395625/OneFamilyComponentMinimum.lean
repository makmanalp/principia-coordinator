import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-!
# The one-family callback is needed only at parents of component minima

Part m-f3191c395625 (thinking track, @mali). `TriplingOneFamilySparseRequests` prunes a request
source with the forward test `drops`. Its proofs use only the soundness of that test, so they are
repeated here for an arbitrary sound pruning predicate `Dead`. The instance `HasSmaller n` ("some
smaller positive integer has a common shortcut iterate with `n`") leaves exactly the parents of
request sources that are the minimum of their Collatz component (`MinParent`).

* `agreement`: the callback is needed only at `Live Dead rays`, at the rank `rankOf Dead rays K`.
* `agreement_componentMin`: the case `Dead = HasSmaller`; the callback set is `MinParent rays`.
* `request_fails_at_min`: from `SourceRule` alone, a component minimum `m > 1` is a request source
  and the comparison fails at one of its requests for the invariant label `Joined m`.
* `Q_fails_below_min`: if `B < m` and `9 B - 1` is joined to the component minimum `m`, the
  comparison at `B` fails for the label `Joined m`.
* `constant_of_no_minParent`: if `MinParent rays` is empty, every invariant label is constant.

This file supplies no certificate data and proves no comparison. It does not say that
`MinParent rays` is empty: for a request table satisfying `SourceRule`, that statement is
equivalent to the absence of a second Collatz component.
-/

namespace CollatzConjecture.OneFamilyComponentMinimum

open TriplingAffineRoute TriplingOneFamilySparseRequests

/-- `n` and `y` have a common shortcut iterate. -/
def Joined (n y : ℕ) : Prop := ∃ i j, shortcutStep^[i] n = shortcutStep^[j] y

theorem label_iterate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (i x : ℕ), P x ↔ P (shortcutStep^[i] x)
  | 0, _ => Iff.rfl
  | i+1, x => (hp x).trans (label_iterate hp i (shortcutStep x))

theorem joined_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {n y : ℕ}
    (h : Joined n y) : P n ↔ P y := by
  obtain ⟨i, j, e⟩ := h
  have a := label_iterate hp i n
  have b := label_iterate hp j y
  rw [e] at a
  exact a.trans b.symm

theorem joined_step (m n : ℕ) : Joined m n ↔ Joined m (shortcutStep n) := by
  constructor
  · rintro ⟨i, j, e⟩
    refine ⟨i+1, j, ?_⟩
    have a : shortcutStep^[i+1] m = shortcutStep (shortcutStep^[i] m) :=
      Function.iterate_succ_apply' shortcutStep i m
    have b : shortcutStep^[j] (shortcutStep n) = shortcutStep (shortcutStep^[j] n) :=
      (Function.iterate_succ_apply shortcutStep j n).symm.trans
        (Function.iterate_succ_apply' shortcutStep j n)
    rw [a, b, e]
  · rintro ⟨i, j, e⟩
    exact ⟨i, j+1, e.trans (Function.iterate_succ_apply shortcutStep j n).symm⟩

/-- A sound pruning predicate: a dead integer has a smaller positive integer with the same
label, for every invariant label. -/
def Sound (Dead : ℕ → Prop) : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ n, Dead n →
    ∃ y, 0<y ∧ y<n ∧ (P n ↔ P y)

/-- Parents requested by a source that is not pruned. -/
def Live (Dead : ℕ → Prop) (rays : List RequestRay) (c : ℕ) : Prop :=
  ∃ r ∈ rays, ∃ t, parent r t = c ∧ ¬Dead (source r t)

open Classical in
/-- The rank: the parent itself on `Live`, `9 K c` elsewhere. -/
noncomputable def rankOf (Dead : ℕ → Prop) (rays : List RequestRay) (K n : ℕ) : ℕ :=
  if Live Dead rays n then n else 9*K*n

theorem rank_live {Dead : ℕ → Prop} {rays : List RequestRay} {K c : ℕ}
    (hit : Live Dead rays c) : rankOf Dead rays K c = c := by
  unfold rankOf
  exact if_pos hit

theorem rank_off {Dead : ℕ → Prop} {rays : List RequestRay} {K c : ℕ}
    (off : ¬Live Dead rays c) : rankOf Dead rays K c = 9*K*c := by
  unfold rankOf
  exact if_neg off

theorem descent {Dead : ℕ → Prop} {rays : List RequestRay} {K : ℕ}
    (sound : Sound Dead) (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, 0<c → Live Dead rays c → Q P c)
    {n : ℕ} (hn : 1<n) : ∃ y, 0<y ∧ y<n ∧ (P n ↔ P y) := by
  by_cases d : Dead n
  · exact sound P hp n d
  · apply raw P hp n hn
    intro r mem t src
    obtain ⟨_, h⟩ := bounds r mem
    obtain ⟨pos, _, _⟩ := h t
    exact gates _ pos ⟨r, mem, t, rfl, by rw [src]; exact d⟩

theorem interval {Dead : ℕ → Prop} {rays : List RequestRay} {K : ℕ}
    (sound : Sound Dead) (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ}
    (below : TriplingAgreementBelowWith (rankOf Dead rays K) P B)
    (pn : 0<n) (cash : K*n ≤ rankOf Dead rays K B) : P n ↔ P 1 := by
  apply initial_segment_of_integer_descent (N:=n) ?_ n pn le_rfl
  intro x hx le
  by_cases d : Dead x
  · exact sound P hp x d
  · apply raw P hp x (by omega)
    intro r mem t src
    obtain ⟨stride, h⟩ := bounds r mem
    obtain ⟨pos, profile, bound⟩ := h t
    have hit : Live Dead rays (parent r t) := ⟨r, mem, t, rfl, by rw [src]; exact d⟩
    apply below _ pos (by omega)
    rw [rank_live hit]
    rw [src] at bound
    exact bound.trans_le ((Nat.mul_le_mul_left K le).trans cash)

theorem outside {Dead : ℕ → Prop} {rays : List RequestRay} {K : ℕ}
    (sound : Sound Dead) (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (pB : 0<B) (off : ¬Live Dead rays B)
    (below : TriplingAgreementBelowWith (rankOf Dead rays K) P B) : Q P B := by
  have rB : rankOf Dead rays K B = 9*K*B := rank_off off
  have lo := interval sound raw bounds hp below pB (by rw [rB]; nlinarith)
  have hi := interval sound raw bounds hp below (show 0<9*B-1 by omega)
    (by
      rw [rB]
      calc K*(9*B-1) ≤ K*(9*B) := Nat.mul_le_mul_left K (Nat.sub_le _ _)
           _ = 9*K*B := by ring)
  exact lo.trans hi.symm

/-- The callback is needed only at parents requested by a source that is not pruned. -/
theorem agreement {Dead : ℕ → Prop} {rays : List RequestRay} {K : ℕ}
    (sound : Sound Dead) (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ B, 0<B → Live Dead rays B →
      TriplingAgreementBelowWith (rankOf Dead rays K) P B → Q P B)
    {B : ℕ} (pB : 0<B) (adm : B%9=1) : Q P B := by
  apply TriplingLowClockRank.agreement_of_rank_step (V:=rankOf Dead rays K) ?_ pB adm
  intro c pc _ below
  by_cases hit : Live Dead rays c
  · exact callback c pc hit below
  · exact outside sound raw bounds hp pc hit below

/-- Some smaller positive integer has a common iterate with `n`. -/
def HasSmaller (n : ℕ) : Prop := ∃ y, 0<y ∧ y<n ∧ Joined n y

/-- `n` is the least positive integer of its Collatz component. -/
def ComponentMin (n : ℕ) : Prop := ∀ y, 0<y → Joined n y → n ≤ y

theorem hasSmaller_sound : Sound HasSmaller := by
  intro P hp n h
  obtain ⟨y, py, lt, j⟩ := h
  exact ⟨y, py, lt, joined_label hp j⟩

theorem not_hasSmaller_iff {n : ℕ} : ¬HasSmaller n ↔ ComponentMin n := by
  constructor
  · intro h y py j
    by_contra lt
    exact h ⟨y, py, by omega, j⟩
  · rintro h ⟨y, py, lt, j⟩
    have le := h y py j
    omega

/-- Parents requested by a source that is the minimum of its component. -/
def MinParent (rays : List RequestRay) (c : ℕ) : Prop :=
  ∃ r ∈ rays, ∃ t, parent r t = c ∧ ComponentMin (source r t)

theorem live_iff {rays : List RequestRay} {c : ℕ} :
    Live HasSmaller rays c ↔ MinParent rays c := by
  constructor
  · rintro ⟨r, mem, t, e, h⟩
    exact ⟨r, mem, t, e, not_hasSmaller_iff.mp h⟩
  · rintro ⟨r, mem, t, e, h⟩
    exact ⟨r, mem, t, e, not_hasSmaller_iff.mpr h⟩

/-- **The callback is needed only at parents of component minima.** -/
theorem agreement_componentMin {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ B, 0<B → MinParent rays B →
      TriplingAgreementBelowWith (rankOf HasSmaller rays K) P B → Q P B)
    {B : ℕ} (pB : 0<B) (adm : B%9=1) : Q P B :=
  agreement hasSmaller_sound raw bounds hp
    (fun c pc hit below => callback c pc (live_iff.mp hit) below) pB adm

/-- If no request source is a component minimum, every invariant label is constant. -/
theorem constant_of_no_minParent {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (empty : ∀ c, ¬MinParent rays c) (n : ℕ) (pn : 0<n) : P n ↔ P 1 := by
  apply initial_segment_of_integer_descent (N:=n) ?_ n pn le_rfl
  intro x hx _
  exact descent hasSmaller_sound raw bounds hp
    (fun c _ hit => absurd (live_iff.mp hit) (empty c)) (by omega)

/-- From `SourceRule` alone: a component minimum above 1 is a request source, and the comparison
fails at one of its requests for the invariant label "joined to `m`". -/
theorem request_fails_at_min {rays : List RequestRay} (raw : SourceRule rays) {m : ℕ}
    (hm : 1 < m) (hmin : ComponentMin m) :
    ∃ r ∈ rays, ∃ t, source r t = m ∧ ¬Q (Joined m) (parent r t) := by
  by_contra no
  obtain ⟨y, py, lt, lab⟩ := raw (Joined m) (joined_step m) m hm (by
    intro r mem t src
    by_contra bad
    exact no ⟨r, mem, t, src, bad⟩)
  have j : Joined m y := lab.mp ⟨0, 0, rfl⟩
  have le := hmin y py j
  omega

/-- If `B` is below the component minimum `m` and `9 B - 1` is joined to `m`, the comparison at
`B` fails for the label "joined to `m`". -/
theorem Q_fails_below_min {m B : ℕ} (hmin : ComponentMin m) (pB : 0<B) (lt : B < m)
    (up : Joined m (9*B-1)) : ¬Q (Joined m) B := by
  intro q
  have j : Joined m B := q.mpr up
  have le := hmin B pB j
  omega

#print axioms agreement
#print axioms agreement_componentMin
#print axioms constant_of_no_minParent
#print axioms request_fails_at_min
#print axioms Q_fails_below_min

end CollatzConjecture.OneFamilyComponentMinimum
