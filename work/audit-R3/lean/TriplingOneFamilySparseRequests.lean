import Collatz.Community.Ledger.TriplingChargedClassRank

/-! Source-side pruning for a finite one-family certificate.

This module does not supply the raw numerical certificate, prove that the
remaining sparse comparisons hold, or assert a density theorem. It proves
that a finite ordinary descent test can remove a source's entire request
list, and that the retained requests are paid at the ORIGINAL outside parent
in the sparse one-family rank. The exact finite request table is an input.
-/
namespace CollatzConjecture.TriplingOneFamilySparseRequests
open TriplingAffineRoute

abbrev Q (P : ℕ → Prop) (c : ℕ) : Prop := P c ↔ P (9*c-1)

/-- One gate occurrence on one positive-cofactor source ray. -/
structure RequestRay where
  sourceBase : ℕ
  sourceStride : ℕ
  parentBase : ℕ
  parentStride : ℕ
deriving DecidableEq

def source (r : RequestRay) (t : ℕ) : ℕ := r.sourceBase+r.sourceStride*t
def parent (r : RequestRay) (t : ℕ) : ℕ := r.parentBase+r.parentStride*t

/-- A bounded ordinary shortcut test. Both positivity and strict descent are
checked, including the last permitted iterate. -/
def drops (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (0<x ∧ x<n)
  | f+1, x => decide (0<x ∧ x<n) || drops n f (shortcutStep x)

theorem drops_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (n : ℕ) : ∀ f x, drops n f x=true → ∃ y, 0<y ∧ y<n ∧ (P x ↔ P y)
  | 0, x, h => by
      have h' : 0<x ∧ x<n := by simpa [drops] using h
      exact ⟨x,h'.1,h'.2,Iff.rfl⟩
  | f+1, x, h => by
      simp only [drops,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with h | h
      · exact ⟨x,h.1,h.2,Iff.rfl⟩
      · obtain ⟨y,py,lt,lab⟩ := drops_sound hp n f _ h
        exact ⟨y,py,lt,(hp x).trans lab⟩

theorem drops_mono (n : ℕ) : ∀ g f x, f≤g → drops n f x=true → drops n g x=true
  | 0, f, x, le, h => by
      have eq : f=0 := by omega
      simpa only [eq] using h
  | g+1, 0, x, _, h => by
      have hit : 0<x ∧ x<n := by simpa [drops] using h
      simp [drops,hit]
  | g+1, f+1, x, le, h => by
      simp only [drops,Bool.or_eq_true] at h ⊢
      rcases h with hit | later
      · exact Or.inl hit
      · exact Or.inr (drops_mono n g f _ (by omega) later)

/-- The exact pointwise sparse membership test. A proposed parent determines
at most one cofactor for each positive-stride request ray. -/
def liveRay (fuel : ℕ → ℕ) (r : RequestRay) (c : ℕ) : Bool :=
  if 0<r.parentStride ∧ r.parentBase≤c ∧ c%144=10 then
    let t := (c-r.parentBase)/r.parentStride
    decide (parent r t=c) && !drops (source r t) (fuel (source r t)) (source r t)
  else false

def sparse (fuel : ℕ → ℕ) (rays : List RequestRay) (c : ℕ) : Bool :=
  rays.any (fun r => liveRay fuel r c)

theorem liveRay_of_survives {fuel : ℕ → ℕ} {r : RequestRay} {t : ℕ}
    (stride : 0<r.parentStride) (profile : parent r t%144=10)
    (survives : drops (source r t) (fuel (source r t)) (source r t)=false) :
    liveRay fuel r (parent r t)=true := by
  have base : r.parentBase≤parent r t := by unfold parent; omega
  have cofactor : (parent r t-r.parentBase)/r.parentStride=t := by
    unfold parent
    rw [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ stride]
  have guard : 0<r.parentStride ∧ r.parentBase≤parent r t ∧ parent r t%144=10 :=
    ⟨stride,base,profile⟩
  simp [liveRay,guard,cofactor,survives]

theorem sparse_of_request {fuel : ℕ → ℕ} {rays : List RequestRay}
    {r : RequestRay} (mem : r∈rays) {t : ℕ}
    (stride : 0<r.parentStride) (profile : parent r t%144=10)
    (survives : drops (source r t) (fuel (source r t)) (source r t)=false) :
    sparse fuel rays (parent r t)=true :=
  List.any_eq_true.mpr ⟨r,mem,liveRay_of_survives stride profile survives⟩

theorem sparse_profile {fuel : ℕ → ℕ} {rays : List RequestRay} {c : ℕ}
    (h : sparse fuel rays c=true) : c%144=10 := by
  obtain ⟨r,_,h⟩ := List.any_eq_true.mp h
  unfold liveRay at h
  split at h
  · rename_i hit; exact hit.2.2
  · contradiction

theorem sparse_iff {fuel : ℕ → ℕ} {rays : List RequestRay} {c : ℕ} :
    sparse fuel rays c=true ↔ ∃ r∈rays, ∃ t,
      0<r.parentStride ∧ parent r t=c ∧ c%144=10 ∧
      drops (source r t) (fuel (source r t)) (source r t)=false := by
  constructor
  · intro h
    obtain ⟨r,mem,h⟩ := List.any_eq_true.mp h
    unfold liveRay at h
    split at h
    · rename_i hit
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      have survives : drops (source r ((c-r.parentBase)/r.parentStride))
          (fuel (source r ((c-r.parentBase)/r.parentStride)))
          (source r ((c-r.parentBase)/r.parentStride))=false := by
        cases test : drops (source r ((c-r.parentBase)/r.parentStride))
          (fuel (source r ((c-r.parentBase)/r.parentStride)))
          (source r ((c-r.parentBase)/r.parentStride)) <;> simp_all
      exact ⟨r,mem,_,hit.1,h.1,hit.2.2,survives⟩
    · contradiction
  · rintro ⟨r,mem,t,stride,eq,profile,survives⟩
    rw [←eq]
    exact sparse_of_request mem stride (eq ▸ profile) survives

/-- Longer ordinary lookahead can only remove requested parents. -/
theorem sparse_mono {fuel longer : ℕ → ℕ} {rays : List RequestRay} {c : ℕ}
    (more : ∀ n, fuel n≤longer n) (hit : sparse longer rays c=true) :
    sparse fuel rays c=true := by
  obtain ⟨r,mem,t,stride,eq,profile,live⟩ := sparse_iff.mp hit
  apply sparse_iff.mpr
  refine ⟨r,mem,t,stride,eq,profile,?_⟩
  cases test : drops (source r t) (fuel (source r t)) (source r t) with
  | false => rfl
  | true =>
      have h := drops_mono (source r t) _ _ _ (more _) test
      rw [live] at h
      contradiction

/-- A raw finite-certificate soundness interface. Its numerical word checks
must be supplied separately. It describes the requests of the actual source,
not agreement at every parent in the family. -/
def SourceRule (rays : List RequestRay) : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ n, 1<n →
    (∀ r∈rays, ∀ t, source r t=n → Q P (parent r t)) →
    ∃ y, 0<y ∧ y<n ∧ (P n ↔ P y)

/-- Simple finite-data obligations: each request is a positive parent in 214
and is bounded at its own source by the certificate's constant K. -/
def RayBounds (rays : List RequestRay) (K : ℕ) : Prop :=
  ∀ r∈rays, 0<r.parentStride ∧ ∀ t,
    0<parent r t ∧ parent r t%144=10 ∧ parent r t<K*source r t

def rayOK (K : ℕ) (r : RequestRay) : Bool :=
  decide (0<r.parentStride ∧ 0<r.parentBase ∧ r.parentBase%144=10 ∧
    r.parentStride%144=0 ∧ r.parentBase<K*r.sourceBase ∧
    r.parentStride≤K*r.sourceStride)

/-- All universal ray bounds reduce to finite coefficient checks. -/
theorem bounds_of_checked {rays : List RequestRay} {K : ℕ}
    (checked : rays.all (rayOK K)=true) : RayBounds rays K := by
  intro r mem
  have h := List.all_eq_true.mp checked r mem
  simp only [rayOK,decide_eq_true_eq] at h
  obtain ⟨stride,pos,base,step,strict,slope⟩ := h
  refine ⟨stride,fun t => ⟨?_,?_,?_⟩⟩
  · unfold parent; omega
  · simp only [parent,Nat.add_mod,Nat.mul_mod,base,step,zero_mul,Nat.zero_mod,add_zero]
  · have le := Nat.mul_le_mul_right t slope
    unfold parent source
    nlinarith

/-- Finite prefix pruning removes every request at once whenever the ordinary
test succeeds. Only requests of surviving sources require comparisons. -/
theorem descent_of_sparse {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, 0<c → sparse fuel rays c=true → Q P c)
    {n : ℕ} (hn : 1<n) : ∃ y, 0<y ∧ y<n ∧ (P n ↔ P y) := by
  cases test : drops n (fuel n) n with
  | true => exact drops_sound hp n _ _ test
  | false =>
    apply raw P hp n hn
    intro r mem t src
    obtain ⟨stride,h⟩ := bounds r mem
    obtain ⟨pos,profile,_⟩ := h t
    apply gates _ pos
    apply sparse_of_request mem stride profile
    simpa only [src] using test

theorem constant_of_sparse {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (gates : ∀ c, 0<c → sparse fuel rays c=true → Q P c)
    (n : ℕ) (pn : 0<n) : P n ↔ P 1 := by
  apply initial_segment_of_integer_descent (N:=n) ?_ n pn le_rfl
  intro x hx _
  exact descent_of_sparse raw bounds hp gates (by omega)

def rank (fuel : ℕ → ℕ) (rays : List RequestRay) (K n : ℕ) : ℕ :=
  if sparse fuel rays n=true then n else 9*K*n

theorem rank_at_sparse {fuel : ℕ → ℕ} {rays : List RequestRay} {K c : ℕ}
    (hit : sparse fuel rays c=true) : rank fuel rays K c=c := by
  simp [rank,hit]

/-- Local interval at the original B. A failed source-prefix test marks every
request as sparse, where its rank is exactly its numerical parent. -/
theorem interval {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B n : ℕ}
    (below : TriplingAgreementBelowWith (rank fuel rays K) P B)
    (pn : 0<n) (cash : K*n≤rank fuel rays K B) : P n ↔ P 1 := by
  apply initial_segment_of_integer_descent (N:=n) ?_ n pn le_rfl
  intro x hx le
  cases test : drops x (fuel x) x with
  | true => exact drops_sound hp x _ _ test
  | false =>
    apply raw P hp x (by omega)
    intro r mem t src
    obtain ⟨stride,h⟩ := bounds r mem
    obtain ⟨pos,profile,bound⟩ := h t
    have hit : sparse fuel rays (parent r t)=true :=
      sparse_of_request mem stride profile (by simpa only [src] using test)
    apply below _ pos (by omega)
    rw [rank_at_sparse hit]
    rw [src] at bound
    exact bound.trans_le ((Nat.mul_le_mul_left K le).trans cash)

/-- Every outside parent is discharged using its SAME original Below.
There is no appeal to the old M9 or tiered 214 rank. -/
theorem outside {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (pB : 0<B) (off : sparse fuel rays B=false)
    (below : TriplingAgreementBelowWith (rank fuel rays K) P B) : Q P B := by
  have rB : rank fuel rays K B=9*K*B := by simp [rank,off]
  have lo := interval raw bounds hp below pB (by rw [rB]; nlinarith)
  have hi := interval raw bounds hp below (show 0<9*B-1 by omega)
    (by
      rw [rB]
      calc K*(9*B-1) ≤ K*(9*B) := Nat.mul_le_mul_left K (Nat.sub_le _ _)
           _ = 9*K*B := by ring)
  exact lo.trans hi.symm

/-- The remaining mathematical callback is precisely the comparisons in the
decidable sparse set, each under original Below at its own parent. -/
theorem agreement {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ B, 0<B → sparse fuel rays B=true →
      TriplingAgreementBelowWith (rank fuel rays K) P B → Q P B)
    {B : ℕ} (pB : 0<B) (adm : B%9=1) : Q P B := by
  apply TriplingLowClockRank.agreement_of_rank_step (V:=rank fuel rays K) ?_ pB adm
  intro c pc _ below
  cases hit : sparse fuel rays c with
  | true => exact callback c pc hit below
  | false => exact outside raw bounds hp pc hit below

#print axioms sparse_iff
#print axioms sparse_mono
#print axioms bounds_of_checked
#print axioms constant_of_sparse
#print axioms interval
#print axioms outside
#print axioms agreement
end CollatzConjecture.TriplingOneFamilySparseRequests
