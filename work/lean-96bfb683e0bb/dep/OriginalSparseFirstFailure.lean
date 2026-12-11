import Collatz.Community.Ledger.OneFamilyComponentMinimum
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

/-!
At each cutoff, proving the original sparse callbacks through that cutoff
is equivalent to finding ordinary meetings through that cutoff. Before the
first failed meeting, the original wallet adds no equivalences between
ordinary components. The first failed sparse parent is quantitatively
related to the least counterexample.
-/

namespace CollatzConjecture.OriginalSparseFirstFailure

open Function TriplingAffineRoute TriplingOneFamilySparseRequests
open OneFamilyComponentMinimum (joined_label joined_step)
open OneFamilyChainEndToEnd

local notation "Meets" => OneFamilyComponentMinimum.Joined

abbrev upper (B : ℕ) := 9 * B - 1
abbrev Sparse (B : ℕ) := TriplingMersenneSupport.S B

/-- The literal one-family callback at one parent. -/
def Callback (B : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    TriplingAgreementBelowWith V P B → Q P B

private theorem joined_self (x : ℕ) : Meets x x := ⟨0, 0, rfl⟩

private theorem meeting_iff_all_labels (x y : ℕ) :
    Meets x y ↔ ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → (P x ↔ P y) := by
  constructor
  · intro h P hp
    exact joined_label hp h
  · intro h
    exact (h (Meets x) (joined_step x)).mp (joined_self x)

/-- Earlier original sparse comparisons suffice to ground every paid label.
This uses the strict parent bound in the source certificate. -/
theorem paid_of_earlier {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B y : ℕ} (earlier : ∀ c, 0 < c → Sparse c → c < B → Q P c)
    (hy : 0 < y) (paid : 196609 * y ≤ B) : P y ↔ P 1 := by
  apply initial_segment_of_integer_descent (N := y) ?_ y hy le_rfl
  intro x hx le
  cases test : drops x (Nat.size x) x with
  | true => exact drops_sound hp x _ _ test
  | false =>
    apply OneFamilyPaperSourceRule.sourceRule_paperRequests P hp x (by omega)
    intro ray mem t src
    obtain ⟨stride, bounds⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds ray mem
    obtain ⟨p, profile, cheap⟩ := bounds t
    have live : Sparse (parent ray t) :=
      sparse_of_request mem stride profile (by simpa only [src] using test)
    have le_fee := (Nat.mul_le_mul_left 196609 le).trans paid
    rw [src] at cheap
    exact earlier _ p live (cheap.trans_le le_fee)

/-- If earlier sparse gates have ordinary meetings, the original Below holds
for every invariant label. In the nonsparse case both arms are paid. -/
theorem below_of_earlier_meetings {B : ℕ} (sB : Sparse B)
    (earlier : ∀ c, 0 < c → Sparse c → c < B → Meets c (upper c))
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    TriplingAgreementBelowWith V P B := by
  intro c p _ cheaper
  have rB : V B = B := rank_at_sparse sB
  rw [rB] at cheaper
  have labels (x : ℕ) (px : 0 < x) (sx : Sparse x) (lt : x < B) : Q P x :=
    joined_label hp (earlier x px sx lt)
  by_cases sc : Sparse c
  · have rc : V c = c := rank_at_sparse sc
    rw [rc] at cheaper
    exact labels c p sc cheaper
  · have rc : V c = 9 * 196609 * c := by
      unfold V rank
      exact ite_eq_right sc
    rw [rc] at cheaper
    have left := paid_of_earlier hp labels p (by omega : 196609 * c ≤ B)
    have right := paid_of_earlier hp labels (by dsimp only [upper]; omega : 0 < upper c)
      (by dsimp only [upper]; omega : 196609 * upper c ≤ B)
    exact left.trans right.symm

/-- At the first prospective failure, earlier gates and the wallet do not
add any new identifications of ordinary components. -/
theorem callback_iff_meeting {B : ℕ} (sB : Sparse B)
    (earlier : ∀ c, 0 < c → Sparse c → c < B → Meets c (upper c)) :
    Callback B ↔ Meets B (upper B) := by
  constructor
  · intro callback
    apply (meeting_iff_all_labels B (upper B)).mpr
    intro P hp
    exact callback P hp (below_of_earlier_meetings sB earlier hp)
  · intro h P hp _
    exact joined_label hp h

/-- The original callback prefix and the ordinary meeting prefix agree at
every cutoff. No bound is put on either of the two meeting clocks. -/
theorem callback_prefix_iff_meeting_prefix (N : ℕ) :
    (∀ B, 0 < B → Sparse B → B ≤ N → Callback B) ↔
      (∀ B, 0 < B → Sparse B → B ≤ N → Meets B (upper B)) := by
  constructor
  · intro callbacks B
    induction B using Nat.strong_induction_on with
    | ind B ih =>
      intro p s cap
      apply (callback_iff_meeting s (fun c pc sc lt => ih c lt pc sc (lt.le.trans cap))).mp
      exact callbacks B p s cap
  · intro meetings B p s cap P hp _
    exact joined_label hp (meetings B p s cap)

private theorem meeting_of_reachesOne {x y : ℕ}
    (left : ReachesOne x) (right : ReachesOne y) : Meets x y := by
  obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut x).mp left
  obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut y).mp right
  exact ⟨i, j, hi.trans hj.symm⟩

/-- Any positive nonconverging orbit yields an earlier sparse gate whose two
arms differ on convergence. -/
theorem separating_gate_of_nonconvergence {n : ℕ} (pn : 0 < n) (bad : ¬ReachesOne n) :
    ∃ B, 0 < B ∧ Sparse B ∧ B < 196609 * n ∧ ¬Q ReachesOne B := by
  classical
  by_contra none
  have earlier (c : ℕ) (pc : 0 < c) (sc : Sparse c) (lt : c < 196609 * n) :
      Q ReachesOne c := by
    by_contra h
    exact none ⟨c, pc, sc, lt, h⟩
  have label := paid_of_earlier reachesOne_shortcut_invariant earlier pn le_rfl
  exact bad (label.mpr ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩))

private theorem upper_at_two {B : ℕ} (pB : 0 < B) :
    shortcutStep (shortcutStep (4 * B - 1)) = upper B := by
  have odd4 : ¬Even (4 * B - 1) := by rw [Nat.even_iff]; omega
  have odd6 : ¬Even (6 * B - 1) := by rw [Nat.even_iff]; omega
  have h4 : shortcutStep (4 * B - 1) = 6 * B - 1 := by
    change (if Even (4 * B - 1) then (4 * B - 1) / 2
      else (3 * (4 * B - 1) + 1) / 2) = 6 * B - 1
    rw [ite_eq_right odd4]
    omega
  rw [h4]
  change (if Even (6 * B - 1) then (6 * B - 1) / 2
    else (3 * (6 * B - 1) + 1) / 2) = upper B
  rw [ite_eq_right odd6]
  dsimp only [upper]
  omega

private theorem upper_seed_label {B : ℕ} (pB : 0 < B) :
    ReachesOne (4 * B - 1) ↔ ReachesOne (upper B) := by
  have label := (reachesOne_shortcut_invariant (4 * B - 1)).trans
    (reachesOne_shortcut_invariant (shortcutStep (4 * B - 1)))
  rw [upper_at_two pB] at label
  exact label

/-- If a failed sparse comparison lies below twice the least counterexample,
its lower arm converges and its smaller upper representative is a counterexample. -/
theorem failure_orientation_below_twice {m B : ℕ} (pB : 0 < B) (sB : Sparse B)
    (not_joined : ¬Meets B (upper B)) (near : B < 2 * m)
    (prior : ∀ x, 0 < x → x < m → ReachesOne x) :
    ReachesOne B ∧ ¬ReachesOne (4 * B - 1) := by
  have profile := sparse_profile (fuel := Nat.size)
    (rays := TriplingMersenneSupport.paperRequests) sB
  have hEven : Even B := by rw [Nat.even_iff]; omega
  have hStep : shortcutStep B = B / 2 := by
    change (if Even B then B / 2 else (3 * B + 1) / 2) = B / 2
    rw [ite_eq_left hEven]
  have low : ReachesOne B := (reachesOne_shortcut_invariant B).mpr (by
    rw [hStep]
    apply prior <;> omega)
  exact ⟨low, fun high => not_joined
    (meeting_of_reachesOne low ((upper_seed_label pB).mp high))⟩

/-- The first failed sparse parent, bracketed by the least counterexample m.
The earlier parents pass and the original Below holds for every invariant
predicate at B. -/
theorem first_failure_of_least_counterexample {m : ℕ} (pm : 0 < m)
    (bad : ¬ReachesOne m) (prior : ∀ x, 0 < x → x < m → ReachesOne x) :
    ∃ B, 0 < B ∧ Sparse B ∧ ¬Meets B (upper B) ∧ ¬Callback B ∧
      (∀ c, 0 < c → Sparse c → c < B → Meets c (upper c)) ∧
      m ≤ 4 * B - 1 ∧ B < 196609 * m := by
  classical
  have some : ∃ B, 0 < B ∧ Sparse B ∧ ¬Meets B (upper B) ∧ B < 196609 * m := by
    obtain ⟨B, pB, sB, lt, separates⟩ := separating_gate_of_nonconvergence pm bad
    exact ⟨B, pB, sB, fun meet => separates (joined_label reachesOne_shortcut_invariant meet), lt⟩
  let B := Nat.find some
  obtain ⟨pB, sB, not_joined, upper_bound⟩ := Nat.find_spec some
  have earlier (c : ℕ) (pc : 0 < c) (sc : Sparse c) (lt : c < B) :
      Meets c (upper c) := by
    by_contra h
    exact Nat.find_min some lt ⟨pc, sc, h, lt.trans upper_bound⟩
  have lower_bound : m ≤ 4 * B - 1 := by
    by_contra! too_low
    have low := prior B pB (by omega)
    have high := (upper_seed_label pB).mp (prior (4 * B - 1) (by omega) too_low)
    exact not_joined (meeting_of_reachesOne low high)
  exact ⟨B, pB, sB, not_joined,
    fun callback => not_joined ((callback_iff_meeting sB earlier).mp callback),
    earlier, lower_bound, upper_bound⟩

#print axioms paid_of_earlier
#print axioms callback_prefix_iff_meeting_prefix
#print axioms separating_gate_of_nonconvergence
#print axioms failure_orientation_below_twice
#print axioms first_failure_of_least_counterexample

end CollatzConjecture.OriginalSparseFirstFailure
