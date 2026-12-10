import Collatz.Community.Ledger.TriplingSparsePlainDescents
import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Ledger.BasinDensityBridge

/-! # Ordinary exits on a residual sparse set are equivalent to Collatz

Let `rays` be a request table with the raw `SourceRule` and `RayBounds` at a
label price `0 < K ≤ 196609`, and let `D` be ANY class of sparse parents that is
already covered, meaning that for every shortcut-invariant `P` the original
`TriplingAgreementBelowWith (rank fuel rays K) P B` gives `Q P B` at every sparse
`B` in `D` (a hypothesis here, `covered`).

`residual_criterion`: every `n > 0` reaches 1 if and only if every sparse
`B ≥ K` outside `D` has two positive ordinary terminals
`u = T^[i] B`, `v = T^[j] (9B-1)` with `K*u ≤ B` and `K*v ≤ B`.

The 1366 small parents `10+144j < 196609` are discharged by a kernel-checked
reach-one table (`base_checked`: first hits within 173 shortcut steps from `B`
and within 257 from `9B-1`). The converse takes the terminal `1`.

`residual_criterion_paper` specializes to `TriplingMersenneSupport.paperRequests`
with `fuel = Nat.size` and `K = 196609`; its `SourceRule` and `RayBounds`
remain explicit premises (their Lean instance is the open part
lean-68d80030f4e5). Nothing here proves a comparison on any part of `S`.
-/

namespace CollatzConjecture.TriplingOneFamilySparseRequests
open Function TriplingAffineRoute

/-- Shortcut reachability of 1. -/
def SReach (n : ℕ) : Prop := ∃ i, shortcutStep^[i] n = 1

theorem sreach_step (n : ℕ) : SReach n ↔ SReach (shortcutStep n) := by
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [Function.iterate_zero, id] at hi
      subst hi
      exact ⟨1, by decide⟩
    | succ i => exact ⟨i, by rwa [Function.iterate_succ_apply] at hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i + 1, by rwa [Function.iterate_succ_apply]⟩

/-- A computable copy of the shortcut map. -/
def st (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem st_eq (n : ℕ) : st n = shortcutStep n := by
  show _ = (if Even n then n / 2 else (3 * n + 1) / 2)
  unfold st
  by_cases h : n % 2 = 0
  · rw [if_pos h, if_pos (Nat.even_iff.mpr h)]
  · rw [if_neg h, if_neg (fun e => h (Nat.even_iff.mp e))]

/-- Bounded test: the shortcut orbit of `n` hits 1 within `f` steps. -/
def hitB : ℕ → ℕ → Bool
  | 0, n => n == 1
  | f + 1, n => n == 1 || hitB f (st n)

theorem hitB_sound : ∀ f n, hitB f n = true → SReach n
  | 0, n, h => ⟨0, by simpa [hitB] using h⟩
  | f + 1, n, h => by
      simp only [hitB, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · exact ⟨0, h⟩
      · have := hitB_sound f _ h
        rw [st_eq] at this
        exact (sreach_step n).mpr this

def baseRow (j : ℕ) : Bool := hitB 173 (10 + 144 * j) && hitB 257 (89 + 1296 * j)

set_option maxRecDepth 16384 in
/-- All 1366 one-family parents `10+144j < 196609` and their partners reach 1. -/
theorem base_checked : (List.range 1366).all baseRow = true := by decide +kernel

theorem base_small (B : ℕ) (hB : B < 196609) (h10 : B % 144 = 10) :
    SReach B ∧ SReach (9 * B - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, B = 10 + 144 * j := ⟨B / 144, by omega⟩
  have hj : j < 1366 := by omega
  have row := List.all_eq_true.mp base_checked j (List.mem_range.mpr hj)
  simp only [baseRow, Bool.and_eq_true] at row
  refine ⟨hitB_sound _ _ row.1, ?_⟩
  have e : 9 * (10 + 144 * j) - 1 = 89 + 1296 * j := by omega
  rw [e]
  exact hitB_sound _ _ row.2

/-- The residual criterion, for an arbitrary covered class `D`. -/
theorem residual_criterion {fuel : ℕ → ℕ} {rays : List RequestRay} {K : ℕ}
    (raw : SourceRule rays) (bounds : RayBounds rays K) (hK0 : 0 < K) (hK : K ≤ 196609)
    (D : ℕ → Prop)
    (covered : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0 < B →
      sparse fuel rays B = true → D B →
      TriplingAgreementBelowWith (rank fuel rays K) P B → Q P B) :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, sparse fuel rays B = true → K ≤ B → ¬ D B →
        ∃ i j, 0 < shortcutStep^[i] B ∧ K * shortcutStep^[i] B ≤ B ∧
          0 < shortcutStep^[j] (9 * B - 1) ∧ K * shortcutStep^[j] (9 * B - 1) ≤ B := by
  constructor
  · intro h B _ hKB _
    obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut B).mp (h B (by omega))
    obtain ⟨j, hj⟩ := (reachesOne_iff_shortcut (9 * B - 1)).mp (h _ (by omega))
    refine ⟨i, j, ?_, ?_, ?_, ?_⟩
    · rw [hi]; omega
    · rw [hi]; omega
    · rw [hj]; omega
    · rw [hj]; omega
  · intro exits n hn
    have gates : ∀ c, 0 < c → sparse fuel rays c = true → Q SReach c := by
      intro c pc hc
      have h10 := sparse_profile hc
      refine agreement (fuel := fuel) (P := SReach) (B := c) raw bounds sreach_step
        (fun B pB hsB below => ?_) pc (by omega)
      by_cases hD : D B
      · exact covered SReach sreach_step B pB hsB hD below
      · by_cases hKB : K ≤ B
        · obtain ⟨i, j, p1, c1, p2, c2⟩ := exits B hsB hKB hD
          exact Q_of_plain_descents_le raw bounds sreach_step below hK0 i j p1 c1 p2 c2
        · have b := base_small B (by omega) (sparse_profile hsB)
          exact iff_of_true b.1 b.2
    have key := constant_of_sparse raw bounds sreach_step gates n hn
    exact (reachesOne_iff_shortcut n).mpr (key.mpr ⟨0, rfl⟩)

/-- The criterion on the paper's sparse set `S` at the original price. -/
theorem residual_criterion_paper
    (raw : SourceRule TriplingMersenneSupport.paperRequests)
    (bounds : RayBounds TriplingMersenneSupport.paperRequests 196609)
    (D : ℕ → Prop)
    (covered : ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0 < B →
      TriplingMersenneSupport.S B → D B →
      TriplingAgreementBelowWith (rank Nat.size TriplingMersenneSupport.paperRequests 196609) P B →
      Q P B) :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ B, TriplingMersenneSupport.S B → 196609 ≤ B → ¬ D B →
        ∃ i j, 0 < shortcutStep^[i] B ∧ 196609 * shortcutStep^[i] B ≤ B ∧
          0 < shortcutStep^[j] (9 * B - 1) ∧ 196609 * shortcutStep^[j] (9 * B - 1) ≤ B :=
  residual_criterion raw bounds (by norm_num) le_rfl D covered

end CollatzConjecture.TriplingOneFamilySparseRequests
