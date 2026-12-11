import Collatz.Community.Ledger.TriplingFullHorizonBallotCensus

/-! # Inequalities between ballot counts of parity words

`FullHorizonOccupancy.ballotCount g m k` counts the parity words of length `m` with `k` odd
letters all of whose nonempty prefixes pass the gate `g`.  This file compares three gates by
injections on words, written as inductions on the Pascal recurrence:

* `dyadicBarrier`: `2 ^ i < 2 * 3 ^ k` (necessary for a live source in a dyadic shell);
* `gateG`: `2 ^ i ≤ 3 ^ k` (no prefix contracts);
* `gateR L C`: `gateG`, and at the last length `L` a reserve `2 ^ (L + C) ≤ 3 ^ k`.

Results: `tot_add_le` (prefix closure), `totV_le_four_totG` (prepend two odd letters) and
`totG_le_totR` (append `r + 1` odd letters).  They are the counting half of the argument of
Principia note n-9044d722f8 that a progression with a noncontracting forced prefix carries a
positive share of all live sources.  Nothing here concerns the conjecture itself. -/

namespace CollatzConjecture.FullHorizonShare

open Finset
open CollatzConjecture.FullHorizonOccupancy

/-- Number of parity words of length `m` passing the gate at every nonempty prefix. -/
def tot (g : ℕ → ℕ → Bool) (m : ℕ) : ℕ := ∑ k ∈ range (m + 1), ballotCount g m k

/-- The noncontracting gate `2 ^ i ≤ 3 ^ k`. -/
def gateG (i k : ℕ) : Bool := decide (2 ^ i ≤ 3 ^ k)

/-- The noncontracting gate with a terminal reserve of `C` halvings at length `L`. -/
def gateR (L C i k : ℕ) : Bool := decide (2 ^ i ≤ 3 ^ k ∧ (i = L → 2 ^ (L + C) ≤ 3 ^ k))

theorem bc_zero (g : ℕ → ℕ → Bool) (k : ℕ) :
    ballotCount g 0 k = if k = 0 then 1 else 0 := by
  first
    | rfl
    | simp [ballotCount]

theorem bc_succ_zero (g : ℕ → ℕ → Bool) (m : ℕ) :
    ballotCount g (m + 1) 0 = if g (m + 1) 0 = true then ballotCount g m 0 else 0 := by
  first
    | rfl
    | simp [ballotCount]

theorem bc_succ_succ (g : ℕ → ℕ → Bool) (m k : ℕ) :
    ballotCount g (m + 1) (k + 1) =
      if g (m + 1) (k + 1) = true then ballotCount g m (k + 1) + ballotCount g m k else 0 := by
  first
    | rfl
    | simp [ballotCount]

theorem bc_eq_zero_of_lt (g : ℕ → ℕ → Bool) : ∀ (m k : ℕ), m < k → ballotCount g m k = 0 := by
  intro m
  induction m with
  | zero =>
    intro k hk
    rw [bc_zero, if_neg (by omega)]
  | succ m ih =>
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [bc_succ_succ, ih (j + 1) (by omega), ih j (by omega)]
    simp

theorem gate_of_bc_pos (g : ℕ → ℕ → Bool) {m k : ℕ} (h : 0 < ballotCount g (m + 1) k) :
    g (m + 1) k = true := by
  by_contra hg
  cases k with
  | zero =>
    rw [bc_succ_zero, if_neg hg] at h
    exact absurd h (lt_irrefl 0)
  | succ k =>
    rw [bc_succ_succ, if_neg hg] at h
    exact absurd h (lt_irrefl 0)

theorem bc_succ_zero_le (g : ℕ → ℕ → Bool) (m : ℕ) :
    ballotCount g (m + 1) 0 ≤ ballotCount g m 0 := by
  rw [bc_succ_zero]
  split
  · exact le_refl _
  · exact Nat.zero_le _

theorem bc_succ_le (g : ℕ → ℕ → Bool) (m k : ℕ) :
    ballotCount g (m + 1) (k + 1) ≤ ballotCount g m (k + 1) + ballotCount g m k := by
  rw [bc_succ_succ]
  split
  · exact le_refl _
  · exact Nat.zero_le _

/-- Prefix closure: one more letter at most doubles the count. -/
theorem tot_succ_le (g : ℕ → ℕ → Bool) (m : ℕ) : tot g (m + 1) ≤ 2 * tot g m := by
  unfold tot
  have h0 : ∑ k ∈ range (m + 1 + 1), ballotCount g (m + 1) k =
      ∑ k ∈ range (m + 1), ballotCount g (m + 1) (k + 1) + ballotCount g (m + 1) 0 :=
    Finset.sum_range_succ' (fun k => ballotCount g (m + 1) k) (m + 1)
  have h1 : ∑ k ∈ range (m + 1), ballotCount g (m + 1) (k + 1) ≤
      ∑ k ∈ range (m + 1), (ballotCount g m (k + 1) + ballotCount g m k) :=
    Finset.sum_le_sum fun k _ => bc_succ_le g m k
  rw [Finset.sum_add_distrib] at h1
  have h2 : ∑ k ∈ range (m + 1 + 1), ballotCount g m k =
      ∑ k ∈ range (m + 1), ballotCount g m (k + 1) + ballotCount g m 0 :=
    Finset.sum_range_succ' (fun k => ballotCount g m k) (m + 1)
  have h3 : ∑ k ∈ range (m + 1 + 1), ballotCount g m k =
      ∑ k ∈ range (m + 1), ballotCount g m k + ballotCount g m (m + 1) :=
    Finset.sum_range_succ (fun k => ballotCount g m k) (m + 1)
  have h4 : ballotCount g m (m + 1) = 0 := bc_eq_zero_of_lt g m (m + 1) (by omega)
  have h5 := bc_succ_zero_le g m
  rw [h0]
  omega

theorem tot_add_le (g : ℕ → ℕ → Bool) (m : ℕ) : ∀ s, tot g (m + s) ≤ 2 ^ s * tot g m := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have h := tot_succ_le g (m + s)
    have e : 2 ^ (s + 1) * tot g m = 2 * (2 ^ s * tot g m) := by ring
    rw [e]
    exact le_trans h (Nat.mul_le_mul_left 2 ih)

/-! ### The three gates -/

theorem V_of_pos {m k : ℕ} (h : 0 < ballotCount dyadicBarrier m k) : 2 ^ m < 2 * 3 ^ k := by
  cases m with
  | zero =>
    have h3 : 0 < 3 ^ k := by positivity
    rw [pow_zero]
    omega
  | succ m =>
    have hg := gate_of_bc_pos dyadicBarrier h
    simpa [dyadicBarrier] using hg

theorem G_of_pos {m k : ℕ} (h : 0 < ballotCount gateG m k) : 2 ^ m ≤ 3 ^ k := by
  cases m with
  | zero =>
    have h3 : 0 < 3 ^ k := by positivity
    rw [pow_zero]
    omega
  | succ m =>
    have hg := gate_of_bc_pos gateG h
    simpa [gateG] using hg

theorem gateG_of_le {i k : ℕ} (h : 2 ^ i ≤ 3 ^ k) : gateG i k = true := by
  simpa [gateG] using h

/-- Prepending two odd letters turns a word of the barrier gate into a noncontracting word. -/
theorem bcV_le_bcG : ∀ (m k : ℕ),
    ballotCount dyadicBarrier m k ≤ ballotCount gateG (m + 1 + 1) (k + 1 + 1) := by
  intro m
  induction m with
  | zero =>
    intro k
    cases k with
    | zero => decide
    | succ k =>
      rw [bc_zero, if_neg (by omega)]
      exact Nat.zero_le _
  | succ m ih =>
    intro k
    by_cases hpos : 0 < ballotCount dyadicBarrier (m + 1) k
    · have hV := V_of_pos hpos
      have hG : gateG (m + 1 + 1 + 1) (k + 1 + 1) = true := by
        apply gateG_of_le
        have e1 : 2 ^ (m + 1 + 1 + 1) = 4 * 2 ^ (m + 1) := by ring
        have e2 : 3 ^ (k + 1 + 1) = 9 * 3 ^ k := by ring
        rw [e1, e2]
        omega
      have hstep : ballotCount gateG (m + 1 + 1 + 1) (k + 1 + 1) =
          ballotCount gateG (m + 1 + 1) (k + 1 + 1) + ballotCount gateG (m + 1 + 1) (k + 1) := by
        rw [bc_succ_succ, if_pos hG]
      rw [hstep]
      cases k with
      | zero =>
        have h0 := bc_succ_zero_le dyadicBarrier m
        have h1 := ih 0
        exact le_trans h0 (le_trans h1 (Nat.le_add_right _ _))
      | succ j =>
        have h0 := bc_succ_le dyadicBarrier m j
        have h1 := ih (j + 1)
        have h2 := ih j
        exact le_trans h0 (Nat.add_le_add h1 h2)
    · have hz : ballotCount dyadicBarrier (m + 1) k = 0 := by omega
      rw [hz]
      exact Nat.zero_le _

theorem totV_le_totG (m : ℕ) : tot dyadicBarrier m ≤ tot gateG (m + 1 + 1) := by
  unfold tot
  have h1 : ∑ k ∈ range (m + 1), ballotCount dyadicBarrier m k ≤
      ∑ k ∈ range (m + 1), ballotCount gateG (m + 1 + 1) (k + 1 + 1) :=
    Finset.sum_le_sum fun k _ => bcV_le_bcG m k
  have h2 : ∑ k ∈ range (m + 1 + 1 + 1), ballotCount gateG (m + 1 + 1) k =
      ∑ k ∈ range (m + 1 + 1), ballotCount gateG (m + 1 + 1) (k + 1) +
        ballotCount gateG (m + 1 + 1) 0 :=
    Finset.sum_range_succ' (fun k => ballotCount gateG (m + 1 + 1) k) (m + 1 + 1)
  have h3 : ∑ k ∈ range (m + 1 + 1), ballotCount gateG (m + 1 + 1) (k + 1) =
      ∑ k ∈ range (m + 1), ballotCount gateG (m + 1 + 1) (k + 1 + 1) +
        ballotCount gateG (m + 1 + 1) (0 + 1) :=
    Finset.sum_range_succ' (fun k => ballotCount gateG (m + 1 + 1) (k + 1)) (m + 1)
  rw [h2, h3]
  exact le_trans h1 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

/-- Every word of the barrier gate gives a noncontracting word two letters longer. -/
theorem totV_le_four_totG (m : ℕ) : tot dyadicBarrier m ≤ 4 * tot gateG m := by
  have h1 := totV_le_totG m
  have h2 := tot_succ_le gateG (m + 1)
  have h3 := tot_succ_le gateG m
  omega

theorem bcG_append_one (m k : ℕ) :
    ballotCount gateG m k ≤ ballotCount gateG (m + 1) (k + 1) := by
  by_cases hpos : 0 < ballotCount gateG m k
  · have hG := G_of_pos hpos
    have hgate : gateG (m + 1) (k + 1) = true := by
      apply gateG_of_le
      have e1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have e2 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      rw [e1, e2]
      omega
    rw [bc_succ_succ, if_pos hgate]
    exact Nat.le_add_left _ _
  · have hz : ballotCount gateG m k = 0 := by omega
    rw [hz]
    exact Nat.zero_le _

theorem bcG_append (m k : ℕ) :
    ∀ r, ballotCount gateG m k ≤ ballotCount gateG (m + r) (k + r) := by
  intro r
  induction r with
  | zero => exact le_refl _
  | succ r ih => exact le_trans ih (bcG_append_one (m + r) (k + r))

theorem gateR_eq_gateG {L C i k : ℕ} (h : i ≠ L) : gateR L C i k = gateG i k := by
  have e : (2 ^ i ≤ 3 ^ k ∧ (i = L → 2 ^ (L + C) ≤ 3 ^ k)) ↔ 2 ^ i ≤ 3 ^ k :=
    ⟨fun hh => hh.1, fun hh => ⟨hh, fun e => absurd e h⟩⟩
  unfold gateR gateG
  first
    | exact decide_eq_decide.mpr e
    | simp [e]

/-- Gates that agree up to length `m` give the same counts at length `m`. -/
theorem bc_congr (g g' : ℕ → ℕ → Bool) : ∀ (m : ℕ),
    (∀ i k, 0 < i → i ≤ m → g i k = g' i k) → ∀ k, ballotCount g m k = ballotCount g' m k := by
  intro m
  induction m with
  | zero =>
    intro _ k
    rw [bc_zero, bc_zero]
  | succ m ih =>
    intro h k
    have hm := ih (fun i k hi him => h i k hi (by omega))
    cases k with
    | zero =>
      rw [bc_succ_zero, bc_succ_zero, h (m + 1) 0 (by omega) (le_refl _), hm 0]
    | succ k =>
      rw [bc_succ_succ, bc_succ_succ, h (m + 1) (k + 1) (by omega) (le_refl _), hm (k + 1), hm k]

/-- Appending `r + 1` odd letters to a noncontracting word creates the reserve. -/
theorem bcG_le_bcR (C r m k : ℕ) (hr : 2 ^ (r + 1 + C) ≤ 3 ^ (r + 1)) :
    ballotCount gateG m k ≤ ballotCount (gateR (m + r + 1) C) (m + r + 1) (k + r + 1) := by
  by_cases hpos : 0 < ballotCount gateG m k
  · have hG := G_of_pos hpos
    have h1 : 2 ^ (m + r + 1 + C) ≤ 3 ^ (k + r + 1) := by
      have e1 : 2 ^ (m + r + 1 + C) = 2 ^ m * 2 ^ (r + 1 + C) := by ring
      have e2 : 3 ^ (k + r + 1) = 3 ^ k * 3 ^ (r + 1) := by ring
      rw [e1, e2]
      exact Nat.mul_le_mul hG hr
    have h2 : 2 ^ (m + r + 1) ≤ 3 ^ (k + r + 1) :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ C)) h1
    have hgate : gateR (m + r + 1) C (m + r + 1) (k + r + 1) = true := by
      unfold gateR
      exact decide_eq_true ⟨h2, fun _ => h1⟩
    have hcongr := bc_congr (gateR (m + r + 1) C) gateG (m + r)
      (fun i k' _ him => gateR_eq_gateG (by omega)) (k + r)
    rw [bc_succ_succ, if_pos hgate, hcongr]
    exact le_trans (bcG_append m k r) (Nat.le_add_left _ _)
  · have hz : ballotCount gateG m k = 0 := by omega
    rw [hz]
    exact Nat.zero_le _

/-- Every noncontracting word of length `m` extends to a word with reserve `C` of length
`m + r + 1`, provided `r + 1` odd letters pay for `C` halvings. -/
theorem totG_le_totR (C r m : ℕ) (hr : 2 ^ (r + 1 + C) ≤ 3 ^ (r + 1)) :
    tot gateG m ≤ tot (gateR (m + r + 1) C) (m + r + 1) := by
  unfold tot
  have h1 : ∑ k ∈ range (m + 1), ballotCount gateG m k ≤
      ∑ k ∈ range (m + 1), ballotCount (gateR (m + r + 1) C) (m + r + 1) (r + 1 + k) := by
    apply Finset.sum_le_sum
    intro k _
    have h := bcG_le_bcR C r m k hr
    have e : k + r + 1 = r + 1 + k := by omega
    rw [e] at h
    exact h
  have e2 : m + r + 1 + 1 = r + 1 + (m + 1) := by omega
  rw [e2, Finset.sum_range_add (fun k => ballotCount (gateR (m + r + 1) C) (m + r + 1) k)
    (r + 1) (m + 1)]
  exact le_trans h1 (Nat.le_add_left _ _)

#print axioms tot_add_le
#print axioms totV_le_four_totG
#print axioms totG_le_totR

end CollatzConjecture.FullHorizonShare
