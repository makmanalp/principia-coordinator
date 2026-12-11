import Collatz.Community.Ledger.FullHorizonBallotBounds

/-! # Growth of the barrier word counts

`tot dyadicBarrier m` counts the parity words of length `m` all of whose nonempty prefixes
satisfy `2 ^ i < 2 * 3 ^ k`; by `FullHorizonOccupancy.dyadic_live_ballot_bound` it bounds the
number of live sources in the dyadic shell `[2 ^ m, 2 ^ (m + 1))`.

Every barrier word has the two barrier extensions `111` and `110`, hence
`totV_three : 2 * tot dyadicBarrier m ≤ tot dyadicBarrier (m + 3)`.  Consequences used when
classes of different 3-adic precision are compared: `totV_pow`, `sumV_le_six` (a geometric
bound for the sum over all shorter lengths), `totV_shift_sum` (the same along a decreasing
arithmetic progression of lengths) and `two_pow_le_totV`.  Nothing here concerns the
conjecture itself. -/

namespace CollatzConjecture.FullHorizonShare

open Finset
open CollatzConjecture.FullHorizonOccupancy

theorem barrier_true {i k : ℕ} (h : 2 ^ i < 2 * 3 ^ k) : dyadicBarrier i k = true :=
  decide_eq_true h

/-- Appending an odd letter keeps a barrier word. -/
theorem bcV_step (m k : ℕ) :
    ballotCount dyadicBarrier m k ≤ ballotCount dyadicBarrier (m + 1) (k + 1) := by
  by_cases h : 0 < ballotCount dyadicBarrier m k
  · have hV := V_of_pos h
    have hg : dyadicBarrier (m + 1) (k + 1) = true := by
      apply barrier_true
      have e1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have e2 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      rw [e1, e2]
      omega
    rw [bc_succ_succ, if_pos hg]
    exact Nat.le_add_left _ _
  · have hz : ballotCount dyadicBarrier m k = 0 := by omega
    rw [hz]
    exact Nat.zero_le _

/-- No barrier word of positive length consists of even letters only. -/
theorem bcV_succ_zero (m : ℕ) : ballotCount dyadicBarrier (m + 1) 0 = 0 := by
  have hg : ¬ dyadicBarrier (m + 1) 0 = true := by
    intro h
    unfold dyadicBarrier at h
    have h' : 2 ^ (m + 1) < 2 * 3 ^ 0 := of_decide_eq_true h
    have e1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have e0 : (3 : ℕ) ^ 0 = 1 := pow_zero 3
    have hp : 0 < 2 ^ m := by positivity
    rw [e1, e0] at h'
    omega
  rw [bc_succ_zero, if_neg hg]

theorem totV_mono (m : ℕ) : tot dyadicBarrier m ≤ tot dyadicBarrier (m + 1) := by
  unfold tot
  have h0 : ∑ k ∈ range (m + 1 + 1), ballotCount dyadicBarrier (m + 1) k =
      ∑ k ∈ range (m + 1), ballotCount dyadicBarrier (m + 1) (k + 1) +
        ballotCount dyadicBarrier (m + 1) 0 :=
    Finset.sum_range_succ' (fun k => ballotCount dyadicBarrier (m + 1) k) (m + 1)
  have h1 : ∑ k ∈ range (m + 1), ballotCount dyadicBarrier m k ≤
      ∑ k ∈ range (m + 1), ballotCount dyadicBarrier (m + 1) (k + 1) :=
    Finset.sum_le_sum fun k _ => bcV_step m k
  rw [h0]
  exact le_trans h1 (Nat.le_add_right _ _)

theorem totV_mono_le {a b : ℕ} (h : a ≤ b) : tot dyadicBarrier a ≤ tot dyadicBarrier b :=
  monotone_nat_of_le_succ (f := tot dyadicBarrier) totV_mono h

/-- The extensions `111` (from `k`) and `110` (from `k + 1`) of barrier words. -/
theorem bcV_three (m k : ℕ) :
    ballotCount dyadicBarrier m (k + 1) + ballotCount dyadicBarrier m k ≤
      ballotCount dyadicBarrier (m + 1 + 1 + 1) (k + 1 + 1 + 1) := by
  by_cases h : 0 < ballotCount dyadicBarrier m (k + 1) + ballotCount dyadicBarrier m k
  · have hpow : 2 ^ m < 2 * 3 ^ (k + 1) := by
      by_cases h1 : 0 < ballotCount dyadicBarrier m (k + 1)
      · exact V_of_pos h1
      · have h2 : 0 < ballotCount dyadicBarrier m k := by omega
        have hV := V_of_pos h2
        have e2 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        rw [e2]
        omega
    have hg : dyadicBarrier (m + 1 + 1 + 1) (k + 1 + 1 + 1) = true := by
      apply barrier_true
      have e1 : 2 ^ (m + 1 + 1 + 1) = 8 * 2 ^ m := by ring
      have e2 : 3 ^ (k + 1 + 1 + 1) = 9 * 3 ^ (k + 1) := by ring
      rw [e1, e2]
      omega
    have hrec : ballotCount dyadicBarrier (m + 1 + 1 + 1) (k + 1 + 1 + 1) =
        ballotCount dyadicBarrier (m + 1 + 1) (k + 1 + 1 + 1) +
          ballotCount dyadicBarrier (m + 1 + 1) (k + 1 + 1) :=
      (bc_succ_succ dyadicBarrier (m + 1 + 1) (k + 1 + 1)).trans (if_pos hg)
    have a1 := bcV_step m (k + 1)
    have a2 := bcV_step (m + 1) (k + 1 + 1)
    have b1 := bcV_step m k
    have b2 := bcV_step (m + 1) (k + 1)
    omega
  · have hz : ballotCount dyadicBarrier m (k + 1) + ballotCount dyadicBarrier m k = 0 := by
      omega
    rw [hz]
    exact Nat.zero_le _

theorem totV_zero : tot dyadicBarrier 0 = 1 := by
  unfold tot
  rw [Finset.sum_range_succ, Finset.sum_range_zero, bc_zero]
  simp

/-- **Growth.**  Three more letters at least double the number of barrier words. -/
theorem totV_three (m : ℕ) : 2 * tot dyadicBarrier m ≤ tot dyadicBarrier (m + 1 + 1 + 1) := by
  have key : 2 * tot dyadicBarrier m ≤
      tot dyadicBarrier (m + 1 + 1 + 1) + ballotCount dyadicBarrier m 0 := by
    unfold tot
    have h0 : ∑ k ∈ range (m + 1 + 1 + 1 + 1), ballotCount dyadicBarrier (m + 1 + 1 + 1) k =
        ∑ k ∈ range (m + 1 + 1 + 1), ballotCount dyadicBarrier (m + 1 + 1 + 1) (k + 1) +
          ballotCount dyadicBarrier (m + 1 + 1 + 1) 0 :=
      Finset.sum_range_succ' (fun k => ballotCount dyadicBarrier (m + 1 + 1 + 1) k)
        (m + 1 + 1 + 1)
    have h1 : ∑ k ∈ range (m + 1 + 1 + 1), ballotCount dyadicBarrier (m + 1 + 1 + 1) (k + 1) =
        ∑ k ∈ range (m + 1 + 1), ballotCount dyadicBarrier (m + 1 + 1 + 1) (k + 1 + 1) +
          ballotCount dyadicBarrier (m + 1 + 1 + 1) (0 + 1) :=
      Finset.sum_range_succ' (fun k => ballotCount dyadicBarrier (m + 1 + 1 + 1) (k + 1))
        (m + 1 + 1)
    have h2 : ∑ k ∈ range (m + 1 + 1), ballotCount dyadicBarrier (m + 1 + 1 + 1) (k + 1 + 1) =
        ∑ k ∈ range (m + 1), ballotCount dyadicBarrier (m + 1 + 1 + 1) (k + 1 + 1 + 1) +
          ballotCount dyadicBarrier (m + 1 + 1 + 1) (0 + 1 + 1) :=
      Finset.sum_range_succ' (fun k => ballotCount dyadicBarrier (m + 1 + 1 + 1) (k + 1 + 1))
        (m + 1)
    have h3 : ∑ k ∈ range (m + 1),
        (ballotCount dyadicBarrier m (k + 1) + ballotCount dyadicBarrier m k) ≤
        ∑ k ∈ range (m + 1), ballotCount dyadicBarrier (m + 1 + 1 + 1) (k + 1 + 1 + 1) :=
      Finset.sum_le_sum fun k _ => bcV_three m k
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ k ∈ range (m + 1 + 1), ballotCount dyadicBarrier m k =
        ∑ k ∈ range (m + 1), ballotCount dyadicBarrier m (k + 1) +
          ballotCount dyadicBarrier m 0 :=
      Finset.sum_range_succ' (fun k => ballotCount dyadicBarrier m k) (m + 1)
    have h5 : ∑ k ∈ range (m + 1 + 1), ballotCount dyadicBarrier m k =
        ∑ k ∈ range (m + 1), ballotCount dyadicBarrier m k +
          ballotCount dyadicBarrier m (m + 1) :=
      Finset.sum_range_succ (fun k => ballotCount dyadicBarrier m k) (m + 1)
    have h6 : ballotCount dyadicBarrier m (m + 1) = 0 :=
      bc_eq_zero_of_lt dyadicBarrier m (m + 1) (by omega)
    rw [h0, h1, h2]
    omega
  cases m with
  | zero =>
    show 2 * tot dyadicBarrier 0 ≤ tot dyadicBarrier 3
    have a1 : ballotCount dyadicBarrier 0 0 ≤ ballotCount dyadicBarrier 1 1 := bcV_step 0 0
    have a2 : ballotCount dyadicBarrier 1 1 ≤ ballotCount dyadicBarrier 2 2 := bcV_step 1 1
    have a3 : ballotCount dyadicBarrier 2 2 ≤ ballotCount dyadicBarrier 3 3 := bcV_step 2 2
    have b0 : ballotCount dyadicBarrier 0 0 = 1 := by
      rw [bc_zero]
      simp
    have hg : dyadicBarrier 3 2 = true := barrier_true (by norm_num)
    have b3 : ballotCount dyadicBarrier 3 2 =
        ballotCount dyadicBarrier 2 2 + ballotCount dyadicBarrier 2 1 :=
      (bc_succ_succ dyadicBarrier 2 1).trans (if_pos hg)
    have t0 := totV_zero
    have t3 : ballotCount dyadicBarrier 3 2 + ballotCount dyadicBarrier 3 3 ≤
        tot dyadicBarrier 3 := by
      unfold tot
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      omega
    omega
  | succ m' =>
    have h0 := bcV_succ_zero m'
    omega

theorem totV_pow (m : ℕ) : ∀ s, 2 ^ s * tot dyadicBarrier m ≤ tot dyadicBarrier (m + 3 * s) := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have h := totV_three (m + 3 * s)
    have e : m + 3 * (s + 1) = m + 3 * s + 1 + 1 + 1 := by ring
    have e2 : 2 ^ (s + 1) * tot dyadicBarrier m = 2 * (2 ^ s * tot dyadicBarrier m) := by ring
    rw [e, e2]
    omega

theorem two_pow_le_totV (u : ℕ) : 2 ^ u ≤ tot dyadicBarrier (3 * u) := by
  have h := totV_pow 0 u
  rw [totV_zero, Nat.mul_one, Nat.zero_add] at h
  exact h

/-- The sum over all shorter lengths is geometric. -/
theorem sumV_le (M : ℕ) : ∑ i ∈ range (M + 1), tot dyadicBarrier i ≤
    2 * (tot dyadicBarrier M + tot dyadicBarrier (M + 1) + tot dyadicBarrier (M + 1 + 1)) := by
  induction M with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero]
    omega
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h1 := totV_three M
    have h2 := totV_mono (M + 1)
    have h3 := totV_mono (M + 1 + 1)
    omega

theorem sumV_le_six (M : ℕ) :
    ∑ i ∈ range (M + 1), tot dyadicBarrier i ≤ 6 * tot dyadicBarrier (M + 1 + 1) := by
  have h := sumV_le M
  have h1 := totV_mono M
  have h2 := totV_mono (M + 1)
  omega

/-- A sequence which halves every three steps, up to an additive `2`, has a small sum. -/
theorem decay_sum (h : ℕ → ℕ) (hstep : ∀ d, 2 * h (d + 1 + 1 + 1) ≤ h d + 2) (a n : ℕ) :
    ∑ d ∈ range n, h (a + d) + 2 * (h (a + n) + h (a + n + 1) + h (a + n + 1 + 1)) ≤
      2 * (h a + h (a + 1) + h (a + 1 + 1)) + 2 * n := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e : a + (n + 1) = a + n + 1 := by omega
    rw [e]
    have hs := hstep (a + n)
    omega

theorem totV_shift_step (c d : ℕ) :
    2 * tot dyadicBarrier (c - (d + 1 + 1 + 1)) ≤ tot dyadicBarrier (c - d) + 2 := by
  by_cases hd : d + 1 + 1 + 1 ≤ c
  · have e : c - d = (c - (d + 1 + 1 + 1)) + 1 + 1 + 1 := by omega
    have h3 := totV_three (c - (d + 1 + 1 + 1))
    rw [e]
    omega
  · have e : c - (d + 1 + 1 + 1) = 0 := by omega
    rw [e, totV_zero]
    omega

/-- Barrier counts along a decreasing progression of lengths. -/
theorem totV_shift_sum (c a n : ℕ) :
    ∑ d ∈ range n, tot dyadicBarrier (c - (a + d)) ≤
      6 * tot dyadicBarrier (c - a) + 2 * n := by
  have h : ∑ d ∈ range n, tot dyadicBarrier (c - (a + d)) +
      2 * (tot dyadicBarrier (c - (a + n)) + tot dyadicBarrier (c - (a + n + 1)) +
        tot dyadicBarrier (c - (a + n + 1 + 1))) ≤
      2 * (tot dyadicBarrier (c - a) + tot dyadicBarrier (c - (a + 1)) +
        tot dyadicBarrier (c - (a + 1 + 1))) + 2 * n :=
    decay_sum (fun d => tot dyadicBarrier (c - d)) (fun d => totV_shift_step c d) a n
  have m1 : tot dyadicBarrier (c - (a + 1)) ≤ tot dyadicBarrier (c - a) :=
    totV_mono_le (by omega)
  have m2 : tot dyadicBarrier (c - (a + 1 + 1)) ≤ tot dyadicBarrier (c - a) :=
    totV_mono_le (by omega)
  omega

/-- An affine function is eventually below a power of two (used against `two_pow_le_totV`). -/
theorem linear_le_two_pow (u : ℕ) (hu : 18 ≤ u) : 288 * u + 229536 ≤ 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    have e : 2 ^ (u + 1) = 2 * 2 ^ u := by ring
    rw [e]
    omega

#print axioms totV_three
#print axioms totV_pow
#print axioms sumV_le_six
#print axioms totV_shift_sum
#print axioms two_pow_le_totV

end CollatzConjecture.FullHorizonShare
