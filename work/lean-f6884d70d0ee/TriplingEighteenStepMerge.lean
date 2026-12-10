import Mathlib
import Collatz.Ledger.ShortcutBlockTransport

/-! # Eighteen-step merge of `2187N - 1` and `N - 1` on two classes mod `2^18`

For `T = shortcutStep` and `N % 262144 = 56383` (resp. `169375`):
`T^[18] (2187N - 1) = T^[18] (N - 1)` and `262144 * (T^[18] (N - 1) + 1) = 59049N + 393321`
(resp. `+ 417801`). Base identity of findings note n-56a33ce64c (Theorem 1, first two instances).

Proof: `T^[K] (n + 2^K k) = T^[K] n + 3^(oddCount K n) k` for all `n, k` (the affine lemma also
used in `TriplingTwoTwoFourMerge`), then kernel-decided values and odd counts at `k = 0`:
from `2187r - 1` three odd steps, from `r - 1` ten, both ending at `12701` (resp. `38153`). -/

namespace CollatzConjecture.TriplingEighteenStepMerge

/-- The number of odd steps among the first `K` steps of `shortcutStep` from `n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | K+1, n => n % 2 + oddCount K (shortcutStep n)

theorem sstep (x : ℕ) : shortcutStep x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := by
  unfold shortcutStep
  split_ifs <;> (try simp only [Nat.even_iff] at *) <;> omega

theorem step_add (n K k : ℕ) :
    shortcutStep (n + 2^(K+1) * k) = shortcutStep n + 2^K * (3^(n % 2) * k) := by
  have e1 : 2^(K+1) * k = 2 * (2^K * k) := by ring
  have e2 : 2^K * (3^(n % 2) * k) = 3^(n % 2) * (2^K * k) := by ring
  rw [e1, e2]
  clear e1 e2
  generalize 2^K * k = y
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;>
    simp only [pow_zero, pow_one, one_mul] <;> rw [sstep, sstep] <;> split_ifs <;> omega

theorem iter_add (K : ℕ) : ∀ n k : ℕ,
    shortcutStep^[K] (n + 2^K * k) = shortcutStep^[K] n + 3^(oddCount K n) * k := by
  induction K with
  | zero => intro n k; simp [oddCount]
  | succ K ih =>
    intro n k
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_add, ih]
    simp only [oddCount, pow_add]
    ring

/-- Generic form: a class `r` mod `2^18` where both sides are decided at `k = 0`. -/
theorem merge_of {r A c : ℕ} (hr : 1 ≤ r)
    (hv : shortcutStep^[18] (2187 * r - 1) = A)
    (hw : shortcutStep^[18] (r - 1) = A)
    (ho : oddCount 18 (2187 * r - 1) = 3)
    (hp : oddCount 18 (r - 1) = 10)
    (hc : 262144 * (A + 1) = 59049 * r + c)
    (N : ℕ) (h : N % 262144 = r) :
    shortcutStep^[18] (2187 * N - 1) = shortcutStep^[18] (N - 1) ∧
      262144 * (shortcutStep^[18] (N - 1) + 1) = 59049 * N + c := by
  have p18 : (2:ℕ)^18 = 262144 := by norm_num
  have p10 : (3:ℕ)^10 = 59049 := by norm_num
  have hN : N = r + 262144 * (N / 262144) := by omega
  rw [hN]
  generalize N / 262144 = k
  have e1 : 2187 * (r + 262144 * k) - 1 = (2187 * r - 1) + 2^18 * (2187 * k) := by
    rw [p18]; omega
  have e2 : r + 262144 * k - 1 = (r - 1) + 2^18 * k := by rw [p18]; omega
  rw [e1, e2, iter_add, iter_add, hv, hw, ho, hp]
  constructor
  · ring
  · rw [p10]; omega

/-- Merge on the class `N % 262144 = 56383`. -/
theorem merge_56383 (N : ℕ) (hN : N % 262144 = 56383) :
    shortcutStep^[18] (2187 * N - 1) = shortcutStep^[18] (N - 1) ∧
      262144 * (shortcutStep^[18] (N - 1) + 1) = 59049 * N + 393321 :=
  merge_of (A := 12701) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) N hN

/-- Merge on the class `N % 262144 = 169375`. -/
theorem merge_169375 (N : ℕ) (hN : N % 262144 = 169375) :
    shortcutStep^[18] (2187 * N - 1) = shortcutStep^[18] (N - 1) ∧
      262144 * (shortcutStep^[18] (N - 1) + 1) = 59049 * N + 417801 :=
  merge_of (A := 38153) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) N hN

end CollatzConjecture.TriplingEighteenStepMerge
