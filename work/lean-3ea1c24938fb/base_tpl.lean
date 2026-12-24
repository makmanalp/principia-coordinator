import Mathlib

/-!
# Two-level cycles, `12000 K Λ ≥ 1` on `[10^2000, 10^10499]`: definitions

Definitions for the certificate `TwoLevelKLambda5.klam` (part lean-3ea1c24938fb; constants from
n-f852573eba). Same method as @svenullrich's `TwoLevelKLambda4`, at precision `10^21200`:
floored series for `log 2` (@@N2@@ terms) and `log 3 - log 2` (@@N3@@ terms), split into chunks
(`serFrom`), and a Stern–Brocot walk for `log₂ 3` with coverage checks, split into chunks that end
in a named state (`walkTo`). The series chunks and soundness are in `TwoLevelKLambda5Logs`, the walk
chunks in `TwoLevelKLambda5Walk*`.
-/

namespace CollatzConjecture.TwoLevelKLambda5

open Finset

/-- The precision `10^21200`. -/
@[irreducible] def P : ℕ := 10 ^ 21200

/-- `serFrom b a n = ∑_{a ≤ i < a + n} ⌊10^21200 / ((i+1) b^(i+1))⌋`. -/
def serFrom (b a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => serFrom b a n + P / ((n + a + 1) * b ^ (n + a + 1))

theorem serFrom_add (b a m : ℕ) : ∀ n : ℕ,
    serFrom b a (m + n) = serFrom b a m + serFrom b (m + a) n
  | 0 => rfl
  | n + 1 => by
    have e1 : serFrom b a (m + n + 1) =
        serFrom b a (m + n) + P / ((m + n + a + 1) * b ^ (m + n + a + 1)) := rfl
    have e2 : serFrom b (m + a) (n + 1) =
        serFrom b (m + a) n + P / ((n + (m + a) + 1) * b ^ (n + (m + a) + 1)) := rfl
    have e3 : n + (m + a) + 1 = m + n + a + 1 := by omega
    rw [← Nat.add_assoc, e1, e2, serFrom_add b a m n, e3, Nat.add_assoc]

theorem ser_bounds (b : ℕ) (hb : 0 < b) (n : ℕ) :
    (serFrom b 0 n : ℝ) ≤ P * ∑ i ∈ range n, (1 / (b : ℝ)) ^ (i + 1) / (i + 1) ∧
    P * ∑ i ∈ range n, (1 / (b : ℝ)) ^ (i + 1) / (i + 1) ≤ serFrom b 0 n + n := by
  induction n with
  | zero => simp [serFrom]
  | succ i ih =>
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hm : 0 < (i + 1) * b ^ (i + 1) := by positivity
    have hmr : (0 : ℝ) < (((i + 1) * b ^ (i + 1) : ℕ) : ℝ) := by exact_mod_cast hm
    have ht : (1 / (b : ℝ)) ^ (i + 1) / ((i : ℝ) + 1) =
        1 / (((i + 1) * b ^ (i + 1) : ℕ) : ℝ) := by
      rw [div_pow, one_pow, div_div]; push_cast; ring
    have h1 : ((P / ((i + 1) * b ^ (i + 1)) : ℕ) : ℝ) ≤
        (P : ℝ) * (1 / (((i + 1) * b ^ (i + 1) : ℕ) : ℝ)) := by
      rw [mul_one_div]; exact Nat.cast_div_le
    have h2 : (P : ℝ) * (1 / (((i + 1) * b ^ (i + 1) : ℕ) : ℝ)) ≤
        ((P / ((i + 1) * b ^ (i + 1)) : ℕ) : ℝ) + 1 := by
      rw [mul_one_div, div_le_iff₀ hmr]
      have h3 := Nat.lt_div_mul_add (a := P) hm
      have h4 : (P : ℝ) < ((P / ((i + 1) * b ^ (i + 1)) : ℕ) : ℝ) *
          (((i + 1) * b ^ (i + 1) : ℕ) : ℝ) + (((i + 1) * b ^ (i + 1) : ℕ) : ℝ) := by
        exact_mod_cast h3
      linarith
    have e : serFrom b 0 (i + 1) = serFrom b 0 i + P / ((i + 1) * b ^ (i + 1)) := rfl
    rw [sum_range_succ, mul_add, ht, e, Nat.cast_add, Nat.cast_succ]
    constructor <;> linarith [ih.1, ih.2]

/-- `serFrom 2 0 @@N2@@`, checked by the kernel in `TwoLevelKLambda5Logs` (`ser2`). -/
@[irreducible] def A : ℕ := @@A@@

/-- `serFrom 3 0 @@N3@@`, checked by the kernel in `TwoLevelKLambda5Logs` (`ser3`). -/
@[irreducible] def B : ℕ := @@B@@

@[irreducible] def L2lo : ℕ := A - 1
@[irreducible] def L2hi : ℕ := A + @@N2P1@@
@[irreducible] def L3lo : ℕ := A + B - 2
@[irreducible] def L3hi : ℕ := A + B + @@N23P2@@

@[irreducible] def LO : ℕ := 10 ^ 2000

@[irreducible] def H : ℕ := 10 ^ 10499

/-- The Stern–Brocot walk with coverage checks (fuel, bracket `p/q < β < r/s`, first uncovered
denominator `cur`), stopping with success when `H < cur` or when the fuel runs out exactly at the
target state `(tp, tq, tr, ts, tc)`. -/
def walkTo (tp tq tr ts tc : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, p, q, r, s, cur =>
    decide (H < cur) || (p == tp && q == tq && r == tr && s == ts && cur == tc)
  | f + 1, p, q, r, s, cur =>
    if H < cur then true else
      (decide (q + s ≤ cur) ||
        decide (s * P ≤ 12000 * max cur LO * max cur LO * (r * L2lo - s * L3hi))) &&
      (if (p + r) * L2hi < (q + s) * L3lo then
        walkTo tp tq tr ts tc f (p + r) (q + s) r s (max cur (q + s))
       else if (q + s) * L3hi < (p + r) * L2lo then
        walkTo tp tq tr ts tc f p q (p + r) (q + s) (max cur (q + s))
       else false)

end CollatzConjecture.TwoLevelKLambda5
