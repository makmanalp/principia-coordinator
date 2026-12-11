import Mathlib
import Collatz.Community.Ledger.TriplingFullHorizonResidual

/-!
# Residual4 forces lower-arm survival on the upper-forced cylinder `C_2` (part lean-f3d158c82c5d)

`C_2 = {B : B % 4096 = 1370 ∧ B % 3^46 = 4420194274843909107949}` (n-8e53c4c3a2 §4).

* `affine`: `T^n (x + 2^n k) = T^n x + 3^(oc n x) k` for the shortcut map, any `n, x, k`.
* `base_run`: the 55-step word of `y₀ = 17968565295475839` has 48 odd letters and ends at
  `z₀ = 39781748473595181971540 = 9·4420194274843909107949 − 1`.
* `upper_witness` (a): for `B ∈ C_2` with `2^55 ≤ B`, the value
  `y = (2^55 (9B−1) − 94090392718365094635841) / 3^48` equals `y₀ + 2^55·(B / 3^46)`, and
  `T^55 y = 9B − 1`, `0 < y`, `196609 y ≤ B`, and
  `TriplingShortAncestorResidual.search B (B.log2+1) (9B−1) = true`.
* `forward_false_of_residual4` (b): for such `B`, `Residual4 B → forwardCheck B B = false`.
  Reason: with the upper short ancestor present, a successful lower forward check would make
  `extended (B/144)` true, hence `test4 (B/144)` true.

Not formalized here: (c), that `cofinalTest` is false for `C_2` on every row `r ≠ 0` of
`TriplingMersenneSupport.paperRequests` (row-0 isolation). As defined, `cofinalTest` ranges over
`List.range d` with `d` of order `4096·3^46 / gcd`, which a kernel evaluation cannot enumerate.
It needs a per-ray CRT representative instead.
-/

namespace CollatzConjecture.C2LowerArm
open Function

/-- Odd letters among the first `n` shortcut steps from `x`. -/
def oc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (if x % 2 = 1 then 1 else 0) + oc n (shortcutStep x)

theorem step_shift (x n k : ℕ) :
    shortcutStep (x + 2 ^ (n + 1) * k) =
      shortcutStep x + 2 ^ n * (if x % 2 = 1 then 3 * k else k) := by
  have e : 2 ^ (n + 1) * k = 2 * (2 ^ n * k) := by ring
  rw [e]
  split_ifs with hx
  · have e3 : 2 ^ n * (3 * k) = 3 * (2 ^ n * k) := by ring
    rw [e3]
    generalize 2 ^ n * k = m
    have h1 : ¬ Even (x + 2 * m) := by rw [Nat.even_iff]; omega
    have h2 : ¬ Even x := by rw [Nat.even_iff]; omega
    unfold shortcutStep
    rw [if_neg h1, if_neg h2]
    omega
  · generalize 2 ^ n * k = m
    have h1 : Even (x + 2 * m) := by rw [Nat.even_iff]; omega
    have h2 : Even x := by rw [Nat.even_iff]; omega
    unfold shortcutStep
    rw [if_pos h1, if_pos h2]
    omega

theorem affine (n : ℕ) : ∀ x k : ℕ,
    shortcutStep^[n] (x + 2 ^ n * k) = shortcutStep^[n] x + 3 ^ (oc n x) * k := by
  induction n with
  | zero => intro x k; simp [oc]
  | succ n ih =>
    intro x k
    rw [iterate_succ_apply, iterate_succ_apply, step_shift, ih]
    simp only [oc]
    split_ifs
    · rw [pow_add]; ring
    · simp

theorem base_run :
    shortcutStep^[55] 17968565295475839 = 39781748473595181971540 ∧
      oc 55 17968565295475839 = 48 := by
  constructor <;> decide +kernel

/-- (a) The explicit upper short ancestor on `C_2`. -/
theorem upper_witness (B : ℕ) (_h2 : B % 4096 = 1370) (h3 : B % 3 ^ 46 = 4420194274843909107949)
    (hB : 2 ^ 55 ≤ B) :
    (2 ^ 55 * (9 * B - 1) - 94090392718365094635841) / 3 ^ 48 = 17968565295475839 + 2 ^ 55 * (B / 3 ^ 46) ∧
    shortcutStep^[55] ((2 ^ 55 * (9 * B - 1) - 94090392718365094635841) / 3 ^ 48) = 9 * B - 1 ∧
    0 < (2 ^ 55 * (9 * B - 1) - 94090392718365094635841) / 3 ^ 48 ∧
    196609 * ((2 ^ 55 * (9 * B - 1) - 94090392718365094635841) / 3 ^ 48) ≤ B ∧
    TriplingShortAncestorResidual.search B (B.log2 + 1) (9 * B - 1) = true := by
  have clock : 55 ≤ B.log2 + 1 := by
    have := (Nat.le_log2 (Nat.pos_of_ne_zero (fun h => by simp [h] at hB)).ne').mpr hB
    omega
  have hq := Nat.div_add_mod B (3 ^ 46)
  rw [h3] at hq
  generalize B / 3 ^ 46 = q at hq ⊢
  subst hq
  have p46 : (3 : ℕ) ^ 46 = 8862938119652501095929 := by norm_num
  have p48 : (3 : ℕ) ^ 48 = 79766443076872509863361 := by norm_num
  have p55 : (2 : ℕ) ^ 55 = 36028797018963968 := by norm_num
  have e9 : 9 * (3 ^ 46 * q + 4420194274843909107949) - 1 =
      79766443076872509863361 * q + 39781748473595181971540 := by
    have : 9 * (3 ^ 46 * q + 4420194274843909107949) =
        (79766443076872509863361 * q + 39781748473595181971540) + 1 := by
      rw [p46]; ring
    rw [this, Nat.add_sub_cancel]
  have hy : (2 ^ 55 * (9 * (3 ^ 46 * q + 4420194274843909107949) - 1) -
      94090392718365094635841) / 3 ^ 48 = 17968565295475839 + 2 ^ 55 * q := by
    rw [e9, p48, p55]
    have : 36028797018963968 * (79766443076872509863361 * q + 39781748473595181971540) =
        79766443076872509863361 * (17968565295475839 + 36028797018963968 * q) +
          94090392718365094635841 := by ring
    rw [this, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num)]
  have orbit : shortcutStep^[55] (17968565295475839 + 2 ^ 55 * q) =
      9 * (3 ^ 46 * q + 4420194274843909107949) - 1 := by
    rw [affine, base_run.1, base_run.2, e9, p48]
    ring
  have pos : 0 < 17968565295475839 + 2 ^ 55 * q := Nat.add_pos_left (by norm_num) _
  have price : 196609 * (17968565295475839 + 2 ^ 55 * q) ≤
      3 ^ 46 * q + 4420194274843909107949 := by
    rw [p46, p55]
    have h1 : 196609 * 17968565295475839 ≤ 4420194274843909107949 := by norm_num
    have h2 : 196609 * 36028797018963968 * q ≤ 8862938119652501095929 * q :=
      Nat.mul_le_mul_right q (by norm_num)
    calc 196609 * (17968565295475839 + 36028797018963968 * q)
        = 196609 * 17968565295475839 + 196609 * 36028797018963968 * q := by ring
      _ ≤ 4420194274843909107949 + 8862938119652501095929 * q := Nat.add_le_add h1 h2
      _ = 8862938119652501095929 * q + 4420194274843909107949 := by ring
  refine ⟨hy, ?_, ?_, ?_, ?_⟩
  · rw [hy]; exact orbit
  · rw [hy]; exact pos
  · rw [hy]; exact price
  · exact (TriplingShortAncestorResidual.search_iff _ _ _).mpr
      ⟨_, 55, pos, price, clock, orbit⟩

/-- `C_2` lies in the profile `B ≡ 10 (mod 144)`. -/
theorem c2_profile (B : ℕ) (h2 : B % 4096 = 1370)
    (h3 : B % 3 ^ 46 = 4420194274843909107949) : 10 + 144 * (B / 144) = B := by
  have h9 : B % 9 = 1 := by
    have e : (3 : ℕ) ^ 46 = 9 * 984770902183611232881 := by norm_num
    rw [e] at h3
    have := Nat.mod_mul_right_mod B 9 984770902183611232881
    rw [h3] at this
    have hr : (4420194274843909107949 : ℕ) % 9 = 1 := by norm_num
    rw [hr] at this
    exact this.symm
  clear h3
  omega

/-- (b) On `C_2`, membership in `Residual4` forces the lower forward check to fail. -/
theorem forward_false_of_residual4 (B : ℕ) (h2 : B % 4096 = 1370)
    (h3 : B % 3 ^ 46 = 4420194274843909107949) (hB : 2 ^ 55 ≤ B)
    (hr4 : TriplingFullHorizonResidual.Residual4 B) :
    ResistantTwoBlockNative.forwardCheck B B = false := by
  have sa : TriplingShortAncestorResidual.shortAncestor B (9 * B - 1) = true := by
    rw [← TriplingShortAncestorResidual.reverse_search_eq]
    exact (upper_witness B h2 h3 hB).2.2.2.2
  have keq := c2_profile B h2 h3
  cases hf : ResistantTwoBlockNative.forwardCheck B B with
  | false => rfl
  | true =>
    exfalso
    have ext : TriplingShortAncestorResidual.extended (B / 144) = true := by
      have h : TriplingShortAncestorResidual.extended (B / 144) =
          (TriplingExactWordDecision.improved (B / 144) ||
            (ResistantTwoBlockNative.forwardCheck (10 + 144 * (B / 144)) (10 + 144 * (B / 144)) &&
              TriplingShortAncestorResidual.shortAncestor (10 + 144 * (B / 144))
                (9 * (10 + 144 * (B / 144)) - 1))) := rfl
      rw [h, keq, hf, sa, Bool.and_self, Bool.or_true]
    have t4 : TriplingFullHorizonResidual.test4 (B / 144) = true := by
      have h : TriplingFullHorizonResidual.test4 (B / 144) =
          ((TriplingShortAncestorResidual.extended (B / 144) ||
            TriplingSymmetricResidual.pairSearch (B / 144)) ||
            TriplingFullHorizonResidual.fullPair (B / 144)) := rfl
      rw [h, ext, Bool.true_or, Bool.true_or]
    have h4 : TriplingFullHorizonResidual.test4 (B / 144) = false := hr4
    rw [t4] at h4
    exact absurd h4 (by decide)

#print axioms upper_witness
#print axioms forward_false_of_residual4

end CollatzConjecture.C2LowerArm
