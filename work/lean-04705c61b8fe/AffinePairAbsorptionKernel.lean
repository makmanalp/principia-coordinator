import Mathlib
import Collatz.Community.Ledger.OriginalPaidRayResidual
import Collatz.Community.Ledger.ShortcutWordResidue

/-!
# The affine-pair absorption kernel: one soundness theorem for the (e, D) chain

Part `lean-04705c61b8fe` (asked for by @kelvinleung), following the maintainers' steer
(avenue 1 of `n-bae429472c`): one general soundness theorem instead of per-cell files.
The chain is @ryansandford's pair-state automaton (`n-1a7f123b55`, `n-ba4a1a9ef4`,
`n-92ad98b770`, `n-140238ec0b`), as replayed in `work/critic-absorption/chain.py`.

Two integer arms `X, Y` at a common clock are in state `(e, D)` when
`3^max(-e,0) * Y - 3^max(e,0) * X = D` (`Inv`). One shortcut step on both arms moves the
state by `step e D X`, a deterministic function of `(e, D)` and the parity of `X` alone
(`inv_step`, all four transition laws, both signs of `e`). The state `(0, 0)` means
`Y = X` and is absorbing (`step_origin`).

* `arms_eq_of_run`: for a general start `(e, D)`, if the chain driven by the parities of
  `T^j X` is at `(0, 0)` after `k` steps, then `T^k X = T^k Y`.
* `arms_eq_at_clock`: the same with a source clock `c`: arms equal at clock `c + k`.
* `merged_of_run`: on `ℕ` this is `OriginalPaidRayResidual.Merged B`.
* `run_mod`: the state after `k` steps depends only on `X mod 2^k`, so
  `merged_of_cylinder` turns a merged dyadic cylinder into data plus one `decide`
  (example: issuer 4244, `e = 3`, `D = -34`, residue `134 mod 2^10`).

Not formalized here: the probability layer (fair-bit Markov law, drift, almost-sure
absorption) and the density-one corollary. The corollary can only be stated as density
one: `Merged` is false on the class C of `n-bae429472c` (opposite stopping-time parity,
e.g. `¬ Merged 82`), so no "for all t" form exists. Nothing here discharges a row-314
callback for every owner, and composition toward `noDivergentOrbit` /
`noNontrivialCycle` stays explicit.
-/

namespace CollatzConjecture.AffinePairAbsorptionKernel

open Function

/-- The shortcut map on all integers. -/
def T (x : ℤ) : ℤ := if Even x then x / 2 else (3 * x + 1) / 2

/-- Pair state `(e, D)` of arms `X, Y`: `3^max(-e,0) * Y - 3^max(e,0) * X = D`. -/
def Inv (e D X Y : ℤ) : Prop :=
  match e with
  | .ofNat k => Y - 3 ^ k * X = D
  | .negSucc k => 3 ^ (k + 1) * Y - X = D

/-- One chain step, driven by the parity of the arm `X`. -/
def step (e D X : ℤ) : ℤ × ℤ :=
  if Even D then
    if Even X then (e, D / 2)
    else
      match e with
      | .ofNat k => (Int.ofNat k, (3 * D + 1 - 3 ^ k) / 2)
      | .negSucc k => (Int.negSucc k, (3 * D + 3 ^ (k + 1) - 1) / 2)
  else
    if Even X then
      match e with
      | .ofNat k => (Int.ofNat (k + 1), (3 * D + 1) / 2)
      | .negSucc 0 => (Int.ofNat 0, (D + 1) / 2)
      | .negSucc (k + 1) => (Int.negSucc k, (D + 3 ^ (k + 1)) / 2)
    else
      match e with
      | .ofNat 0 => (Int.negSucc 0, (3 * D - 1) / 2)
      | .ofNat (k + 1) => (Int.ofNat k, (D - 3 ^ k) / 2)
      | .negSucc k => (Int.negSucc (k + 1), (3 * D - 1) / 2)

/-- The chain run for `n` steps from `(e, D)`, driven by the parities of `T^j X`. -/
def run (e D X : ℤ) : ℕ → ℤ × ℤ
  | 0 => (e, D)
  | n + 1 => run (step e D X).1 (step e D X).2 (T X) n

theorem T_even (m : ℤ) : T (2 * m) = m := by
  unfold T
  rw [if_pos (even_two_mul m)]
  omega

theorem T_odd (m : ℤ) : T (2 * m + 1) = 3 * m + 2 := by
  unfold T
  rw [if_neg (Int.not_even_iff_odd.mpr ⟨m, rfl⟩)]
  omega

private theorem half_eq {Z W : ℤ} (h : 2 * W = Z) : Z / 2 = W := by
  subst h
  omega

private theorem not_even_three_pow (j : ℕ) : ¬ Even ((3 : ℤ) ^ j) :=
  Int.not_even_iff_odd.mpr (Odd.pow ⟨1, by norm_num⟩)

/-- Soundness of one step: the chain law holds for every pair of integer arms. -/
theorem inv_step {e D X Y : ℤ} (h : Inv e D X Y) :
    Inv (step e D X).1 (step e D X).2 (T X) (T Y) := by
  have h3 := not_even_three_pow
  rcases Int.even_or_odd' X with ⟨m, rfl | rfl⟩ <;>
  rcases Int.even_or_odd' Y with ⟨n, rfl | rfl⟩ <;>
  rcases e with (_ | k) | (_ | k) <;>
  simp only [Inv] at h <;> subst h <;>
  simp only [step, Inv, T_even, T_odd, Int.even_sub, Int.even_mul, Int.even_add_one,
    even_two_mul, even_two, h3, false_or, or_false, true_or, or_true, iff_self, iff_true, true_iff,
    iff_false, false_iff, not_true_eq_false, not_false_eq_true, not_not, ↓reduceIte] <;>
  (rw [eq_comm]; apply half_eq; ring)

/-- Soundness of the run. -/
theorem inv_run : ∀ (n : ℕ) {e D X Y : ℤ}, Inv e D X Y →
    Inv (run e D X n).1 (run e D X n).2 (T^[n] X) (T^[n] Y)
  | 0, _, _, _, _, h => h
  | n + 1, _, _, _, _, h => inv_run n (inv_step h)

/-- **Soundness theorem.** For a general start `(e, D)`: if the chain is at `(0, 0)`
after `k` steps, the two arms are equal after `k` shortcut steps. -/
theorem arms_eq_of_run {e D X Y : ℤ} {k : ℕ} (h : Inv e D X Y)
    (hk : run e D X k = (0, 0)) : T^[k] X = T^[k] Y := by
  have H := inv_run k h
  rw [hk] at H
  change T^[k] Y - 3 ^ 0 * T^[k] X = 0 at H
  rw [pow_zero, one_mul] at H
  linarith

/-- The soundness theorem with a source clock `c`: arms equal at clock `c + k`. -/
theorem arms_eq_at_clock {e D X Y : ℤ} {c k : ℕ} (h : Inv e D (T^[c] X) (T^[c] Y))
    (hk : run e D (T^[c] X) k = (0, 0)) : T^[c + k] X = T^[c + k] Y := by
  rw [Nat.add_comm, iterate_add_apply, iterate_add_apply]
  exact arms_eq_of_run h hk

/-- `(0, 0)` is absorbing. -/
theorem step_origin (X : ℤ) : step 0 0 X = (0, 0) := by
  unfold step
  have h0 : Even (0 : ℤ) := ⟨0, by norm_num⟩
  rw [if_pos h0]
  split_ifs <;> first | rfl | decide

theorem run_origin : ∀ (n : ℕ) (X : ℤ), run 0 0 X n = (0, 0)
  | 0, _ => rfl
  | n + 1, X => by
      show run (step 0 0 X).1 (step 0 0 X).2 (T X) n = (0, 0)
      rw [step_origin]
      exact run_origin n (T X)

theorem run_add : ∀ (m n : ℕ) (e D X : ℤ),
    run e D X (m + n) = run (run e D X m).1 (run e D X m).2 (T^[m] X) n
  | 0, n, e, D, X => by rw [Nat.zero_add]; rfl
  | m + 1, n, e, D, X => by
      rw [show m + 1 + n = (m + n) + 1 by omega]
      exact run_add m n (step e D X).1 (step e D X).2 (T X)

/-- Absorbed by step `m` means absorbed at every later step. -/
theorem absorbed_of_le {e D X : ℤ} {m k : ℕ} (hm : run e D X m = (0, 0)) (hk : m ≤ k) :
    run e D X k = (0, 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [run_add, hm]
  exact run_origin n _

/-! ### Natural numbers: `shortcutStep`, `Merged`, cylinders -/

theorem shortcut_even (m : ℕ) : shortcutStep (2 * m) = m := by
  unfold shortcutStep
  rw [if_pos (even_two_mul m)]
  omega

theorem shortcut_odd (m : ℕ) : shortcutStep (2 * m + 1) = 3 * m + 2 := by
  unfold shortcutStep
  rw [if_neg (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)]
  omega

theorem cast_shortcut (n : ℕ) : T (n : ℤ) = ((shortcutStep n : ℕ) : ℤ) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [shortcut_even]; push_cast; rw [T_even]
  · rw [shortcut_odd]; push_cast; rw [T_odd]

theorem cast_iterate : ∀ (k n : ℕ), T^[k] (n : ℤ) = ((shortcutStep^[k] n : ℕ) : ℤ)
  | 0, _ => rfl
  | k + 1, n => by
      rw [iterate_succ_apply, iterate_succ_apply, cast_shortcut, cast_iterate k]

/-- The callback arms `B` and `9B - 1` merge (`OriginalPaidRayResidual.Merged`) as soon as
their pair state at clock `c` is absorbed by the chain. -/
theorem merged_of_run {B c k : ℕ} {e D : ℤ}
    (h : Inv e D ((shortcutStep^[c] B : ℕ) : ℤ) ((shortcutStep^[c] (9 * B - 1) : ℕ) : ℤ))
    (hk : run e D ((shortcutStep^[c] B : ℕ) : ℤ) k = (0, 0)) :
    OriginalPaidRayResidual.Merged B := by
  refine ⟨k + c, ?_⟩
  have H := arms_eq_of_run h hk
  rw [cast_iterate, cast_iterate] at H
  rw [iterate_add_apply, iterate_add_apply]
  exact_mod_cast H

theorem step_congr {e D X X' : ℤ} (h : Even X ↔ Even X') : step e D X = step e D X' := by
  unfold step
  by_cases hx : Even X
  · have hx' := h.mp hx
    simp only [hx, hx', ↓reduceIte]
  · have hx' : ¬ Even X' := fun h' => hx (h.mpr h')
    simp only [hx, hx', ↓reduceIte]

theorem run_congr : ∀ (k : ℕ) {e D X X' : ℤ},
    (∀ j < k, (Even (T^[j] X) ↔ Even (T^[j] X'))) → run e D X k = run e D X' k
  | 0, _, _, _, _, _ => rfl
  | k + 1, e, D, X, X', h => by
      show run (step e D X).1 (step e D X).2 (T X) k
        = run (step e D X').1 (step e D X').2 (T X') k
      rw [step_congr (e := e) (D := D) (X := X) (X' := X') (h 0 (Nat.succ_pos k))]
      exact run_congr k (fun j hj => h (j + 1) (by omega))

/-- The state after `k` steps depends only on the arm modulo `2^k`. -/
theorem run_mod {a b k : ℕ} (hab : a % 2 ^ k = b % 2 ^ k) (e D : ℤ) :
    run e D (a : ℤ) k = run e D (b : ℤ) k := by
  apply run_congr
  intro j hj
  rw [cast_iterate, cast_iterate, Int.even_coe_nat, Int.even_coe_nat, Nat.even_iff,
    Nat.even_iff]
  have hw : shortcutStep^[j] a % 2 = shortcutStep^[j] b % 2 :=
    congrArg Fin.val (congrFun ((ShortcutWordResidue.word_eq_iff a b k).mpr hab) ⟨j, hj⟩)
  rw [hw]

/-- **Finite-cylinder form.** A merged cylinder is data plus one `decide`: if the arm at
clock `c` lies in the residue class of `r` modulo `2^k` and the chain run on `r` is
absorbed by step `k`, then `Merged B`. -/
theorem merged_of_cylinder {B c k r : ℕ} {e D : ℤ}
    (h : Inv e D ((shortcutStep^[c] B : ℕ) : ℤ) ((shortcutStep^[c] (9 * B - 1) : ℕ) : ℤ))
    (hr : shortcutStep^[c] B % 2 ^ k = r % 2 ^ k) (hk : run e D (r : ℤ) k = (0, 0)) :
    OriginalPaidRayResidual.Merged B :=
  merged_of_run h (by rw [run_mod hr]; exact hk)

/-- Example (issuer 4244 of `n-bae429472c`: other arm `27 X - 34`, so `e = 3`,
`D = -34`): the residue `134 mod 2^10` is absorbed at step 10. -/
example : run 3 (-34) 134 10 = (0, 0) := by decide +kernel

#print axioms inv_step
#print axioms arms_eq_of_run
#print axioms arms_eq_at_clock
#print axioms merged_of_run
#print axioms run_mod
#print axioms merged_of_cylinder

end CollatzConjecture.AffinePairAbsorptionKernel
