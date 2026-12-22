import Collatz.Community.Ledger.ReturnIncidenceSize
import Collatz.Community.Ledger.ArcLossTwoCopies

/-!
# Cycle heights (5), (6) and the assembled inequality (8) of n-2c042a003c

Lines (5)-(8) of @anton's return-incidence note n-2c042a003c, following the step table of the
audit n-4247f72fd8. Builds on `ReturnIncidence.cycle_dvd_prod_G` (line (2)),
`ReturnIncidenceSize.size_bound` (lines (3), (4), corrected form) and `ArcLoss.arc_loss`
(line (6b), by johnelliotchaffee).

Setting: `shortcutStep` cycle `T^S x = x`, `x > 0`, `S > 0`, `K = (word x S).count true`,
`δ = 1 - 3^K / 2^S`, `γ = gam = log₂ 3`.

Results.
* Lap product. `Xr x t = T^t x` (real), `g x t = (3 X_t + 1)/(3 X_t)` on odd steps and `1` on
  even steps, `P x n = ∏_{t<n} g x t`. `tele`: `2^n X_n = 3^(J n) X_0 P(n)`; `lap`:
  `3^K P(S) = 2^S`.
* **(5)** `five`: if the state period is exactly `S` (`hprim`) and the block `B ≠ []` is read
  `d ≥ 2` times in a row from time `p` (`d s_B ≤ S`), then `2^((d-1) s_B) < Xmax` and
  `3^((d-1) k_B) < Xmax`, for any `Xmax` bounding all states. Uses `block_diff`:
  `2^s (T^s n - T^s n') = 3^k (n - n')` when the same block is read from `n` and `n'`.
* **(6)** `six`: for any `t₁ ≤ S` and any block `W` with two disjoint cyclic occurrences in the
  cyclic word (`TwoCopies`), `log₂ T^{t₁} x ≤ log₂ x + S - K - L(W)`, with
  `L(W) = min((γ-1) k_W, s_W - k_W)` (`Lc`). The arc is `[0, t₁)` from the start `x`; with `x` the
  cycle minimum and `t₁` the time of the maximum this is line (6) of the note.
* `delta_le`: if `x` is the cycle minimum, `δ ≤ K / (3x)`.
* `linear`: if moreover `x ≥ 7`, then `2^S ≤ (22/7)^K` and `K - S/2 > S/10`.
* `Fc_eq`: `F(W) = H(W) + L(W)`.
* **(8)** `eight`: the assembled inequality `S/10 < 3 log₂ S + 2 log₂ (1/δ)`.

Hypotheses of `eight` that are still explicit (not yet derived from the chain in Lean):
* `hocc`: the last step's block `B` occurs as `B^d` (consecutively, `d s_B ≤ S`) when `d ≥ 2`;
* `hW`: for the block map `u₁` just before the last step, `W = u₁ true` has two disjoint cyclic
  occurrences (`TwoCopies`) and `H(W) ≤ S/2`;
* `hmin`, `h7`: the start `x` is the cycle minimum and `x ≥ 7`;
* `hprim`: the state period is exactly `S`.
No Matveev bound is used: the theorem ends at the inequality in `S` and `δ`.
-/

namespace CollatzConjecture
namespace ReturnIncidenceHeights

open Finset ReturnIncidence ReturnIncidenceSize

/-! ## Cycle basics -/

theorem it_succ (f : ℕ → ℕ) (n x : ℕ) : f^[n + 1] x = f^[n] (f x) :=
  Function.iterate_succ_apply f n x

theorem it_succ' (f : ℕ → ℕ) (n x : ℕ) : f^[n + 1] x = f (f^[n] x) :=
  Function.iterate_succ_apply' f n x

theorem J_succ (e : ℕ → Bool) (n : ℕ) : J e (n + 1) = J e n + if e n then 1 else 0 := rfl

theorem J_le (e : ℕ → Bool) : ∀ n, J e n ≤ n
  | 0 => le_rfl
  | n + 1 => by
    have := J_le e n
    rw [J_succ]
    split <;> omega

theorem step_zero : shortcutStep 0 = 0 := by
  have h := two_mul_step 0
  rw [if_neg (by decide)] at h
  omega

theorem cyc_mul {x S : ℕ} (hcyc : shortcutStep^[S] x = x) : ∀ n, shortcutStep^[S * n] x = x
  | 0 => by rw [Nat.mul_zero, Function.iterate_zero_apply]
  | n + 1 => by rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, cyc_mul hcyc n]

theorem back {x S : ℕ} (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) (t : ℕ) :
    shortcutStep^[S * t - t] (shortcutStep^[t] x) = x := by
  have hle : t ≤ S * t := Nat.le_mul_of_pos_left t hS
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, cyc_mul hcyc]

theorem iter_pos {x S : ℕ} (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) (t : ℕ) :
    0 < shortcutStep^[t] x := by
  by_contra h
  have h0 : shortcutStep^[t] x = 0 := by omega
  have := back hS hcyc t
  rw [h0, Function.iterate_fixed step_zero] at this
  omega

theorem prim_shift {x S : ℕ} (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    (hprim : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x) {t s : ℕ} (hs0 : 0 < s)
    (hsS : s < S) : shortcutStep^[t + s] x ≠ shortcutStep^[t] x := by
  intro h
  have h1 := congrArg (shortcutStep^[S * t - t]) h
  rw [back hS hcyc t] at h1
  have hle : t ≤ S * t := Nat.le_mul_of_pos_left t hS
  have e : S * t - t + (t + s) = s + S * t := by
    generalize S * t = M at hle ⊢
    omega
  rw [← Function.iterate_add_apply, e, Function.iterate_add_apply, cyc_mul hcyc] at h1
  exact hprim s hs0 hsS h1

/-! ## Line (5) -/

/-- The block `U` is read from the state `n`: the parities of `n, T n, …` spell `U`. -/
def ReadsAt (n : ℕ) (U : List Bool) : Prop :=
  ∀ j (h : j < U.length), bit n j = U.get ⟨j, h⟩

theorem bit_iter (x q j : ℕ) : bit (shortcutStep^[q] x) j = bit x (j + q) := by
  unfold bit
  rw [Function.iterate_add_apply]

theorem bit_step (n j : ℕ) : bit (shortcutStep n) j = bit n (j + 1) := by
  unfold bit
  rw [it_succ]

/-- Two states reading the same block: `2^s (T^s n - T^s n') = 3^k (n - n')`. -/
theorem block_diff : ∀ (U : List Bool) (n n' : ℕ), ReadsAt n U → ReadsAt n' U →
    (2 : ℤ) ^ U.length * ((shortcutStep^[U.length] n : ℤ) - (shortcutStep^[U.length] n' : ℤ)) =
      3 ^ (U.count true) * ((n : ℤ) - (n' : ℤ))
  | [], n, n', _, _ => by simp
  | b :: U, n, n', h, h' => by
    have hb : bit n 0 = b := h 0 (by simp)
    have hb' : bit n' 0 = b := h' 0 (by simp)
    have hr : ReadsAt (shortcutStep n) U := fun j hj => by
      rw [bit_step]
      exact h (j + 1) (by simp only [List.length_cons]; omega)
    have hr' : ReadsAt (shortcutStep n') U := fun j hj => by
      rw [bit_step]
      exact h' (j + 1) (by simp only [List.length_cons]; omega)
    have ih := block_diff U _ _ hr hr'
    have s1 := two_mul_step n
    have s1' := two_mul_step n'
    have hlen : (b :: U).length = U.length + 1 := rfl
    rw [hlen, it_succ, it_succ]
    cases b with
    | true =>
      have hn : n % 2 = 1 := of_decide_eq_true hb
      have hn' : n' % 2 = 1 := of_decide_eq_true hb'
      rw [if_pos hn] at s1
      rw [if_pos hn'] at s1'
      have e1 : (2 : ℤ) * (shortcutStep n : ℤ) = 3 * n + 1 := by exact_mod_cast s1
      have e2 : (2 : ℤ) * (shortcutStep n' : ℤ) = 3 * n' + 1 := by exact_mod_cast s1'
      have hc : (true :: U).count true = U.count true + 1 := by simp
      rw [hc, pow_succ, pow_succ]
      linear_combination 2 * ih + (3 : ℤ) ^ U.count true * (e1 - e2)
    | false =>
      have hn : ¬ n % 2 = 1 := of_decide_eq_false hb
      have hn' : ¬ n' % 2 = 1 := of_decide_eq_false hb'
      rw [if_neg hn] at s1
      rw [if_neg hn'] at s1'
      have e1 : (2 : ℤ) * (shortcutStep n : ℤ) = n := by exact_mod_cast s1
      have e2 : (2 : ℤ) * (shortcutStep n' : ℤ) = n' := by exact_mod_cast s1'
      have hc : (false :: U).count true = U.count true := by simp
      rw [hc, pow_succ]
      linear_combination 2 * ih + (3 : ℤ) ^ U.count true * (e1 - e2)

theorem coprime_pows (E F : ℕ) : IsCoprime ((2 : ℤ) ^ E) ((3 : ℤ) ^ F) :=
  IsCoprime.pow (⟨-1, 1, by norm_num⟩ : IsCoprime (2 : ℤ) 3)

/-- **Line (5)** of n-2c042a003c. On a cycle whose state period is exactly `S`, if the block
`B ≠ []` is read `d ≥ 2` times in a row starting at time `p` (with `d s_B ≤ S`), then
`2^((d-1) s_B) < Xmax` and `3^((d-1) k_B) < Xmax` for every bound `Xmax` of the states. -/
theorem five {x S : ℕ} (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    (hprim : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    {Xmax : ℕ} (hmax : ∀ t, shortcutStep^[t] x ≤ Xmax)
    (B : List Bool) (hB : B ≠ []) (d p : ℕ) (hd : 2 ≤ d) (hfit : d * B.length ≤ S)
    (hocc : ∀ i < d, ReadsAt (shortcutStep^[p + i * B.length] x) B) :
    2 ^ ((d - 1) * B.length) < Xmax ∧ 3 ^ ((d - 1) * B.count true) < Xmax := by
  have hs0 : 0 < B.length := List.length_pos_iff.mpr hB
  have hsS : B.length < S := by
    have : 2 * B.length ≤ d * B.length := Nat.mul_le_mul_right _ hd
    omega
  let Z : ℕ → ℤ := fun i => (shortcutStep^[p + i * B.length] x : ℤ)
  have hZnext : ∀ i, shortcutStep^[B.length] (shortcutStep^[p + i * B.length] x) =
      shortcutStep^[p + (i + 1) * B.length] x := by
    intro i
    rw [← Function.iterate_add_apply, show B.length + (p + i * B.length) =
      p + (i + 1) * B.length by ring]
  have hdiff : ∀ i, i + 1 < d → (2 : ℤ) ^ B.length * (Z (i + 1 + 1) - Z (i + 1)) =
      3 ^ B.count true * (Z (i + 1) - Z i) := by
    intro i hi
    have h := block_diff B _ _ (hocc (i + 1) hi) (hocc i (by omega))
    rw [hZnext, hZnext] at h
    exact h
  have hiter : ∀ j, j < d → (2 : ℤ) ^ (j * B.length) * (Z (j + 1) - Z j) =
      3 ^ (j * B.count true) * (Z 1 - Z 0) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hdiff j hj
      have h2 := ih (by omega)
      rw [show (j + 1) * B.length = j * B.length + B.length by ring,
        show (j + 1) * B.count true = j * B.count true + B.count true by ring, pow_add, pow_add]
      calc (2 : ℤ) ^ (j * B.length) * 2 ^ B.length * (Z (j + 1 + 1) - Z (j + 1))
          = 2 ^ (j * B.length) * (2 ^ B.length * (Z (j + 1 + 1) - Z (j + 1))) := by ring
        _ = 2 ^ (j * B.length) * (3 ^ B.count true * (Z (j + 1) - Z j)) := by rw [h1]
        _ = 3 ^ B.count true * (2 ^ (j * B.length) * (Z (j + 1) - Z j)) := by ring
        _ = 3 ^ B.count true * (3 ^ (j * B.count true) * (Z 1 - Z 0)) := by rw [h2]
        _ = 3 ^ (j * B.count true) * 3 ^ B.count true * (Z 1 - Z 0) := by ring
  have hkey := hiter (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at hkey
  have ha : Z 1 - Z 0 ≠ 0 := by
    intro h0
    have e1 : Z 1 = Z 0 := by linarith
    have e : (shortcutStep^[p + 1 * B.length] x : ℤ) = (shortcutStep^[p + 0 * B.length] x : ℤ) :=
      e1
    rw [one_mul, zero_mul, add_zero] at e
    exact prim_shift hS hcyc hprim hs0 hsS (by exact_mod_cast e)
  have hb : Z d - Z (d - 1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hkey
    exact ha ((mul_eq_zero.mp hkey.symm).resolve_left (by positivity))
  have hbound : ∀ i j, |Z i - Z j| < (Xmax : ℤ) := by
    intro i j
    show |(shortcutStep^[p + i * B.length] x : ℤ) - (shortcutStep^[p + j * B.length] x : ℤ)| <
      (Xmax : ℤ)
    have h1 : (1 : ℤ) ≤ (shortcutStep^[p + i * B.length] x : ℤ) := by
      have := iter_pos hx hS hcyc (p + i * B.length); exact_mod_cast this
    have h2 : (1 : ℤ) ≤ (shortcutStep^[p + j * B.length] x : ℤ) := by
      have := iter_pos hx hS hcyc (p + j * B.length); exact_mod_cast this
    have h3 : (shortcutStep^[p + i * B.length] x : ℤ) ≤ Xmax := by
      exact_mod_cast hmax (p + i * B.length)
    have h4 : (shortcutStep^[p + j * B.length] x : ℤ) ≤ Xmax := by
      exact_mod_cast hmax (p + j * B.length)
    rw [abs_lt]; constructor <;> linarith
  constructor
  · have hdvd : (2 : ℤ) ^ ((d - 1) * B.length) ∣ (Z 1 - Z 0) * 3 ^ ((d - 1) * B.count true) :=
      ⟨Z d - Z (d - 1), by rw [mul_comm (Z 1 - Z 0), ← hkey]⟩
    have h2 : (2 : ℤ) ^ ((d - 1) * B.length) ∣ Z 1 - Z 0 := by
      have hc := coprime_pows ((d - 1) * B.length) ((d - 1) * B.count true)
      first
        | exact hc.dvd_of_dvd_mul_right hdvd
        | exact hc.dvd_of_dvd_mul_left hdvd
    have h3 : (2 : ℤ) ^ ((d - 1) * B.length) ≤ |Z 1 - Z 0| :=
      Int.le_of_dvd (abs_pos.mpr ha) ((dvd_abs _ _).mpr h2)
    have h4 := hbound 1 0
    have : (2 : ℤ) ^ ((d - 1) * B.length) < Xmax := lt_of_le_of_lt h3 h4
    exact_mod_cast this
  · have hdvd : (3 : ℤ) ^ ((d - 1) * B.count true) ∣
        (Z d - Z (d - 1)) * 2 ^ ((d - 1) * B.length) :=
      ⟨Z 1 - Z 0, by rw [mul_comm (Z d - Z (d - 1)), hkey]⟩
    have h2 : (3 : ℤ) ^ ((d - 1) * B.count true) ∣ Z d - Z (d - 1) := by
      have hc := (coprime_pows ((d - 1) * B.length) ((d - 1) * B.count true)).symm
      first
        | exact hc.dvd_of_dvd_mul_right hdvd
        | exact hc.dvd_of_dvd_mul_left hdvd
    have h3 : (3 : ℤ) ^ ((d - 1) * B.count true) ≤ |Z d - Z (d - 1)| :=
      Int.le_of_dvd (abs_pos.mpr hb) ((dvd_abs _ _).mpr h2)
    have h4 := hbound d (d - 1)
    have : (3 : ℤ) ^ ((d - 1) * B.count true) < Xmax := lt_of_le_of_lt h3 h4
    exact_mod_cast this

/-! ## The lap product -/

/-- The state `T^t x` as a real number. -/
noncomputable def Xr (x t : ℕ) : ℝ := (shortcutStep^[t] x : ℝ)

/-- The correction factor of step `t`: `(3 X_t + 1)/(3 X_t)` if odd, `1` if even. -/
noncomputable def g (x t : ℕ) : ℝ := if bit x t then (3 * Xr x t + 1) / (3 * Xr x t) else 1

/-- The product of the correction factors before time `n`. -/
noncomputable def P (x n : ℕ) : ℝ := ∏ j ∈ range n, g x j

theorem P_succ (x n : ℕ) : P x (n + 1) = P x n * g x n := by
  unfold P; rw [prod_range_succ]

theorem P_zero (x : ℕ) : P x 0 = 1 := by
  unfold P; rw [prod_range_zero]

theorem step_real {x t : ℕ} (hpos : 0 < shortcutStep^[t] x) :
    2 * Xr x (t + 1) = (if bit x t then (3 : ℝ) else 1) * Xr x t * g x t := by
  have h := two_mul_step (shortcutStep^[t] x)
  have hX : (0 : ℝ) < Xr x t := by unfold Xr; exact_mod_cast hpos
  have hX' : Xr x t ≠ 0 := hX.ne'
  unfold g
  rw [show Xr x (t + 1) = (shortcutStep (shortcutStep^[t] x) : ℝ) by
    unfold Xr; rw [it_succ']]
  by_cases hb : bit x t = true
  · have hodd : shortcutStep^[t] x % 2 = 1 := by simpa [bit] using hb
    rw [if_pos hodd] at h
    simp only [if_pos hb]
    have e : (2 : ℝ) * (shortcutStep (shortcutStep^[t] x) : ℝ) = 3 * Xr x t + 1 := by
      unfold Xr; exact_mod_cast h
    rw [e]
    field_simp
  · have hev : ¬ shortcutStep^[t] x % 2 = 1 := by simpa [bit] using hb
    rw [if_neg hev] at h
    simp only [if_neg hb]
    have e : (2 : ℝ) * (shortcutStep (shortcutStep^[t] x) : ℝ) = Xr x t := by
      unfold Xr; exact_mod_cast h
    rw [e]; ring

theorem tele {x S : ℕ} (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) :
    ∀ n, (2 : ℝ) ^ n * Xr x n = 3 ^ (J (bit x) n) * Xr x 0 * P x n
  | 0 => by
    show (2 : ℝ) ^ 0 * Xr x 0 = 3 ^ 0 * Xr x 0 * P x 0
    rw [P_zero]; ring
  | n + 1 => by
    have ih := tele hx hS hcyc n
    have hs := step_real (iter_pos hx hS hcyc n)
    rw [J_succ, P_succ, pow_succ, pow_add]
    by_cases hb : bit x n = true
    · rw [if_pos hb] at hs ⊢
      calc (2 : ℝ) ^ n * 2 * Xr x (n + 1) = 2 ^ n * (2 * Xr x (n + 1)) := by ring
        _ = 2 ^ n * (3 * Xr x n * g x n) := by rw [hs]
        _ = 3 * g x n * (2 ^ n * Xr x n) := by ring
        _ = 3 * g x n * (3 ^ (J (bit x) n) * Xr x 0 * P x n) := by rw [ih]
        _ = _ := by ring
    · rw [if_neg hb] at hs ⊢
      calc (2 : ℝ) ^ n * 2 * Xr x (n + 1) = 2 ^ n * (2 * Xr x (n + 1)) := by ring
        _ = 2 ^ n * (1 * Xr x n * g x n) := by rw [hs]
        _ = g x n * (2 ^ n * Xr x n) := by ring
        _ = g x n * (3 ^ (J (bit x) n) * Xr x 0 * P x n) := by rw [ih]
        _ = _ := by ring

theorem J_bit_S (x S : ℕ) : J (bit x) S = (word x S).count true := J_S x S

/-- The lap identity `3^K P(S) = 2^S`. -/
theorem lap {x S : ℕ} (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) :
    (3 : ℝ) ^ ((word x S).count true) * P x S = 2 ^ S := by
  have h := tele hx hS hcyc S
  have hXS : Xr x S = Xr x 0 := by
    show (shortcutStep^[S] x : ℝ) = (shortcutStep^[0] x : ℝ)
    rw [hcyc, Function.iterate_zero_apply]
  have hX0 : (0 : ℝ) < Xr x 0 := by unfold Xr; exact_mod_cast hx
  rw [hXS, J_bit_S] at h
  have h2 : ((3 : ℝ) ^ ((word x S).count true) * P x S - 2 ^ S) * Xr x 0 = 0 := by linarith
  have h3 := (mul_eq_zero.mp h2).resolve_right hX0.ne'
  linarith

theorem g_ge_one {x S : ℕ} (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) (t : ℕ) :
    1 ≤ g x t := by
  unfold g
  split
  · have hX : (0 : ℝ) < Xr x t := by unfold Xr; exact_mod_cast iter_pos hx hS hcyc t
    rw [le_div_iff₀ (by linarith)]; linarith
  · exact le_rfl

theorem P_ge_one {x S : ℕ} (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) :
    ∀ n, 1 ≤ P x n
  | 0 => by rw [P_zero]
  | n + 1 => by
    rw [P_succ]
    have := P_ge_one hx hS hcyc n
    have := g_ge_one hx hS hcyc n
    nlinarith

theorem P_mono {x S : ℕ} (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) (n : ℕ) :
    ∀ m, P x n ≤ P x (n + m)
  | 0 => le_rfl
  | m + 1 => by
    rw [← add_assoc, P_succ]
    have h1 := P_mono hx hS hcyc n m
    have h2 := P_ge_one hx hS hcyc (n + m)
    have h3 := g_ge_one hx hS hcyc (n + m)
    nlinarith

/-- With `x` the cycle minimum, each correction factor is at most `(3x+1)/(3x)`. -/
theorem P_le_pow {x S : ℕ} (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) :
    ∀ n, P x n ≤ ((3 * (x : ℝ) + 1) / (3 * x)) ^ (J (bit x) n)
  | 0 => by
    show P x 0 ≤ ((3 * (x : ℝ) + 1) / (3 * x)) ^ 0
    rw [P_zero, pow_zero]
  | n + 1 => by
    have ih := P_le_pow hx hS hcyc hmin n
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have hg := g_ge_one hx hS hcyc n
    have hP := P_ge_one hx hS hcyc n
    rw [P_succ, J_succ, pow_add]
    unfold g at hg ⊢
    by_cases hb : bit x n = true
    · simp only [if_pos hb] at hg ⊢
      rw [pow_one]
      have hX : (x : ℝ) ≤ Xr x n := by unfold Xr; exact_mod_cast hmin n
      have hgc : (3 * Xr x n + 1) / (3 * Xr x n) ≤ (3 * (x : ℝ) + 1) / (3 * x) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      exact mul_le_mul ih hgc (by linarith) (by positivity)
    · simp only [if_neg hb] at hg ⊢
      rw [pow_zero, mul_one, mul_one]
      exact ih

/-! ## The gap `δ` and the linear bound -/

/-- `δ ≤ K / (3m)` with `m = x` the cycle minimum (n-2c042a003c, before (8)). -/
theorem delta_le {x S : ℕ} (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) :
    1 - (3 : ℝ) ^ ((word x S).count true) / 2 ^ S ≤ ((word x S).count true : ℝ) / (3 * x) := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hl := lap hx hS hcyc
  have hPc := P_le_pow hx hS hcyc hmin S
  rw [J_bit_S] at hPc
  have hP1 := P_ge_one hx hS hcyc S
  generalize (word x S).count true = K at hl hPc ⊢
  have hPne : P x S ≠ 0 := by linarith
  have ha1 : 1 / (3 * (x : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hcinv : (3 * (x : ℝ) + 1) / (3 * x) * (1 - 1 / (3 * x + 1)) = 1 := by
    have h1 : (3 * (x : ℝ)) ≠ 0 := by positivity
    have h2 : (3 * (x : ℝ) + 1) ≠ 0 := by positivity
    rw [one_sub_div h2, add_sub_cancel_right, div_mul_div_comm, mul_comm (3 * (x : ℝ) + 1),
      div_self (mul_ne_zero h1 h2)]
  have hB : 1 + (K : ℝ) * (-(1 / (3 * (x : ℝ) + 1))) ≤ (1 + -(1 / (3 * (x : ℝ) + 1))) ^ K :=
    one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / (3 * (x : ℝ) + 1) by positivity]) K
  rw [← sub_eq_add_neg] at hB
  have hq : (3 : ℝ) ^ K / 2 ^ S = 1 / P x S := by
    rw [← hl, div_mul_eq_div_div, div_self (pow_ne_zero K (by norm_num : (3 : ℝ) ≠ 0))]
  have hge : (1 - 1 / (3 * (x : ℝ) + 1)) ^ K ≤ 1 / P x S := by
    rw [le_div_iff₀ (by linarith)]
    calc (1 - 1 / (3 * (x : ℝ) + 1)) ^ K * P x S
        ≤ (1 - 1 / (3 * (x : ℝ) + 1)) ^ K * ((3 * (x : ℝ) + 1) / (3 * x)) ^ K :=
          mul_le_mul_of_nonneg_left hPc (pow_nonneg (by linarith) _)
      _ = 1 := by rw [← mul_pow, mul_comm, hcinv, one_pow]
  have h1 : 1 - (3 : ℝ) ^ K / 2 ^ S ≤ K * (1 / (3 * (x : ℝ) + 1)) := by
    rw [hq]; linarith
  have h2 : (K : ℝ) * (1 / (3 * (x : ℝ) + 1)) ≤ K / (3 * x) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
  linarith

/-- With `x ≥ 7` the cycle minimum: `2^S ≤ (22/7)^K`, hence `K - S/2 > S/10`. -/
theorem linear {x S : ℕ} (hx7 : 7 ≤ x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) :
    (2 : ℝ) ^ S ≤ (22 / 7) ^ ((word x S).count true) ∧
      (S : ℝ) / 10 < ((word x S).count true : ℝ) - S / 2 := by
  have hx : 0 < x := by omega
  have hKpos : 0 < (word x S).count true := cycle_K_pos hx hS hcyc
  have hx' : (7 : ℝ) ≤ x := by exact_mod_cast hx7
  have hl := lap hx hS hcyc
  have hPc := P_le_pow hx hS hcyc hmin S
  rw [J_bit_S] at hPc
  generalize (word x S).count true = K at hKpos hl hPc ⊢
  have hc : (3 * (x : ℝ) + 1) / (3 * x) ≤ 22 / 21 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hc0 : 0 ≤ (3 * (x : ℝ) + 1) / (3 * x) := by positivity
  have h1 : (2 : ℝ) ^ S ≤ (22 / 7) ^ K := by
    rw [← hl]
    calc (3 : ℝ) ^ K * P x S ≤ 3 ^ K * (22 / 21) ^ K :=
          mul_le_mul_of_nonneg_left (hPc.trans (pow_le_pow_left₀ hc0 hc K)) (by positivity)
      _ = (22 / 7) ^ K := by rw [← mul_pow]; norm_num
  refine ⟨h1, ?_⟩
  have h2 : (2 : ℝ) ^ (3 * S) < 2 ^ (5 * K) := by
    calc (2 : ℝ) ^ (3 * S) = ((2 : ℝ) ^ S) ^ 3 := pow_mul' 2 3 S
      _ ≤ ((22 / 7 : ℝ) ^ K) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
      _ = ((22 / 7 : ℝ) ^ 3) ^ K := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ < (32 : ℝ) ^ K := pow_lt_pow_left₀ (by norm_num) (by norm_num) hKpos.ne'
      _ = 2 ^ (5 * K) := by rw [pow_mul]; norm_num
  have h3 : 3 * S < 5 * K := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h2
  have h4 : (3 : ℝ) * S < 5 * K := by exact_mod_cast h3
  linarith

/-! ## Line (6) -/

theorem card_get_eq_count (b : Bool) : ∀ W : List Bool,
    (univ.filter fun j : Fin W.length => W.get j = b).card = W.count b
  | [] => by simp
  | c :: W => by
    have h := card_get_eq_count b W
    rw [Finset.card_filter] at h ⊢
    have e : ∀ j : Fin W.length, (c :: W).get j.succ = W.get j := fun j => rfl
    have e0 : (c :: W).get (0 : Fin (W.length + 1)) = c := rfl
    change (∑ j : Fin (W.length + 1), if (c :: W).get j = b then 1 else 0) = (c :: W).count b
    rw [Fin.sum_univ_succ, e0]
    simp only [e]
    rw [h, List.count_cons]
    cases c <;> cases b <;> simp <;> omega

theorem card_fin_eq_range (S : ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (univ.filter fun y : Fin S => q y.val).card = ((range S).filter q).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun y => if q y then 1 else 0) S

theorem sum_lt_true (e : ℕ → Bool) (l : ℕ) : ∀ N,
    ((range N).filter fun y => y < l ∧ e y = true).card = J e (min N l)
  | 0 => by rw [range_zero, filter_empty, card_empty, Nat.zero_min]; rfl
  | N + 1 => by
    rw [Finset.range_add_one, filter_insert]
    have ih := sum_lt_true e l N
    by_cases hN : N < l
    · rw [min_eq_left (by omega : N + 1 ≤ l), J_succ]
      rw [min_eq_left (by omega : N ≤ l)] at ih
      by_cases he : e N = true
      · have hz : (if e N = true then 1 else 0 : ℕ) = 1 := if_pos he
        rw [if_pos ⟨hN, he⟩, card_insert_of_notMem (by simp), ih, hz]
      · have hz : (if e N = true then 1 else 0 : ℕ) = 0 := if_neg he
        rw [if_neg (by tauto), ih, hz]
        omega
    · rw [min_eq_right (by omega : l ≤ N + 1)]
      rw [min_eq_right (by omega : l ≤ N)] at ih
      rw [if_neg (by tauto), ih]

theorem sum_lt_false (e : ℕ → Bool) (l : ℕ) : ∀ N,
    ((range N).filter fun y => y < l ∧ e y = false).card = min N l - J e (min N l)
  | 0 => by rw [range_zero, filter_empty, card_empty, Nat.zero_min, Nat.zero_sub]
  | N + 1 => by
    rw [Finset.range_add_one, filter_insert]
    have ih := sum_lt_false e l N
    have hJ := J_le e (min N l)
    by_cases hN : N < l
    · rw [min_eq_left (by omega : N + 1 ≤ l), J_succ]
      rw [min_eq_left (by omega : N ≤ l)] at ih hJ
      by_cases he : e N = false
      · have hz : (if e N = true then 1 else 0 : ℕ) = 0 := if_neg (by simp [he])
        rw [if_pos ⟨hN, he⟩, card_insert_of_notMem (by simp), ih, hz]
        omega
      · have he' : e N = true := by simpa using he
        have hz : (if e N = true then 1 else 0 : ℕ) = 1 := if_pos he'
        rw [if_neg (by tauto), ih, hz]
        omega
    · rw [min_eq_right (by omega : l ≤ N + 1)]
      rw [min_eq_right (by omega : l ≤ N)] at ih
      rw [if_neg (by tauto), ih]

theorem sum_ge_true (e : ℕ → Bool) (l : ℕ) : ∀ N,
    ((range N).filter fun y => ¬ y < l ∧ e y = true).card = J e N - J e (min N l)
  | 0 => by rw [range_zero, filter_empty, card_empty, Nat.zero_min, Nat.sub_self]
  | N + 1 => by
    rw [Finset.range_add_one, filter_insert]
    have ih := sum_ge_true e l N
    have hm : J e (min N l) ≤ J e N := by
      have := J_mono e (min N l) (N - min N l)
      rwa [show min N l + (N - min N l) = N by omega] at this
    by_cases hN : N < l
    · rw [min_eq_left (by omega : N + 1 ≤ l), J_succ]
      rw [min_eq_left (by omega : N ≤ l)] at ih hm
      rw [if_neg (by tauto), ih]
      omega
    · rw [min_eq_right (by omega : l ≤ N + 1), J_succ]
      rw [min_eq_right (by omega : l ≤ N)] at ih hm
      by_cases he : e N = true
      · have hz : (if e N = true then 1 else 0 : ℕ) = 1 := if_pos he
        rw [if_pos ⟨hN, he⟩, card_insert_of_notMem (by simp), ih, hz]
        omega
      · have hz : (if e N = true then 1 else 0 : ℕ) = 0 := if_neg he
        rw [if_neg (by tauto), ih, hz]
        omega

/-- `L(W) = min((γ-1) k_W, s_W - k_W)`. -/
noncomputable def Lc (W : List Bool) : ℝ :=
  min ((gam - 1) * (W.count true : ℝ)) ((W.length : ℝ) - (W.count true : ℝ))

/-- `W` has two disjoint cyclic occurrences in the cyclic word of the cycle through `x`. -/
def TwoCopies (x S : ℕ) (W : List Bool) : Prop :=
  ∃ a1 a2 : ℕ, (∀ j (h : j < W.length), bit x ((a1 + j) % S) = W.get ⟨j, h⟩) ∧
    (∀ j (h : j < W.length), bit x ((a2 + j) % S) = W.get ⟨j, h⟩) ∧
    (∀ i < W.length, ∀ i' < W.length, (a1 + i) % S ≠ (a2 + i') % S)

theorem count_false_eq (W : List Bool) : W.count false = W.length - W.count true := by
  have := cnt_add W; omega

/-- **Line (6)** of n-2c042a003c: along the arc `[0, t₁)` from the start `x`,
`log₂ T^{t₁} x ≤ log₂ x + S - K - L(W)` for every block `W` with two disjoint cyclic
occurrences. (With `x` the minimum and `t₁` the time of the maximum this is line (6).) -/
theorem six {x S : ℕ} (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    {t1 : ℕ} (ht1 : t1 ≤ S) (W : List Bool) (hW : TwoCopies x S W) :
    Real.logb 2 (shortcutStep^[t1] x : ℝ) ≤
      Real.logb 2 (x : ℝ) + S - ((word x S).count true : ℝ) - Lc W := by
  obtain ⟨a1, a2, occ1, occ2, disj⟩ := hW
  have hjt : J (bit x) t1 ≤ t1 := J_le _ _
  have hjK : J (bit x) t1 ≤ (word x S).count true := by
    rw [← J_bit_S]
    have := J_mono (bit x) t1 (S - t1)
    rwa [show t1 + (S - t1) = S by omega] at this
  -- the multiplicative estimate
  have hX0 : (0 : ℝ) < Xr x 0 := by unfold Xr; exact_mod_cast hx
  have hX1 : (0 : ℝ) < Xr x t1 := by unfold Xr; exact_mod_cast iter_pos hx hS hcyc t1
  have ht := tele hx hS hcyc t1
  have hl := lap hx hS hcyc
  have hPm : P x t1 ≤ P x S := by
    have := P_mono hx hS hcyc t1 (S - t1)
    rwa [show t1 + (S - t1) = S by omega] at this
  have hmul : Xr x t1 * 2 ^ t1 * 3 ^ ((word x S).count true) ≤
      Xr x 0 * 2 ^ S * 3 ^ (J (bit x) t1) := by
    calc Xr x t1 * 2 ^ t1 * 3 ^ ((word x S).count true)
        = 3 ^ ((word x S).count true) * (2 ^ t1 * Xr x t1) := by ring
      _ = 3 ^ ((word x S).count true) * (3 ^ (J (bit x) t1) * Xr x 0 * P x t1) := by rw [ht]
      _ ≤ 3 ^ ((word x S).count true) * (3 ^ (J (bit x) t1) * Xr x 0 * P x S) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hPm (mul_nonneg (by positivity) hX0.le)
      _ = Xr x 0 * (3 ^ ((word x S).count true) * P x S) * 3 ^ (J (bit x) t1) := by ring
      _ = Xr x 0 * 2 ^ S * 3 ^ (J (bit x) t1) := by rw [hl]
  have p1 : Xr x t1 ≠ 0 := hX1.ne'
  have p2 : (2 : ℝ) ^ t1 ≠ 0 := by positivity
  have p3 : (3 : ℝ) ^ ((word x S).count true) ≠ 0 := by positivity
  have q1 : Xr x 0 ≠ 0 := hX0.ne'
  have q2 : (2 : ℝ) ^ S ≠ 0 := by positivity
  have q3 : (3 : ℝ) ^ (J (bit x) t1) ≠ 0 := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (mul_pos (mul_pos hX1 (by positivity)) (by positivity)) hmul
  rw [Real.logb_mul (mul_ne_zero p1 p2) p3, Real.logb_mul p1 p2,
    Real.logb_mul (mul_ne_zero q1 q2) q3, Real.logb_mul q1 q2,
    Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)] at hlog
  have hg3 : Real.logb 2 3 = gam := rfl
  rw [hg3] at hlog
  -- the arc loss
  have hal := ArcLoss.arc_loss hS (fun y : Fin S => bit x y) (sub_nonneg.mpr gam_gt_one.le) W
    a1 a2 occ1 occ2 disj 0 t1 ht1
  beta_reduce at hal
  have hin : ∀ y : Fin S, ArcLoss.inI S 0 t1 y ↔ (y : ℕ) < t1 := by
    intro y
    show ((y : ℕ) + (S - 0 % S)) % S < t1 ↔ (y : ℕ) < t1
    rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt y.2]
  have c1 : ((univ.filter fun y : Fin S => ArcLoss.inI S 0 t1 y ∧ bit x y = false).card) =
      t1 - J (bit x) t1 := by
    have : (univ.filter fun y : Fin S => ArcLoss.inI S 0 t1 y ∧ bit x y = false) =
        (univ.filter fun y : Fin S => (y : ℕ) < t1 ∧ bit x y = false) :=
      Finset.filter_congr (fun y _ => by rw [hin y])
    rw [this]
    exact (card_fin_eq_range S (fun y => y < t1 ∧ bit x y = false)).trans
      (by rw [sum_lt_false, min_eq_right ht1])
  have c2 : ((univ.filter fun y : Fin S => ¬ ArcLoss.inI S 0 t1 y ∧ bit x y = true).card) =
      (word x S).count true - J (bit x) t1 := by
    have : (univ.filter fun y : Fin S => ¬ ArcLoss.inI S 0 t1 y ∧ bit x y = true) =
        (univ.filter fun y : Fin S => ¬ (y : ℕ) < t1 ∧ bit x y = true) :=
      Finset.filter_congr (fun y _ => by rw [hin y])
    rw [this]
    exact (card_fin_eq_range S (fun y => ¬ y < t1 ∧ bit x y = true)).trans
      (by rw [sum_ge_true, min_eq_right ht1, J_bit_S])
  rw [c1, c2, card_get_eq_count, card_get_eq_count, count_false_eq] at hal
  have hWle : W.count true ≤ W.length := by have := cnt_add W; omega
  rw [Nat.cast_sub hjt, Nat.cast_sub hjK, Nat.cast_sub hWle] at hal
  have hLc : Lc W ≤ ((t1 : ℝ) - J (bit x) t1) +
      (gam - 1) * (((word x S).count true : ℝ) - J (bit x) t1) := by
    unfold Lc
    exact hal
  have hXt : Xr x t1 = (shortcutStep^[t1] x : ℝ) := rfl
  have hX0' : Xr x 0 = (x : ℝ) := rfl
  rw [hXt, hX0'] at hlog
  linarith

/-! ## Assembly -/

theorem Fc_eq (W : List Bool) : Fc W = Hc W + Lc W := by
  unfold Fc Hc Lc
  have h1 := gam_gt_one
  have h2 : (0 : ℝ) ≤ W.count true := Nat.cast_nonneg _
  by_cases h : (W.length : ℝ) ≤ gam * (W.count true : ℝ)
  · rw [max_eq_right h, min_eq_right (by linarith)]; ring
  · have h' := lt_of_not_ge h
    rw [max_eq_left h'.le, min_eq_left (by linarith)]

/-- **Line (8)** of n-2c042a003c, assembled from (2) `cycle_dvd_prod_G`, (3)-(4) `size_bound`,
(5) `five`, (6) `six`, `delta_le` and `linear`. Hypotheses still explicit: `hocc` (the last
step's block occurs as `B^d`), `hW` (two disjoint copies of `W = u₁ true` and `H(W) ≤ S/2`),
`hmin`/`h7` (start at the minimum, minimum `≥ 7`), `hprim` (state period exactly `S`). -/
theorem eight {x S : ℕ} (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    (hprim : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) (h7 : 7 ≤ x)
    {t1 : ℕ} (ht1 : t1 < S) (hmax : ∀ t, shortcutStep^[t] x ≤ shortcutStep^[t1] x)
    {pre : List (List Bool × ℕ)} {B : List Bool} {d : ℕ} {fin : List Bool}
    {uf : Bool → List Bool}
    (hch : RChain (word x S) single (pre ++ [(B, d)]) fin uf) (hsing : ∃ ℓ, fin.count ℓ = 1)
    (hocc : 2 ≤ d → B ≠ [] ∧ d * B.length ≤ S ∧
      ∃ p, ∀ i < d, ReadsAt (shortcutStep^[p + i * B.length] x) B)
    (hW : ∀ c₁ u₁, RChain (word x S) single pre c₁ u₁ → RChain c₁ u₁ [(B, d)] fin uf →
      TwoCopies x S (u₁ true) ∧ Hc (u₁ true) ≤ (S : ℝ) / 2) :
    (S : ℝ) / 10 < 3 * Real.logb 2 S +
      2 * Real.logb 2 (1 / (1 - (3 : ℝ) ^ ((word x S).count true) / 2 ^ S)) := by
  have hx : 0 < x := by omega
  have hwlen : (word x S).length = S := by simp [word]
  have hc : word x S ≠ [] := by
    intro h; rw [h] at hwlen; simp at hwlen; omega
  obtain ⟨c₁, u₁, h1, h2, -, -, hsize, -⟩ := size_bound hc hch
  rw [hwlen] at hsize
  obtain ⟨hTwo, hHW⟩ := hW c₁ u₁ h1 h2
  have hdvd := cycle_dvd_prod_G hx hS hcyc (rchain_chain hch) hsing
  have hdpos := rchain_dpos hch
  have hd1 : 1 ≤ d := hdpos (B, d) (by simp)
  have hGpos := prodG_pos _ hdpos
  have hl := lap hx hS hcyc
  have hP1 := P_ge_one hx hS hcyc S
  have hXmax1 : (1 : ℝ) ≤ (shortcutStep^[t1] x : ℝ) := by
    have := iter_pos hx hS hcyc t1; exact_mod_cast this
  have hg3 : Real.logb 2 3 = gam := rfl
  -- (5): (d-1) H(B) ≤ log₂ Xmax
  have h5 : ((d : ℝ) - 1) * Hc B ≤ Real.logb 2 (shortcutStep^[t1] x : ℝ) := by
    by_cases hd2 : 2 ≤ d
    · obtain ⟨hB, hfit, p, hp⟩ := hocc hd2
      obtain ⟨f1, f2⟩ := five hx hS hcyc hprim hmax B hB d p hd2 hfit hp
      have e1 : ((d : ℝ) - 1) * (B.length : ℝ) ≤ Real.logb 2 (shortcutStep^[t1] x : ℝ) := by
        have hc2 : (2 : ℝ) ^ ((d - 1) * B.length) ≤ (shortcutStep^[t1] x : ℝ) := by
          exact_mod_cast f1.le
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hc2
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
        push_cast [Nat.cast_sub hd1] at this
        linarith
      have e2 : ((d : ℝ) - 1) * (gam * (B.count true : ℝ)) ≤
          Real.logb 2 (shortcutStep^[t1] x : ℝ) := by
        have hc3 : (3 : ℝ) ^ ((d - 1) * B.count true) ≤ (shortcutStep^[t1] x : ℝ) := by
          exact_mod_cast f2.le
        have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hc3
        rw [Real.logb_pow, hg3] at this
        push_cast [Nat.cast_sub hd1] at this
        linarith
      have hd0 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        linarith
      unfold Hc
      rw [mul_max_of_nonneg _ _ hd0]
      exact max_le e1 e2
    · have hd : d = 1 := by omega
      rw [hd]
      simp only [Nat.cast_one, sub_self, zero_mul]
      exact Real.logb_nonneg (by norm_num) hXmax1
  -- (6)
  have h6 := six hx hS hcyc ht1.le (u₁ true) hTwo
  have hF := Fc_eq (u₁ true)
  have hdl := delta_le hx hS hcyc hmin
  have hKpos := cycle_K_pos hx hS hcyc
  have hKS : (word x S).count true ≤ S := by rw [← J_bit_S]; exact J_le _ _
  have hlin := (linear h7 hS hcyc hmin).2
  generalize (word x S).count true = K at hdvd hl hdl hKpos hKS hlin h6 ⊢
  -- (2): D ≤ ∏ G
  have h32 : (3 : ℝ) ^ K ≤ 2 ^ S := by
    rw [← hl]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) K]
  have hne : (3 : ℤ) ^ K ≠ 2 ^ S := by
    intro h
    have h2 : (2 : ℤ) ∣ 3 ^ K := by
      rw [h]; exact dvd_pow_self 2 hS.ne'
    have : (2 : ℤ) ∣ 3 := Int.prime_two.dvd_of_dvd_pow h2
    omega
  have hDpos : (0 : ℤ) < 2 ^ S - 3 ^ K := by
    have : (3 : ℤ) ^ K ≤ 2 ^ S := by exact_mod_cast h32
    exact sub_pos.mpr (lt_of_le_of_ne this hne)
  have hDle : (2 : ℤ) ^ S - 3 ^ K ≤ (((pre ++ [(B, d)]).map fun g => G g.1 g.2).prod : ℕ) :=
    Int.le_of_dvd (by exact_mod_cast hGpos) hdvd
  have hDleR : (2 : ℝ) ^ S - 3 ^ K ≤ (((pre ++ [(B, d)]).map fun g => G g.1 g.2).prod : ℕ) := by
    have h := (Int.cast_le (R := ℝ)).mpr hDle
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] at h
    exact h
  have hDposR : (0 : ℝ) < 2 ^ S - 3 ^ K := by exact_mod_cast hDpos
  have hlogD : Real.logb 2 ((2 : ℝ) ^ S - 3 ^ K) ≤
      Fc (u₁ true) - gam + ((d : ℝ) - 1) * Hc B + 2 * Real.logb 2 (S : ℝ) :=
    (Real.logb_le_logb_of_le (by norm_num) hDposR hDleR).trans hsize
  -- log₂ D = S + log₂ δ
  set δ := 1 - (3 : ℝ) ^ K / 2 ^ S with hδ
  have h2S : (0 : ℝ) < 2 ^ S := by positivity
  have hDδ : (2 : ℝ) ^ S - 3 ^ K = 2 ^ S * δ := by
    rw [hδ, mul_sub, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ h2S.ne']
  have hδpos : 0 < δ := by
    have h0 := hDposR
    rw [hDδ] at h0
    by_contra hn
    have hn' : δ ≤ 0 := le_of_not_gt hn
    nlinarith
  rw [hDδ, Real.logb_mul h2S.ne' hδpos.ne', Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    at hlogD
  -- δ ≤ K/(3x) gives log₂ x ≤ log₂ K - γ - log₂ δ
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have h3δ : (0 : ℝ) < 3 * δ := by linarith
  have hxle : (x : ℝ) ≤ K / (3 * δ) := by
    rw [le_div_iff₀ h3δ]
    rw [le_div_iff₀ (by linarith)] at hdl
    linarith
  have hlogx : Real.logb 2 (x : ℝ) ≤ Real.logb 2 (K : ℝ) - gam - Real.logb 2 δ := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hxR hxle
    rw [Real.logb_div hKR.ne' h3δ.ne', Real.logb_mul (by norm_num) hδpos.ne', hg3] at this
    linarith
  have hKS' : (K : ℝ) ≤ S := by exact_mod_cast hKS
  have hlogK : Real.logb 2 (K : ℝ) ≤ Real.logb 2 (S : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hKR hKS'
  have hinv : Real.logb 2 (1 / δ) = - Real.logb 2 δ := by
    rw [one_div, Real.logb_inv]
  rw [hinv]
  have hg := gam_gt_one
  linarith

end ReturnIncidenceHeights
end CollatzConjecture
