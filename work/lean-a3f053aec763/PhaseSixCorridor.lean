import Collatz.Community.Ledger.MixedPhaseSixContacts
import Collatz.Community.Ledger.TowerJumpMod3

/-!
# Phase-six adaptive corridor: strict arm separation for unbounded cofactors

Part lean-92738522d7ad, note n-d2a3fdbe11 ("Matched clocks"). `T = shortcutStep`.

For each of the 17 cells of `MixedPhaseSixContacts`, every period `t`, `a = exponent (sourceParameter i t)
= 11g + 9 + r`, put `A = 3^(a-4)` and `C = 2^r 3^(7g+6)`. The lower arm of `B = 2^a u - 12` reaches
`A u - 1` at clock `a`, and the upper arm of `9B - 1` reaches `C u - 17` at clock `a - r`
(the lifted contacts of lean-5a5bf2ebf8de). This file proves, for every cofactor `u ≡ 1 (mod 2^17)`:

* `separate`: if `17 + k ≤ h ≤ H₀ + k` with `H₀ = 4g - 2 + (r + 17) + p - q` and
  `2^k ∣ T^17 (A u - 1) + 1`, then `T^(r+h) (C u - 17) < T^h (A u - 1)`, i.e. the arms are strictly
  separated at the full horizon `a + h`;
* `no_meet`: hence the two arms agree at no synchronized clock `j ≤ h` (clock `a + j` of `B`);
* `lower_floor`: at every clock `j ≤ h` the lower arm `T^j (A u - 1)` exceeds `2^a u > B`
  (via `lower_bound`, `run_mono` and `pow_gap : 2^(a+6g-2) ≤ 3^(a-4)`);
* `corridor_exists`: in every band `2^h < u < 2^(h+1)` with `h ≥ k + 22` there is a cofactor
  `u ≡ 1 (mod 9 * 2^17)` meeting the congruence `2^k ∣ T^17 (A u - 1) + 1`.

`p` and `q` (odd counts of the 17-step lower prefix and the `(r+17)`-step upper prefix) are
per-cell constants, checked by `decide +kernel` in `corr_valid`.
-/

namespace CollatzConjecture.PhaseSixCorridor

open Function MixedPhaseSixContacts

set_option maxRecDepth 32000
set_option maxHeartbeats 3900000
set_option exponentiation.threshold 65536

/-! ## Generic one-step and iterate bounds -/

theorem step_le (n : ℕ) : 2 * (shortcutStep n + 1) ≤ 3 * (n + 1) := by
  unfold shortcutStep
  split_ifs <;> omega

theorem le_two_step (n : ℕ) : n ≤ 2 * shortcutStep n := by
  unfold shortcutStep
  split_ifs with h
  · rw [Nat.even_iff] at h; omega
  · omega

theorem iter_le (j n : ℕ) : 2 ^ j * (shortcutStep^[j] n + 1) ≤ 3 ^ j * (n + 1) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, pow_succ, pow_succ]
    calc 2 ^ j * 2 * (shortcutStep^[j] (shortcutStep n) + 1)
        = 2 * (2 ^ j * (shortcutStep^[j] (shortcutStep n) + 1)) := by ring
      _ ≤ 2 * (3 ^ j * (shortcutStep n + 1)) := Nat.mul_le_mul_left _ (ih _)
      _ = 3 ^ j * (2 * (shortcutStep n + 1)) := by ring
      _ ≤ 3 ^ j * (3 * (n + 1)) := Nat.mul_le_mul_left _ (step_le n)
      _ = 3 ^ j * 3 * (n + 1) := by ring

theorem le_iter (j n : ℕ) : n ≤ 2 ^ j * shortcutStep^[j] n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    calc n ≤ 2 * shortcutStep n := le_two_step n
      _ ≤ 2 * (2 ^ j * shortcutStep^[j] (shortcutStep n)) := Nat.mul_le_mul_left _ (ih _)
      _ = 2 ^ j * 2 * shortcutStep^[j] (shortcutStep n) := by ring

/-! ## Per-cell corridor data -/

structure Corr where
  seed : ℕ
  r : ℕ
  A0 : ℕ
  Y : ℕ
  p : ℕ
  q : ℕ

/-- `A0 = 3^(a-4) mod 2^17`, `Y = 3^(7g+6) mod 2^17` (both constant in `t`), `p` = odd steps in the
first 17 steps from `A0 - 1`, `q` = odd steps in the first `r + 17` steps from `2^r Y - 17`. -/
def corr (i : Fin 17) : Corr := ![
  ⟨3997, 1, 70913, 39841, 2, 9⟩,
  ⟨9277, 1, 8193, 673, 2, 9⟩,
  ⟨12029, 10, 92673, 55675, 3, 15⟩,
  ⟨15261, 1, 111873, 113569, 4, 7⟩,
  ⟨17500, 6, 2217, 125379, 4, 12⟩,
  ⟨20028, 8, 94633, 69387, 3, 13⟩,
  ⟨33884, 1, 2217, 64745, 4, 9⟩,
  ⟨50749, 10, 4097, 33659, 3, 15⟩,
  ⟨60444, 6, 15017, 18371, 4, 12⟩,
  ⟨76861, 1, 122881, 49825, 4, 8⟩,
  ⟨94109, 1, 5377, 105377, 3, 8⟩,
  ⟨105373, 1, 46337, 48033, 3, 8⟩,
  ⟨125799, 2, 36401, 84267, 3, 11⟩,
  ⟨140861, 10, 69633, 99195, 2, 16⟩,
  ⟨162685, 10, 50689, 105851, 3, 14⟩,
  ⟨166973, 1, 57345, 115361, 3, 9⟩,
  ⟨179069, 5, 50689, 24849, 3, 10⟩
  ] i

/-- The corridor table uses the same cells as `MixedPhaseSixContacts.cell`. -/
theorem corr_cell (i : Fin 17) : (corr i).seed = (cell i).seed ∧ (corr i).r = (cell i).remainder := by
  fin_cases i <;> decide

def Corr.Valid (c : Corr) : Prop :=
  3997 ≤ c.seed ∧
  (exponent c.seed - 9) % 11 = c.r ∧
  (3 : ℕ) ^ ((exponent c.seed - 4) % 32768) % 131072 = c.A0 ∧
  (3 : ℕ) ^ ((7 * ((exponent c.seed - 9) / 11) + 6) % 32768) % 131072 = c.Y ∧
  1 ≤ c.A0 ∧ 17 ≤ 2 ^ c.r * c.Y ∧ c.p ≤ 4 ∧ c.q ≤ 16 ∧
  shortcutSlope 17 (c.A0 - 1) = 3 ^ c.p ∧
  3 ^ c.p * (c.A0 - 1) ≤ 2 ^ 17 * shortcutStep^[17] (c.A0 - 1) ∧
  shortcutSlope (c.r + 17) (2 ^ c.r * c.Y - 17) = 3 ^ c.q ∧
  2 ^ (c.r + 17) * (shortcutStep^[c.r + 17] (2 ^ c.r * c.Y - 17) + 1) ≤
    2 * 3 ^ c.q * (2 ^ c.r * c.Y)

theorem corr_valid (i : Fin 17) : (corr i).Valid := by
  fin_cases i <;> unfold Corr.Valid <;> decide +kernel

private theorem power_mod (n : ℕ) :
    (3 : ℕ) ^ n % 131072 = 3 ^ (n % 32768) % 131072 := by
  have e : n = 32768 * (n / 32768) + n % 32768 := by omega
  conv_lhs =>
    rw [e, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod,
      show (3 : ℕ) ^ 32768 % 131072 = 1 by decide +kernel]
  simp

/-- The exponent `a` of cell `i` at period `t`. -/
def expo (i : Fin 17) (t : ℕ) : ℕ := exponent (sourceParameter i t)

/-- `g` with `a = 11 g + 9 + r`. -/
def gg (i : Fin 17) (t : ℕ) : ℕ := (expo i t - 9) / 11

/-- The exponent data of a cell at period `t`. -/
theorem cell_data (i : Fin 17) (t : ℕ) :
    3997 ≤ (corr i).seed ∧ expo i t = 11 * gg i t + 9 + (corr i).r ∧ 19694 ≤ gg i t ∧
    (3 : ℕ) ^ (expo i t - 4) % 131072 = (corr i).A0 ∧
    (3 : ℕ) ^ (7 * gg i t + 6) % 131072 = (corr i).Y := by
  obtain ⟨hs, hr, hA, hY, -⟩ := corr_valid i
  obtain ⟨es, -⟩ := corr_cell i
  have ha : expo i t = 806 + 54 * (corr i).seed + 9732096 * t := by
    unfold expo exponent sourceParameter stride; rw [← es]; ring
  have hg : gg i t = (expo i t - 9) / 11 := rfl
  have hr' : (806 + 54 * (corr i).seed - 9) % 11 = (corr i).r := hr
  have hA' : (3 : ℕ) ^ ((806 + 54 * (corr i).seed - 4) % 32768) % 131072 = (corr i).A0 := hA
  have hY' : (3 : ℕ) ^ ((7 * ((806 + 54 * (corr i).seed - 9) / 11) + 6) % 32768) % 131072 =
      (corr i).Y := hY
  have hgd : gg i t = (806 + 54 * (corr i).seed - 9) / 11 + 884736 * t := by omega
  refine ⟨hs, by omega, by omega, ?_, ?_⟩
  · rw [power_mod, show (expo i t - 4) % 32768 = (806 + 54 * (corr i).seed - 4) % 32768 by omega]
    exact hA'
  · rw [power_mod, show (7 * gg i t + 6) % 32768 =
      (7 * ((806 + 54 * (corr i).seed - 9) / 11) + 6) % 32768 by rw [hgd]; omega]
    exact hY'

/-! ## The lower prefix and the upper prefix -/

private theorem split_mod (n n0 l : ℕ) (hmod : n % 2 ^ l = n0) :
    n = n0 + 2 ^ l * (n / 2 ^ l) := by
  have := Nat.mod_add_div n (2 ^ l)
  omega

private theorem mod_of_pow (X R : ℕ) (u : ℕ) (hX : X % 131072 = R) (hu : u % 2 ^ 17 = 1) :
    (X * u) % 2 ^ 17 = R := by
  have hlt : R < 131072 := by rw [← hX]; exact Nat.mod_lt _ (by norm_num)
  have hu' : u % 131072 = 1 := by simpa using hu
  rw [show (2 : ℕ) ^ 17 = 131072 by norm_num, Nat.mul_mod, hX, hu', mul_one, Nat.mod_eq_of_lt hlt]

/-- Lower prefix: `3^p (A u - 1) ≤ 2^17 T^17 (A u - 1)` with `A = 3^(a-4)`. -/
theorem lower_prefix (i : Fin 17) (t u : ℕ) (hu : u % 2 ^ 17 = 1) :
    3 ^ (corr i).p * (3 ^ (expo i t - 4) * u - 1) ≤
      2 ^ 17 * shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) := by
  obtain ⟨-, -, -, -, hA1, -, -, -, hpS, hpB, -, -⟩ := corr_valid i
  obtain ⟨-, -, -, hAm, -⟩ := cell_data i t
  have hXm := mod_of_pow _ _ u hAm hu
  have hX : 1 ≤ 3 ^ (expo i t - 4) * u :=
    Nat.mul_pos (by positivity) (by have := Nat.mod_lt u (show 0 < 2 ^ 17 by positivity); omega)
  have hnm : (3 ^ (expo i t - 4) * u - 1) % 2 ^ 17 = (corr i).A0 - 1 := by
    rw [show (2 : ℕ) ^ 17 = 131072 by norm_num] at hXm ⊢
    generalize 3 ^ (expo i t - 4) * u = X at hXm hX ⊢
    omega
  have e := split_mod _ _ 17 hnm
  generalize (3 ^ (expo i t - 4) * u - 1) / 2 ^ 17 = Q at e
  rw [e, shortcutIterate_add_pow, hpS]
  calc 3 ^ (corr i).p * ((corr i).A0 - 1 + 2 ^ 17 * Q)
      = 3 ^ (corr i).p * ((corr i).A0 - 1) + 2 ^ 17 * (3 ^ (corr i).p * Q) := by ring
    _ ≤ 2 ^ 17 * shortcutStep^[17] ((corr i).A0 - 1) + 2 ^ 17 * (3 ^ (corr i).p * Q) := by omega
    _ = 2 ^ 17 * (shortcutStep^[17] ((corr i).A0 - 1) + 3 ^ (corr i).p * Q) := by ring

/-- Upper prefix: `2^(r+17) (T^(r+17) (C u - 17) + 1) ≤ 2 * 3^q * C u` with `C = 2^r 3^(7g+6)`. -/
theorem upper_prefix (i : Fin 17) (t u : ℕ) (hu : u % 2 ^ 17 = 1) :
    2 ^ ((corr i).r + 17) *
        (shortcutStep^[(corr i).r + 17] (2 ^ (corr i).r * 3 ^ (7 * gg i t + 6) * u - 17) + 1) ≤
      2 * 3 ^ (corr i).q * (2 ^ (corr i).r * 3 ^ (7 * gg i t + 6) * u) := by
  obtain ⟨-, -, -, -, -, h17, -, -, -, -, hqS, hqB⟩ := corr_valid i
  obtain ⟨-, -, -, -, hYm⟩ := cell_data i t
  have hWm := mod_of_pow _ _ u hYm hu
  have e := split_mod _ _ 17 hWm
  generalize (3 ^ (7 * gg i t + 6) * u) / 2 ^ 17 = Q at e
  have hCu : 2 ^ (corr i).r * 3 ^ (7 * gg i t + 6) * u =
      2 ^ (corr i).r * (corr i).Y + 2 ^ ((corr i).r + 17) * Q := by
    rw [mul_assoc, e, pow_add]; ring
  have hx : 2 ^ (corr i).r * 3 ^ (7 * gg i t + 6) * u - 17 =
      (2 ^ (corr i).r * (corr i).Y - 17) + 2 ^ ((corr i).r + 17) * Q := by
    rw [hCu]; omega
  rw [hx, shortcutIterate_add_pow, hqS, hCu]
  calc 2 ^ ((corr i).r + 17) *
        (shortcutStep^[(corr i).r + 17] (2 ^ (corr i).r * (corr i).Y - 17) + 3 ^ (corr i).q * Q + 1)
      = 2 ^ ((corr i).r + 17) *
          (shortcutStep^[(corr i).r + 17] (2 ^ (corr i).r * (corr i).Y - 17) + 1) +
        3 ^ (corr i).q * (2 ^ ((corr i).r + 17) * Q) := by ring
    _ ≤ 2 * 3 ^ (corr i).q * (2 ^ (corr i).r * (corr i).Y) +
        2 * (3 ^ (corr i).q * (2 ^ ((corr i).r + 17) * Q)) := by omega
    _ = 2 * 3 ^ (corr i).q * (2 ^ (corr i).r * (corr i).Y + 2 ^ ((corr i).r + 17) * Q) := by ring

/-! ## Strict separation of the two arms at the full horizon -/

private theorem core (E2 e1 s u A : ℕ) (hu : 1 ≤ u) (he : E2 + 1 ≤ e1) (hs : s ≤ E2)
    (hA : 3 ^ s * A = 3 ^ e1) : 2 * (3 ^ E2 * u) ≤ 3 ^ s * (A * u - 1) := by
  have h1 : 3 ^ (E2 + 1) ≤ 3 ^ e1 := Nat.pow_le_pow_right (by norm_num) he
  have h2 : 3 ^ s ≤ 3 ^ E2 := Nat.pow_le_pow_right (by norm_num) hs
  have h3 : 3 ^ (E2 + 1) * u ≤ 3 ^ e1 * u := Nat.mul_le_mul_right _ h1
  have h4 : 3 ^ E2 ≤ 3 ^ E2 * u := Nat.le_mul_of_pos_right _ hu
  rw [pow_succ] at h3
  have e : 3 ^ s * (A * u - 1) = 3 ^ e1 * u - 3 ^ s := by
    rw [Nat.mul_sub_one, ← mul_assoc, hA]
  rw [e]
  have e' : 3 ^ E2 * 3 * u = 3 * (3 ^ E2 * u) := by ring
  rw [e'] at h3
  omega

/-- **Strict separation.** For `u ≡ 1 (mod 2^17)`, `17 + k ≤ h ≤ H₀ + k` and
`2^k ∣ T^17 (A u - 1) + 1`, the upper arm `C u - 17` after `r + h` steps lies strictly below
the lower arm `A u - 1` after `h` steps (`A = 3^(a-4)`, `C = 2^r 3^(7g+6)`). -/
theorem separate (i : Fin 17) (t u h k : ℕ) (hu : u % 2 ^ 17 = 1) (hk17 : 17 + k ≤ h)
    (hH : h ≤ 4 * gg i t - 2 + ((corr i).r + 17) + (corr i).p - (corr i).q + k)
    (hcong : 2 ^ k ∣ shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) + 1) :
    shortcutStep^[(corr i).r + h] (2 ^ (corr i).r * 3 ^ (7 * gg i t + 6) * u - 17) <
      shortcutStep^[h] (3 ^ (expo i t - 4) * u - 1) := by
  obtain ⟨-, ha, hg, -, -⟩ := cell_data i t
  obtain ⟨-, -, -, -, -, -, hp4, hq16, -, -, -, -⟩ := corr_valid i
  have hu1 : 1 ≤ u := by
    have := Nat.mod_lt u (show 0 < 2 ^ 17 by positivity); omega
  have hlow := lower_prefix i t u hu
  obtain ⟨z, hz⟩ := hcong
  have hz0 : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · rw [h0, mul_zero] at hz; omega
    · exact h0
  have hrun : shortcutStep^[k] (shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1)) = 3 ^ k * z - 1 := by
    rw [show shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) = 2 ^ k * z - 1 by omega]
    exact TowerJumpMod3.odd_run_carry k z hz0
  have hLh : shortcutStep^[h] (3 ^ (expo i t - 4) * u - 1) =
      shortcutStep^[h - 17 - k] (3 ^ k * z - 1) := by
    rw [← hrun, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show h - 17 - k + k + 17 = h by omega]
  have hle := le_iter (h - 17 - k) (3 ^ k * z - 1)
  rw [hLh]
  generalize shortcutStep^[h - 17 - k] (3 ^ k * z - 1) = Lh at hle ⊢
  generalize shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) = F at hlow hz
  have h3kz : 1 ≤ 3 ^ k * z := Nat.mul_pos (by positivity) hz0
  have h1 : 3 ^ k * z ≤ 2 ^ (h - 17 - k) * Lh + 1 := by omega
  have e1 : 2 ^ (h - 17) = 2 ^ k * 2 ^ (h - 17 - k) := by
    rw [← pow_add, show k + (h - 17 - k) = h - 17 by omega]
  have e2 : 2 ^ h = 2 ^ 17 * 2 ^ (h - 17) := by
    rw [← pow_add, show 17 + (h - 17) = h by omega]
  have hpk : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h3 : 3 ^ k * F + 3 ^ k ≤ 2 ^ (h - 17) * Lh + 2 ^ k := by
    calc 3 ^ k * F + 3 ^ k = 3 ^ k * (F + 1) := by ring
      _ = 3 ^ k * (2 ^ k * z) := by rw [hz]
      _ = 2 ^ k * (3 ^ k * z) := by ring
      _ ≤ 2 ^ k * (2 ^ (h - 17 - k) * Lh + 1) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (h - 17) * Lh + 2 ^ k := by rw [e1]; ring
  have h4 : 3 ^ k * F ≤ 2 ^ (h - 17) * Lh := by omega
  have hL : 3 ^ k * (3 ^ (corr i).p * (3 ^ (expo i t - 4) * u - 1)) ≤ 2 ^ h * Lh := by
    calc 3 ^ k * (3 ^ (corr i).p * (3 ^ (expo i t - 4) * u - 1)) ≤ 3 ^ k * (2 ^ 17 * F) :=
          Nat.mul_le_mul_left _ hlow
      _ = 2 ^ 17 * (3 ^ k * F) := by ring
      _ ≤ 2 ^ 17 * (2 ^ (h - 17) * Lh) := Nat.mul_le_mul_left _ h4
      _ = 2 ^ h * Lh := by rw [e2]; ring
  have hup := upper_prefix i t u hu
  have hle2 := iter_le (h - 17)
    (shortcutStep^[(corr i).r + 17] (2 ^ (corr i).r * 3 ^ (7 * gg i t + 6) * u - 17))
  rw [← Function.iterate_add_apply, show h - 17 + ((corr i).r + 17) = (corr i).r + h by omega]
    at hle2
  generalize shortcutStep^[(corr i).r + h] (2 ^ (corr i).r * 3 ^ (7 * gg i t + 6) * u - 17) = Uh
    at hle2 ⊢
  generalize shortcutStep^[(corr i).r + 17] (2 ^ (corr i).r * 3 ^ (7 * gg i t + 6) * u - 17) = U'
    at hle2 hup
  have hU : 2 ^ ((corr i).r + h) * (Uh + 1) ≤
      3 ^ (h - 17) * (2 * 3 ^ (corr i).q * (2 ^ (corr i).r * 3 ^ (7 * gg i t + 6) * u)) := by
    calc 2 ^ ((corr i).r + h) * (Uh + 1)
        = 2 ^ ((corr i).r + 17) * (2 ^ (h - 17) * (Uh + 1)) := by
          rw [← mul_assoc, ← pow_add, show (corr i).r + 17 + (h - 17) = (corr i).r + h by omega]
      _ ≤ 2 ^ ((corr i).r + 17) * (3 ^ (h - 17) * (U' + 1)) := Nat.mul_le_mul_left _ hle2
      _ = 3 ^ (h - 17) * (2 ^ ((corr i).r + 17) * (U' + 1)) := by ring
      _ ≤ 3 ^ (h - 17) * (2 * 3 ^ (corr i).q * (2 ^ (corr i).r * 3 ^ (7 * gg i t + 6) * u)) :=
          Nat.mul_le_mul_left _ hup
  have hcore := core (h - 17 + (corr i).q + (7 * gg i t + 6)) (k + (corr i).p + (expo i t - 4))
    (k + (corr i).p) u (3 ^ (expo i t - 4)) hu1 (by omega) (by omega) (by rw [← pow_add])
  have eL : 3 ^ (h - 17) * (2 * 3 ^ (corr i).q * (2 ^ (corr i).r * 3 ^ (7 * gg i t + 6) * u)) =
      2 ^ (corr i).r * (2 * (3 ^ (h - 17 + (corr i).q + (7 * gg i t + 6)) * u)) := by
    rw [pow_add, pow_add]; ring
  have eR : 3 ^ k * (3 ^ (corr i).p * (3 ^ (expo i t - 4) * u - 1)) =
      3 ^ (k + (corr i).p) * (3 ^ (expo i t - 4) * u - 1) := by
    rw [pow_add]; ring
  have hfin : 2 ^ ((corr i).r + h) * (Uh + 1) ≤ 2 ^ ((corr i).r + h) * Lh := by
    calc 2 ^ ((corr i).r + h) * (Uh + 1)
        ≤ 3 ^ (h - 17) * (2 * 3 ^ (corr i).q * (2 ^ (corr i).r * 3 ^ (7 * gg i t + 6) * u)) := hU
      _ = 2 ^ (corr i).r * (2 * (3 ^ (h - 17 + (corr i).q + (7 * gg i t + 6)) * u)) := eL
      _ ≤ 2 ^ (corr i).r * (3 ^ (k + (corr i).p) * (3 ^ (expo i t - 4) * u - 1)) :=
          Nat.mul_le_mul_left _ hcore
      _ = 2 ^ (corr i).r * (3 ^ k * (3 ^ (corr i).p * (3 ^ (expo i t - 4) * u - 1))) := by rw [eR]
      _ ≤ 2 ^ (corr i).r * (2 ^ h * Lh) := Nat.mul_le_mul_left _ hL
      _ = 2 ^ ((corr i).r + h) * Lh := by rw [pow_add]; ring
  have := Nat.le_of_mul_le_mul_left hfin (by positivity)
  omega

/-- **No synchronized contact up to the horizon.** Under the hypotheses of `separate`, the arms
never agree at a synchronized clock: `T^(r+j) (C u - 17) ≠ T^j (A u - 1)` for every `j ≤ h`. -/
theorem no_meet (i : Fin 17) (t u h k : ℕ) (hu : u % 2 ^ 17 = 1) (hk17 : 17 + k ≤ h)
    (hH : h ≤ 4 * gg i t - 2 + ((corr i).r + 17) + (corr i).p - (corr i).q + k)
    (hcong : 2 ^ k ∣ shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) + 1) (j : ℕ) (hj : j ≤ h) :
    shortcutStep^[(corr i).r + j] (2 ^ (corr i).r * 3 ^ (7 * gg i t + 6) * u - 17) ≠
      shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1) := by
  intro heq
  have hs := separate i t u h k hu hk17 hH hcong
  rw [show (corr i).r + h = (h - j) + ((corr i).r + j) by omega, Function.iterate_add_apply, heq,
    ← Function.iterate_add_apply, show h - j + j = h by omega] at hs
  exact lt_irrefl _ hs

/-! ## The lower arm stays above `2^a u` along the whole corridor -/

/-- Lower arm after the forced odd run: `3^k 3^p (A u - 1) ≤ 2^j T^j (A u - 1)` for `j ≥ 17 + k`. -/
theorem lower_bound (i : Fin 17) (t u j k : ℕ) (hu : u % 2 ^ 17 = 1) (hk17 : 17 + k ≤ j)
    (hcong : 2 ^ k ∣ shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) + 1) :
    3 ^ k * (3 ^ (corr i).p * (3 ^ (expo i t - 4) * u - 1)) ≤
      2 ^ j * shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1) := by
  have hlow := lower_prefix i t u hu
  obtain ⟨z, hz⟩ := hcong
  have hz0 : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · rw [h0, mul_zero] at hz; omega
    · exact h0
  have hrun : shortcutStep^[k] (shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1)) = 3 ^ k * z - 1 := by
    rw [show shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) = 2 ^ k * z - 1 by omega]
    exact TowerJumpMod3.odd_run_carry k z hz0
  have hLh : shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1) =
      shortcutStep^[j - 17 - k] (3 ^ k * z - 1) := by
    rw [← hrun, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show j - 17 - k + k + 17 = j by omega]
  have hle := le_iter (j - 17 - k) (3 ^ k * z - 1)
  rw [hLh]
  generalize shortcutStep^[j - 17 - k] (3 ^ k * z - 1) = Lh at hle ⊢
  generalize shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) = F at hlow hz
  have h3kz : 1 ≤ 3 ^ k * z := Nat.mul_pos (by positivity) hz0
  have h1 : 3 ^ k * z ≤ 2 ^ (j - 17 - k) * Lh + 1 := by omega
  have e1 : 2 ^ (j - 17) = 2 ^ k * 2 ^ (j - 17 - k) := by
    rw [← pow_add, show k + (j - 17 - k) = j - 17 by omega]
  have e2 : 2 ^ j = 2 ^ 17 * 2 ^ (j - 17) := by
    rw [← pow_add, show 17 + (j - 17) = j by omega]
  have hpk : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h3 : 3 ^ k * F + 3 ^ k ≤ 2 ^ (j - 17) * Lh + 2 ^ k := by
    calc 3 ^ k * F + 3 ^ k = 3 ^ k * (F + 1) := by ring
      _ = 3 ^ k * (2 ^ k * z) := by rw [hz]
      _ = 2 ^ k * (3 ^ k * z) := by ring
      _ ≤ 2 ^ k * (2 ^ (j - 17 - k) * Lh + 1) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (j - 17) * Lh + 2 ^ k := by rw [e1]; ring
  have h4 : 3 ^ k * F ≤ 2 ^ (j - 17) * Lh := by omega
  calc 3 ^ k * (3 ^ (corr i).p * (3 ^ (expo i t - 4) * u - 1)) ≤ 3 ^ k * (2 ^ 17 * F) :=
        Nat.mul_le_mul_left _ hlow
    _ = 2 ^ 17 * (3 ^ k * F) := by ring
    _ ≤ 2 ^ 17 * (2 ^ (j - 17) * Lh) := Nat.mul_le_mul_left _ h4
    _ = 2 ^ j * Lh := by rw [e2]; ring

/-- Inside the forced odd run (`17 ≤ j ≤ 17 + k`) the lower arm does not drop below its value
at clock 17. -/
theorem run_mono (i : Fin 17) (t u j k : ℕ) (hj : 17 ≤ j) (hjk : j ≤ 17 + k)
    (hcong : 2 ^ k ∣ shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) + 1) :
    shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) ≤
      shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1) := by
  obtain ⟨z, hz⟩ := hcong
  have hz0 : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · rw [h0, mul_zero] at hz; omega
    · exact h0
  have hsplit : 2 ^ k * z = 2 ^ (j - 17) * (2 ^ (k - (j - 17)) * z) := by
    rw [← mul_assoc, ← pow_add, show j - 17 + (k - (j - 17)) = k by omega]
  have hpos : 0 < 2 ^ (k - (j - 17)) * z := Nat.mul_pos (by positivity) hz0
  have hrun := TowerJumpMod3.odd_run_carry (j - 17) (2 ^ (k - (j - 17)) * z) hpos
  rw [show j = (j - 17) + 17 by omega, Function.iterate_add_apply,
    show shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) = 2 ^ k * z - 1 by omega, hsplit, hrun]
  have h23 : 2 ^ (j - 17) ≤ 3 ^ (j - 17) := Nat.pow_le_pow_left (by norm_num) _
  have := Nat.mul_le_mul_right (2 ^ (k - (j - 17)) * z) h23
  omega

/-- `3^(a-4) ≥ 2^(a + 6g - 2)`, from `3^11 ≥ 2^17` and `3^5 ≥ 2^7`. -/
theorem pow_gap (i : Fin 17) (t : ℕ) : 2 ^ (expo i t + 6 * gg i t - 2) ≤ 3 ^ (expo i t - 4) := by
  obtain ⟨-, ha, hg, -, -⟩ := cell_data i t
  rw [show expo i t + 6 * gg i t - 2 = 17 * gg i t + (7 + (corr i).r) by omega,
    show expo i t - 4 = 11 * gg i t + (5 + (corr i).r) by omega]
  calc 2 ^ (17 * gg i t + (7 + (corr i).r))
      = (2 ^ 17) ^ gg i t * (2 ^ 7 * 2 ^ (corr i).r) := by rw [pow_add, pow_mul, pow_add]
    _ ≤ (3 ^ 11) ^ gg i t * (3 ^ 5 * 3 ^ (corr i).r) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _)
          (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) _))
    _ = 3 ^ (11 * gg i t + (5 + (corr i).r)) := by rw [pow_add, pow_mul, pow_add]

/-- **Lower floor.** Under the corridor hypotheses, at every clock `j ≤ h` the lower arm
`T^j (A u - 1)` (clock `a + j` of `B = 2^a u - 12`) exceeds `2^a u > B`. -/
theorem lower_floor (i : Fin 17) (t u h k : ℕ) (hu : u % 2 ^ 17 = 1) (hk17 : 17 + k ≤ h)
    (hH : h ≤ 4 * gg i t - 2 + ((corr i).r + 17) + (corr i).p - (corr i).q + k)
    (hcong : 2 ^ k ∣ shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) + 1) (j : ℕ) (hj : j ≤ h) :
    2 ^ expo i t * u < shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1) := by
  obtain ⟨-, ha, hg, -, -⟩ := cell_data i t
  have hgd : gg i t = (expo i t - 9) / 11 := rfl
  obtain ⟨-, -, -, -, -, -, hp4, hq16, -, -, -, -⟩ := corr_valid i
  have hu1 : 1 ≤ u := by
    have := Nat.mod_lt u (show 0 < 2 ^ 17 by positivity); omega
  have hlow := lower_prefix i t u hu
  have hp1 : 3 ^ (expo i t - 4) * u - 1 ≤ 3 ^ (corr i).p * (3 ^ (expo i t - 4) * u - 1) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hdrop : 3 ^ (expo i t - 4) * u - 1 ≤
      2 ^ (h - k) * shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1) := by
    rcases Nat.lt_or_ge j 17 with hj17 | hj17
    · calc 3 ^ (expo i t - 4) * u - 1 ≤ 2 ^ j * shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1) :=
            le_iter j _
        _ ≤ 2 ^ (h - k) * shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    rcases Nat.lt_or_ge (17 + k) j with hjk | hjk
    · have hb := lower_bound i t u j k hu (by omega) hcong
      have hpk : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
      have e : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add, show k + (j - k) = j by omega]
      have h5 : 2 ^ k * (3 ^ (expo i t - 4) * u - 1) ≤
          2 ^ k * (2 ^ (j - k) * shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1)) := by
        calc 2 ^ k * (3 ^ (expo i t - 4) * u - 1)
            ≤ 3 ^ k * (3 ^ (corr i).p * (3 ^ (expo i t - 4) * u - 1)) :=
              Nat.mul_le_mul hpk hp1
          _ ≤ 2 ^ j * shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1) := hb
          _ = 2 ^ k * (2 ^ (j - k) * shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1)) := by
              rw [e, mul_assoc]
      calc 3 ^ (expo i t - 4) * u - 1
          ≤ 2 ^ (j - k) * shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1) :=
            Nat.le_of_mul_le_mul_left h5 (by positivity)
        _ ≤ 2 ^ (h - k) * shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    · have hm := run_mono i t u j k hj17 hjk hcong
      calc 3 ^ (expo i t - 4) * u - 1 ≤ 2 ^ 17 * shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) :=
            le_trans hp1 hlow
        _ ≤ 2 ^ 17 * shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1) := Nat.mul_le_mul_left _ hm
        _ ≤ 2 ^ (h - k) * shortcutStep^[j] (3 ^ (expo i t - 4) * u - 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hgap := pow_gap i t
  have hexp : 2 ^ (h - k + expo i t + 2) ≤ 2 ^ (expo i t + 6 * gg i t - 2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have e4 : 2 ^ (h - k + expo i t + 2) = 4 * (2 ^ (h - k) * 2 ^ expo i t) := by
    rw [pow_add, pow_add]; ring
  rw [e4] at hexp
  have hlt : 2 ^ (h - k) * (2 ^ expo i t * u) < 3 ^ (expo i t - 4) * u - 1 := by
    have h6 : 4 * (2 ^ (h - k) * 2 ^ expo i t) * u ≤ 3 ^ (expo i t - 4) * u :=
      Nat.mul_le_mul_right _ (le_trans hexp hgap)
    have h7 : 1 ≤ 2 ^ (h - k) * (2 ^ expo i t * u) :=
      Nat.mul_pos (by positivity) (Nat.mul_pos (by positivity) hu1)
    have e : 4 * (2 ^ (h - k) * 2 ^ expo i t) * u = 4 * (2 ^ (h - k) * (2 ^ expo i t * u)) := by ring
    rw [e] at h6
    omega
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hlt hdrop)

/-! ## Corridor cofactors exist in every band -/

/-- **Existence.** For every `k` and every band `2^h < u < 2^(h+1)` with `h ≥ k + 22` there is a
cofactor `u ≡ 1 (mod 9 * 2^17)` with `2^k ∣ T^17 (A u - 1) + 1`. (In the note's corridor
`k = max(0, h - H₀)` and `h ≥ 4g - 2`, so `h - k ≥ min(h, H₀) ≥ 22` always holds.) -/
theorem corridor_exists (i : Fin 17) (t h k : ℕ) (hh : k + 22 ≤ h) :
    ∃ u, 2 ^ h < u ∧ u < 2 ^ (h + 1) ∧ u % (9 * 2 ^ 17) = 1 ∧
      2 ^ k ∣ shortcutStep^[17] (3 ^ (expo i t - 4) * u - 1) + 1 := by
  obtain ⟨-, -, -, -, hA1, -, -, -, hpS, -, -, -⟩ := corr_valid i
  obtain ⟨-, -, -, hAm, -⟩ := cell_data i t
  have hAm' : 3 ^ (expo i t - 4) % 2 ^ 17 = (corr i).A0 := by
    rw [show (2 : ℕ) ^ 17 = 131072 by norm_num]; exact hAm
  have hAs := split_mod _ _ 17 hAm'
  generalize 3 ^ (expo i t - 4) / 2 ^ 17 = qa at hAs
  have aff : ∀ m, shortcutStep^[17] (3 ^ (expo i t - 4) * (1 + 2 ^ 17 * m) - 1) =
      shortcutStep^[17] ((corr i).A0 - 1) + 3 ^ (corr i).p * (qa + 3 ^ (expo i t - 4) * m) := by
    intro m
    have key : 3 ^ (expo i t - 4) * (1 + 2 ^ 17 * m) =
        (corr i).A0 + 2 ^ 17 * (qa + 3 ^ (expo i t - 4) * m) := by
      conv_lhs => rw [mul_add, mul_one]
      nth_rw 1 [hAs]
      ring
    rw [show 3 ^ (expo i t - 4) * (1 + 2 ^ 17 * m) - 1 =
        ((corr i).A0 - 1) + 2 ^ 17 * (qa + 3 ^ (expo i t - 4) * m) by omega,
      shortcutIterate_add_pow, hpS]
  set N := shortcutStep^[17] ((corr i).A0 - 1) + 3 ^ (corr i).p * qa + 1 with hNdef
  set c := 3 ^ ((corr i).p + (expo i t - 4) + 2) with hcdef
  have hcop : Nat.Coprime c (2 ^ k) := Nat.Coprime.pow _ _ (by decide)
  have htot := Nat.ModEq.pow_totient hcop
  have hφ : 0 < Nat.totient (2 ^ k) := Nat.totient_pos.mpr (by positivity)
  obtain ⟨R, hR⟩ : ∃ R, R = 2 ^ k - N % 2 ^ k := ⟨_, rfl⟩
  obtain ⟨m0, hm0⟩ : ∃ m0, m0 = (c ^ (Nat.totient (2 ^ k) - 1) * R) % 2 ^ k := ⟨_, rfl⟩
  have hcm : c * m0 ≡ R [MOD 2 ^ k] := by
    have e : c * (c ^ (Nat.totient (2 ^ k) - 1) * R) = c ^ Nat.totient (2 ^ k) * R := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hφ]
    calc c * m0 ≡ c * (c ^ (Nat.totient (2 ^ k) - 1) * R) [MOD 2 ^ k] := by
          rw [hm0]; exact Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
      _ = c ^ Nat.totient (2 ^ k) * R := e
      _ ≡ 1 * R [MOD 2 ^ k] := Nat.ModEq.mul_right _ htot
      _ = R := one_mul R
  have hNR : N + R ≡ 0 [MOD 2 ^ k] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    refine ⟨N / 2 ^ k + 1, ?_⟩
    have h1 := Nat.mod_add_div N (2 ^ k)
    have h2 := Nat.mod_lt N (show 0 < 2 ^ k by positivity)
    rw [mul_add, mul_one]; omega
  have hdvd0 : 2 ^ k ∣ N + c * m0 :=
    Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_left N hcm).trans hNR)
  have hm0lt : m0 < 2 ^ k := by rw [hm0]; exact Nat.mod_lt _ (by positivity)
  obtain ⟨M, hM⟩ : ∃ M, M = 9 * (2 ^ 17 * 2 ^ k) := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hM]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ h / M := ⟨_, rfl⟩
  have hD1 := Nat.div_add_mod (2 ^ h) M
  have hD2 := Nat.mod_lt (2 ^ h) hMpos
  rw [← hD] at hD1
  have hX : 9 * 2 ^ 17 * m0 + 9 * 2 ^ 17 ≤ M := by
    rw [hM]
    have := Nat.mul_le_mul_left (9 * 2 ^ 17) (show m0 + 1 ≤ 2 ^ k by omega)
    calc 9 * 2 ^ 17 * m0 + 9 * 2 ^ 17 = 9 * 2 ^ 17 * (m0 + 1) := by ring
      _ ≤ 9 * 2 ^ 17 * 2 ^ k := this
      _ = 9 * (2 ^ 17 * 2 ^ k) := by ring
  have h2M : 2 * M ≤ 2 ^ h := by
    have e : 2 ^ h = 2 ^ 17 * 2 ^ k * 2 ^ (h - 17 - k) := by
      rw [← pow_add, ← pow_add, show 17 + k + (h - 17 - k) = h by omega]
    have h32 : 2 ^ 5 ≤ 2 ^ (h - 17 - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [e, hM]
    calc 2 * (9 * (2 ^ 17 * 2 ^ k)) ≤ 2 ^ 17 * 2 ^ k * 2 ^ 5 := by
          rw [show 2 * (9 * (2 ^ 17 * 2 ^ k)) = 18 * (2 ^ 17 * 2 ^ k) by ring,
            show 2 ^ 17 * 2 ^ k * 2 ^ 5 = 32 * (2 ^ 17 * 2 ^ k) by ring]
          omega
      _ ≤ 2 ^ 17 * 2 ^ k * 2 ^ (h - 17 - k) := Nat.mul_le_mul_left _ h32
  have h9 : (1 : ℕ) ≤ 9 * 2 ^ 17 := by norm_num
  refine ⟨1 + 2 ^ 17 * (9 * (m0 + 2 ^ k * (D + 1))), ?_, ?_, ?_, ?_⟩
  · have e : 1 + 2 ^ 17 * (9 * (m0 + 2 ^ k * (D + 1))) = 1 + 9 * 2 ^ 17 * m0 + M * D + M := by
      rw [hM]; ring
    rw [e]; omega
  · have e : 1 + 2 ^ 17 * (9 * (m0 + 2 ^ k * (D + 1))) = 1 + 9 * 2 ^ 17 * m0 + M * D + M := by
      rw [hM]; ring
    rw [e, pow_succ]; omega
  · rw [show 1 + 2 ^ 17 * (9 * (m0 + 2 ^ k * (D + 1))) =
        1 + 9 * 2 ^ 17 * (m0 + 2 ^ k * (D + 1)) by ring, Nat.add_mul_mod_self_left]
    norm_num
  · rw [aff]
    have e : shortcutStep^[17] ((corr i).A0 - 1) +
          3 ^ (corr i).p * (qa + 3 ^ (expo i t - 4) * (9 * (m0 + 2 ^ k * (D + 1)))) + 1 =
        (N + c * m0) + 2 ^ k * (c * (D + 1)) := by
      rw [hNdef, hcdef, pow_add, pow_add]; ring
    rw [e]
    exact dvd_add hdvd0 (dvd_mul_right _ _)

end CollatzConjecture.PhaseSixCorridor
