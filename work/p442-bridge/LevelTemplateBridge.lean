import Mathlib
import Collatz.Community.Ledger.LevelTemplateDistance

/-!
# Bridge: odd-only cycle data `(x, e, h)` ↦ `LevelTemplateDistance.MinCycle`

The two-level all-`K` files (`TwoLevelUpTo2000`, `TwoLevelSparseAllK`, `SwitchDensityAllK`,
`TwoLevelAllK`) and the L-level files (`LevelSwitchCount`, `LevelPeakBound`) state a cycle as
odd-only data: `K`-periodic odd states `x`, gaps `2 ^ e i * x (i+1) = 3 x i + 1`, levels `h` with
`e i + h (i+1) = (⌊(i+1)S/K⌋ - ⌊iS/K⌋) + h i`. `LevelTemplateDistance` states a cycle as its full
shortcut orbit `MinCycle z S`, listed from its minimum. This file links the two.

* `exists_minCycle` (any number of levels, `h i ≤ L'`): there is a shortcut orbit `z` with
  `MinCycle z S`, `oddCount z S = K`, and an offset `(b, a)` with
  `tcount K S b n + a ≤ oddCount z n ≤ tcount K S b (n + L') + a` for all `n` (the hypothesis of
  `LevelTemplateDistance.prefix_of_level`). For two levels (`h i ≤ 1`) moreover
  `late z S b a = #{i < K | h i = 0}` and `early z S b a = #{i < K | h i = 1}`.
* `two_level_sparse_cycle`: `LevelTemplateDistance.two_level_sparse` restated for `(x, e, h)` data:
  with a one-sided bound `c K^(-μ) ≤ S ln 2 - K ln 3` (explicit hypothesis),
  `θK - 2 < (2 r + 1)((μ + 7/6) log₂ K + E)`, `r = min(#{h = 0}, #{h = 1})`.

No coprimality of `S` and `K` is needed. Proof: rotate so that `x 0` is the least odd state, take
`z p = shortcutStep^[p] (x 0)`; the odd states sit at `P k = Σ_{j<k} e j`, and
`P k + h k + ⌊mS/K⌋ = ⌊(k+m)S/K⌋ + h 0` for the rotation `m`.

Pandoro442 (Opus 5.5) for @mali, part lean-e8d2768ddfc3. The cycle data conventions are those of
`TwoLevelUpTo2000` (@svenullrich) and `LevelTemplateDistance` (findings note n-7449343537).
-/

namespace CollatzConjecture.LevelTemplateBridge

open Finset LevelTemplateDistance

theorem step_of_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]

theorem step_of_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [if_pos (by rw [Nat.even_iff]; omega)]

/-- Inside a gap block: `2 ^ t * T^[t] x = 3 x + 1` for `1 ≤ t ≤ e`. -/
theorem block {x y e : ℕ} (hx : x % 2 = 1) (h : 2 ^ e * y = 3 * x + 1) :
    ∀ t, 1 ≤ t → t ≤ e → 2 ^ t * shortcutStep^[t] x = 3 * x + 1 := by
  intro t ht hte
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      rw [Function.iterate_one, step_of_odd hx]
      omega
    · have ih' := ih h0 (by omega)
      have hw2 : shortcutStep^[t] x = 2 ^ (e - t) * y := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ t by positivity)
        rw [ih', ← h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
      obtain ⟨r, hr⟩ : ∃ r, e - t = r + 1 := ⟨e - t - 1, by omega⟩
      have hev : shortcutStep^[t] x % 2 = 0 := by
        rw [hw2, hr, show 2 ^ (r + 1) * y = 2 * (2 ^ r * y) by ring]
        exact Nat.mul_mod_right _ _
      rw [Function.iterate_succ_apply', step_of_even hev, pow_succ, mul_assoc,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)]
      exact ih'

theorem block_mid {x y e : ℕ} (hx : x % 2 = 1) (h : 2 ^ e * y = 3 * x + 1) {t : ℕ}
    (ht : 1 ≤ t) (hte : t ≤ e) : shortcutStep^[t] x = 2 ^ (e - t) * y := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ t by positivity)
  rw [block hx h t ht hte, ← h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hte]

theorem e_pos {x y e : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1) (h : 2 ^ e * y = 3 * x + 1) :
    1 ≤ e := by
  rcases Nat.eq_zero_or_pos e with h0 | h0
  · subst h0
    rw [pow_zero, one_mul] at h
    omega
  · exact h0

/-- Positions of the odd states along the shortcut orbit. -/
def oddPos (e : ℕ → ℕ) (k : ℕ) : ℕ := ∑ j ∈ range k, e j

/-- The shortcut orbit of `x 0`. -/
def orbitOf (x : ℕ → ℕ) (p : ℕ) : ℕ := shortcutStep^[p] (x 0)

theorem oddPos_zero (e : ℕ → ℕ) : oddPos e 0 = 0 := by
  unfold oddPos
  rw [Finset.sum_range_zero]

theorem oddPos_succ (e : ℕ → ℕ) (k : ℕ) : oddPos e (k + 1) = oddPos e k + e k := by
  unfold oddPos
  rw [Finset.sum_range_succ]

theorem orbitOf_add (x : ℕ → ℕ) (p n : ℕ) :
    orbitOf x (p + n) = shortcutStep^[n] (orbitOf x p) := by
  unfold orbitOf
  rw [add_comm, Function.iterate_add_apply]

theorem oddCount_add (z : ℕ → ℕ) (a b : ℕ) :
    oddCount z (a + b) = oddCount z a + ∑ s ∈ range b, (if z (a + s) % 2 = 1 then 1 else 0) := by
  unfold oddCount
  rw [Finset.sum_range_add]

section Core

variable {x e : ℕ → ℕ}

theorem orbit_oddPos (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (k : ℕ) :
    orbitOf x (oddPos e k) = x k := by
  induction k with
  | zero => rw [oddPos_zero]; rfl
  | succ k ih =>
    have he1 := e_pos (hodd k) (hodd (k + 1)) (hstep k)
    have h1 := block (hodd k) (hstep k) (e k) he1 le_rfl
    rw [oddPos_succ, orbitOf_add, ih]
    have : 2 ^ e k * shortcutStep^[e k] (x k) = 2 ^ e k * x (k + 1) := by rw [h1, hstep]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this

theorem orbit_mid (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (k t : ℕ) (ht : 1 ≤ t) (hte : t < e k) :
    orbitOf x (oddPos e k + t) % 2 = 0 ∧ x (k + 1) ≤ orbitOf x (oddPos e k + t) := by
  rw [orbitOf_add, orbit_oddPos hodd hstep, block_mid (hodd k) (hstep k) ht hte.le]
  obtain ⟨r, hr⟩ : ∃ r, e k - t = r + 1 := ⟨e k - t - 1, by omega⟩
  rw [hr, show 2 ^ (r + 1) * x (k + 1) = 2 * (2 ^ r * x (k + 1)) by ring]
  refine ⟨Nat.mul_mod_right _ _, ?_⟩
  have := Nat.one_le_two_pow (n := r)
  nlinarith

theorem le_oddPos (hpos : ∀ k, 1 ≤ e k) (k : ℕ) : k ≤ oddPos e k := by
  induction k with
  | zero => omega
  | succ k ih => rw [oddPos_succ]; have := hpos k; omega

theorem oddPos_strictMono (hpos : ∀ k, 1 ≤ e k) : StrictMono (oddPos e) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [oddPos_succ]
  have := hpos k
  omega

theorem locate (hpos : ∀ k, 1 ≤ e k) (p : ℕ) : ∃ k, oddPos e k ≤ p ∧ p < oddPos e (k + 1) := by
  classical
  have hex : ∃ k, p < oddPos e (k + 1) := ⟨p, by have := le_oddPos hpos (p + 1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, oddPos_zero]; omega
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    omega

theorem eq_oddPos_of_odd (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) {p k : ℕ} (h1 : oddPos e k ≤ p)
    (h2 : p < oddPos e (k + 1)) (hp : orbitOf x p % 2 = 1) : p = oddPos e k := by
  by_contra hne
  rw [oddPos_succ] at h2
  have := (orbit_mid hodd hstep k (p - oddPos e k) (by omega) (by omega)).1
  rw [Nat.add_sub_cancel' h1] at this
  omega

theorem block_count (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (k t : ℕ) (ht : t < e k) :
    ∑ s ∈ range (t + 1), (if orbitOf x (oddPos e k + s) % 2 = 1 then 1 else 0) = 1 := by
  rw [Finset.sum_range_succ', Finset.sum_eq_zero, add_zero, orbit_oddPos hodd hstep,
    if_pos (hodd k)]
  intro s hs
  rw [Finset.mem_range] at hs
  have := (orbit_mid hodd hstep k (s + 1) (by omega) (by omega)).1
  rw [if_neg (by omega)]

theorem oddCount_oddPos (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (k : ℕ) :
    oddCount (orbitOf x) (oddPos e k) = k := by
  induction k with
  | zero => rw [oddPos_zero]; unfold oddCount; rw [Finset.sum_range_zero]
  | succ k ih =>
    have he1 := e_pos (hodd k) (hodd (k + 1)) (hstep k)
    have hb := block_count hodd hstep k (e k - 1) (by omega)
    rw [show e k - 1 + 1 = e k by omega] at hb
    rw [oddPos_succ, oddCount_add, ih, hb]

theorem oddCount_mid (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (k t : ℕ) (ht : t < e k) :
    oddCount (orbitOf x) (oddPos e k + t + 1) = k + 1 := by
  rw [add_assoc, oddCount_add, oddCount_oddPos hodd hstep, block_count hodd hstep k t ht]

variable {K S m : ℕ} {h : ℕ → ℕ}

/-- The position formula `P k + h k + ⌊mS/K⌋ = ⌊(k+m)S/K⌋ + h 0`. -/
theorem oddPos_formula
    (he : ∀ i, e i + h (i + 1) = ((i + m + 1) * S / K - (i + m) * S / K) + h i) (k : ℕ) :
    oddPos e k + h k + m * S / K = (k + m) * S / K + h 0 := by
  induction k with
  | zero => rw [oddPos_zero, zero_add, zero_add]; omega
  | succ k ih =>
    have hmono : (k + m) * S / K ≤ (k + m + 1) * S / K :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
    have := he k
    rw [oddPos_succ, show k + 1 + m = k + m + 1 by ring]
    omega

theorem div_shift (hK : 0 < K) (j : ℕ) : (j + K) * S / K = j * S / K + S := by
  rw [add_mul, Nat.add_mul_div_left _ _ hK]

theorem oddPos_add_K (hK : 0 < K) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + m + 1) * S / K - (i + m) * S / K) + h i) (k : ℕ) :
    oddPos e (k + K) = oddPos e k + S := by
  have h1 := oddPos_formula he (k + K)
  have h2 := oddPos_formula he k
  rw [show k + K + m = k + m + K by ring, div_shift hK, hhp] at h1
  omega

theorem oddPos_K (hK : 0 < K) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + m + 1) * S / K - (i + m) * S / K) + h i) :
    oddPos e K = S := by
  have := oddPos_add_K hK hhp he 0
  rw [zero_add, oddPos_zero, zero_add] at this
  exact this

theorem oddPos_add_mul (hK : 0 < K) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + m + 1) * S / K - (i + m) * S / K) + h i) (a : ℕ) :
    ∀ c, oddPos e (a + K * c) = oddPos e a + c * S := by
  intro c
  induction c with
  | zero => rw [mul_zero, add_zero, zero_mul, add_zero]
  | succ c ih =>
    rw [mul_add, mul_one, ← add_assoc, oddPos_add_K hK hhp he, ih]
    ring

/-- The shortcut orbit from the least odd state is a `MinCycle`. -/
theorem minCycle (hK : 0 < K) (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + m + 1) * S / K - (i + m) * S / K) + h i)
    (hmin : ∀ i, x 0 ≤ x i) : MinCycle (orbitOf x) S := by
  have hpos : ∀ k, 1 ≤ e k := fun k => e_pos (hodd k) (hodd (k + 1)) (hstep k)
  have hPK := oddPos_K hK hhp he
  have hmono := oddPos_strictMono hpos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := le_oddPos hpos K
    omega
  · intro i
    unfold orbitOf
    exact Function.iterate_succ_apply' _ _ _
  · rw [← hPK, orbit_oddPos hodd hstep]
    have := hx 0
    rw [zero_add] at this
    exact this
  · show 0 < x 0
    have := hodd 0
    omega
  · intro i j hij hjS heq
    obtain ⟨k, hk1, hk2⟩ := locate hpos i
    have h1 : orbitOf x (i + (oddPos e (k + 1) - i)) = orbitOf x (j + (oddPos e (k + 1) - i)) := by
      rw [orbitOf_add, orbitOf_add, heq]
    rw [show i + (oddPos e (k + 1) - i) = oddPos e (k + 1) by omega,
      orbit_oddPos hodd hstep] at h1
    obtain ⟨k', hk1', hk2'⟩ := locate hpos (j + (oddPos e (k + 1) - i))
    have hodd' : orbitOf x (j + (oddPos e (k + 1) - i)) % 2 = 1 := by
      rw [← h1]
      exact hodd _
    have h3 := eq_oddPos_of_odd hodd hstep hk1' hk2' hodd'
    rw [h3, orbit_oddPos hodd hstep] at h1
    have hmod := hinj _ _ h1
    have hlt : k + 1 < k' := by
      by_contra hc
      have := hmono.monotone (not_lt.mp hc)
      omega
    obtain ⟨c, hc⟩ : K ∣ k' - (k + 1) := (Nat.modEq_iff_dvd' hlt.le).1 hmod
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0] at hc
        omega
      · exact h0
    have h4 := oddPos_add_mul hK hhp he (k + 1) c
    rw [show k + 1 + K * c = k' by omega] at h4
    have : S ≤ c * S := Nat.le_mul_of_pos_left S hc1
    omega
  · intro i hi
    show x 0 ≤ orbitOf x i
    obtain ⟨k, hk1, hk2⟩ := locate hpos i
    rcases Nat.eq_or_lt_of_le hk1 with h | h
    · rw [← h, orbit_oddPos hodd hstep]
      exact hmin k
    · rw [oddPos_succ] at hk2
      have := (orbit_mid hodd hstep k (i - oddPos e k) (by omega) (by omega)).2
      rw [Nat.add_sub_cancel' hk1] at this
      exact le_trans (hmin _) this

/-- Floor bounds `⌊jS/K⌋ K ≤ jS < ⌊jS/K⌋ K + K`, in `ℤ`. -/
theorem floor_bounds (hK : 0 < K) (j : ℕ) :
    ((j * S / K : ℕ) : ℤ) * K ≤ (j : ℤ) * S ∧ (j : ℤ) * S < ((j * S / K : ℕ) : ℤ) * K + K := by
  have h1 : j * S / K * K ≤ j * S := Nat.div_mul_le_self _ _
  have h2 : j * S < j * S / K * K + K := Nat.lt_div_mul_add hK
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem ediv_eq {A S q : ℤ} (hS : 0 < S) (h1 : q * S ≤ A) (h2 : A < (q + 1) * S) : A / S = q := by
  have a := (Int.le_ediv_iff_mul_le hS).2 h1
  have b := (Int.ediv_lt_iff_lt_mul hS).2 h2
  omega

/-- The level sandwich: `tcount K S b n + b / S ≤ oddCount z n ≤ tcount K S b (n + L') + b / S`. -/
theorem levels {L' : ℕ} (hK : 0 < K) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hhp : ∀ i, h (i + K) = h i)
    (hh : ∀ i, h i ≤ L')
    (he : ∀ i, e i + h (i + 1) = ((i + m + 1) * S / K - (i + m) * S / K) + h i)
    (b : ℤ) (hb : b = (((m * S / K : ℕ) : ℤ) - h 0) * K - 1 - m * S + S) :
    (∀ n, tcount K S b n + b / S ≤ oddCount (orbitOf x) n) ∧
      (∀ n, (oddCount (orbitOf x) n : ℤ) ≤ tcount K S b (n + L') + b / S) := by
  have hpos : ∀ k, 1 ≤ e k := fun k => e_pos (hodd k) (hodd (k + 1)) (hstep k)
  have hKS : K ≤ S := by
    have := le_oddPos hpos K
    rw [oddPos_K hK hhp he] at this
    exact this
  have hKz : (0 : ℤ) < K := by exact_mod_cast hK
  have hSz : (0 : ℤ) < S := by exact_mod_cast (show 0 < S by omega)
  have hKSz : (K : ℤ) ≤ S := by exact_mod_cast hKS
  have ht : ∀ n, tcount K S b n + b / S = ((n : ℤ) * K + b) / S := fun n => by
    unfold tcount
    ring
  obtain ⟨hm1, hm2⟩ := floor_bounds (S := S) hK m
  set Fm : ℤ := ((m * S / K : ℕ) : ℤ) with hFm
  constructor
  · intro n
    rw [ht]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have : b < S := by
        have : (Fm - h 0) * K ≤ Fm * K :=
          mul_le_mul_of_nonneg_right (by have := Nat.cast_nonneg (α := ℤ) (h 0); linarith) hKz.le
        rw [hb]
        linarith
      have : b / S < 0 + 1 := (Int.ediv_lt_iff_lt_mul hSz).2 (by linarith)
      have h00 : oddCount (orbitOf x) 0 = 0 := by unfold oddCount; rw [Finset.sum_range_zero]
      rw [h00, Nat.cast_zero, zero_mul, zero_add]
      omega
    · obtain ⟨k, hk1, hk2⟩ := locate hpos (n - 1)
      have hcnt := oddCount_mid hodd hstep k (n - 1 - oddPos e k)
        (by rw [oddPos_succ] at hk2; omega)
      rw [show oddPos e k + (n - 1 - oddPos e k) + 1 = n by omega] at hcnt
      rw [hcnt]
      have hf := oddPos_formula he (k + 1)
      have hn : n ≤ oddPos e (k + 1) := by omega
      obtain ⟨hk3, _⟩ := floor_bounds (S := S) hK (k + 1 + m)
      have hfz : ((oddPos e (k + 1) : ℕ) : ℤ) + h (k + 1) + Fm =
          (((k + 1 + m) * S / K : ℕ) : ℤ) + h 0 := by
        rw [hFm]; exact_mod_cast hf
      have hcast : ((k + 1 + m : ℕ) : ℤ) = (k : ℤ) + 1 + m := by push_cast; ring
      rw [hcast] at hk3
      set G : ℤ := (((k + 1 + m) * S / K : ℕ) : ℤ) with hG
      have hnz : (n : ℤ) ≤ oddPos e (k + 1) := by exact_mod_cast hn
      have hle : ((n : ℤ) + (Fm - h 0)) ≤ G := by
        have := Nat.cast_nonneg (α := ℤ) (h (k + 1))
        linarith
      have hmul := mul_le_mul_of_nonneg_right hle hKz.le
      have h5 : ((n : ℤ) * K + b) / S < (k : ℤ) + 1 + 1 := by
        rw [Int.ediv_lt_iff_lt_mul hSz, hb]
        linarith
      have h6 := Int.lt_add_one_iff.mp h5
      push_cast
      exact h6
  · intro n
    rw [ht]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have h00 : oddCount (orbitOf x) 0 = 0 := by unfold oddCount; rw [Finset.sum_range_zero]
      rw [h00]
      apply Int.ediv_nonneg _ hSz.le
      have h0L : (h 0 : ℤ) ≤ L' := by exact_mod_cast hh 0
      have : Fm * K ≤ (Fm - h 0 + L') * K := mul_le_mul_of_nonneg_right (by linarith) hKz.le
      rw [hb]
      push_cast
      nlinarith
    · obtain ⟨k, hk1, hk2⟩ := locate hpos (n - 1)
      have hcnt := oddCount_mid hodd hstep k (n - 1 - oddPos e k)
        (by rw [oddPos_succ] at hk2; omega)
      rw [show oddPos e k + (n - 1 - oddPos e k) + 1 = n by omega] at hcnt
      rw [hcnt]
      have hf := oddPos_formula he k
      obtain ⟨_, hk3⟩ := floor_bounds (S := S) hK (k + m)
      have hfz : ((oddPos e k : ℕ) : ℤ) + h k + Fm = (((k + m) * S / K : ℕ) : ℤ) + h 0 := by
        rw [hFm]; exact_mod_cast hf
      have hcast : ((k + m : ℕ) : ℤ) = (k : ℤ) + m := by push_cast; ring
      rw [hcast] at hk3
      set G : ℤ := (((k + m) * S / K : ℕ) : ℤ) with hG
      have hnz : (oddPos e k : ℤ) + 1 ≤ n := by exact_mod_cast (show oddPos e k + 1 ≤ n by omega)
      have hkL : (h k : ℤ) ≤ L' := by exact_mod_cast hh k
      have hle : G + 1 ≤ (n : ℤ) + L' + (Fm - h 0) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle hKz.le
      rw [Int.le_ediv_iff_mul_le hSz, hb]
      push_cast
      linarith

/-- The template count at an odd position: `⌊((P i + 1) K + b) / S⌋ = i + 1 - h i` (two levels). -/
theorem value_at (hK : 0 < K) (hKS : K ≤ S)
    (he : ∀ i, e i + h (i + 1) = ((i + m + 1) * S / K - (i + m) * S / K) + h i)
    (b : ℤ) (hb : b = (((m * S / K : ℕ) : ℤ) - h 0) * K - 1 - m * S + S) (i : ℕ)
    (hi : h i ≤ 1) :
    (((oddPos e i + 1 : ℕ) : ℤ) * K + b) / S = (i : ℤ) + 1 - h i := by
  have hKz : (0 : ℤ) < K := by exact_mod_cast hK
  have hSz : (0 : ℤ) < S := by exact_mod_cast (show 0 < S by omega)
  have hKSz : (K : ℤ) ≤ S := by exact_mod_cast hKS
  have hf := oddPos_formula he i
  obtain ⟨hk3, hk4⟩ := floor_bounds (S := S) hK (i + m)
  have hfz : ((oddPos e i : ℕ) : ℤ) + h i + ((m * S / K : ℕ) : ℤ) =
      (((i + m) * S / K : ℕ) : ℤ) + h 0 := by exact_mod_cast hf
  set F : ℤ := (((i + m) * S / K : ℕ) : ℤ)
  set Fm : ℤ := ((m * S / K : ℕ) : ℤ)
  set P : ℤ := ((oddPos e i : ℕ) : ℤ)
  have hP : ((oddPos e i + 1 : ℕ) : ℤ) = P + 1 := by push_cast; rfl
  rw [hP, hb]
  have e1 : (P + 1) * K + ((Fm - h 0) * K - 1 - m * S + S) = (F - h i + 1) * K - 1 - m * S + S := by
    have : P + Fm - h 0 = F - h i := by linarith
    calc (P + 1) * K + ((Fm - h 0) * K - 1 - m * S + S) = (P + Fm - h 0 + 1) * K - 1 - m * S + S := by
          ring
      _ = (F - h i + 1) * K - 1 - m * S + S := by rw [this]
  rw [e1]
  push_cast at hk3 hk4
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with h0 | h1
  · rw [h0]
    apply ediv_eq hSz <;> push_cast <;> nlinarith
  · rw [h1]
    apply ediv_eq hSz <;> push_cast <;> nlinarith

theorem card_level (hK : 0 < K) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hhp : ∀ i, h (i + K) = h i)
    (hh : ∀ i, h i ≤ 1)
    (he : ∀ i, e i + h (i + 1) = ((i + m + 1) * S / K - (i + m) * S / K) + h i)
    (b : ℤ) (hb : b = (((m * S / K : ℕ) : ℤ) - h 0) * K - 1 - m * S + S) (d : ℕ) (hd : d ≤ 1) :
    ((range S).filter (fun n => orbitOf x n % 2 = 1 ∧
      (oddCount (orbitOf x) (n + 1) : ℤ) = tcount K S b (n + 1) + b / S + d)).card =
      ((range K).filter (fun i => h i = d)).card := by
  classical
  have hpos : ∀ k, 1 ≤ e k := fun k => e_pos (hodd k) (hodd (k + 1)) (hstep k)
  have hPK := oddPos_K hK hhp he
  have hKS : K ≤ S := by
    have := le_oddPos hpos K
    rw [hPK] at this
    exact this
  have hmono := oddPos_strictMono hpos
  have ht : ∀ n, tcount K S b n + b / S = ((n : ℤ) * K + b) / S := fun n => by
    unfold tcount
    ring
  have hcnt : ∀ i, oddCount (orbitOf x) (oddPos e i + 1) = i + 1 := fun i => by
    have := oddCount_mid hodd hstep i 0 (hpos i)
    rw [add_zero] at this
    exact this
  rw [← Finset.card_image_of_injective ((range K).filter (fun i => h i = d)) hmono.injective]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨hnS, hno, hnc⟩
    obtain ⟨k, hk1, hk2⟩ := locate hpos n
    have hn := eq_oddPos_of_odd hodd hstep hk1 hk2 hno
    have hkK : k < K := by
      by_contra hc
      have := hmono.monotone (not_lt.mp hc)
      omega
    refine ⟨k, ⟨hkK, ?_⟩, hn.symm⟩
    rw [hn, hcnt, ht, value_at hK hKS he b hb k (hh k)] at hnc
    push_cast at hnc
    have := hh k
    omega
  · rintro ⟨i, ⟨hiK, hid⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hPK]
      exact hmono hiK
    · rw [orbit_oddPos hodd hstep]
      exact hodd i
    · rw [hcnt, ht, value_at hK hKS he b hb i (hh i), hid]
      push_cast
      ring

/-- Core bridge, for data rotated so that `x 0` is the least odd state. -/
theorem bridge_core {L' : ℕ} (hK : 0 < K) (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i ≤ L')
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + m + 1) * S / K - (i + m) * S / K) + h i)
    (hmin : ∀ i, x 0 ≤ x i) :
    MinCycle (orbitOf x) S ∧ oddCount (orbitOf x) S = K ∧ ∃ b a : ℤ,
      (∀ n, tcount K S b n + a ≤ oddCount (orbitOf x) n) ∧
      (∀ n, (oddCount (orbitOf x) n : ℤ) ≤ tcount K S b (n + L') + a) ∧
      ((∀ i, h i ≤ 1) → late (orbitOf x) S b a = ((range K).filter (fun i => h i = 0)).card ∧
        early (orbitOf x) S b a = ((range K).filter (fun i => h i = 1)).card) := by
  have hPK := oddPos_K hK hhp he
  have hKz : oddCount (orbitOf x) S = K := by
    rw [← hPK]
    exact oddCount_oddPos hodd hstep K
  set b : ℤ := (((m * S / K : ℕ) : ℤ) - h 0) * K - 1 - m * S + S with hb
  obtain ⟨hlo, hhi⟩ := levels hK hodd hstep hhp hh he b hb
  refine ⟨minCycle hK hx hodd hinj hstep hhp he hmin, hKz, b, b / S, hlo, hhi, ?_⟩
  intro h1
  constructor
  · have hc := card_level hK hodd hstep hhp h1 he b hb 0 (by norm_num)
    unfold late
    rw [hKz, ← hc]
    congr 1
    apply Finset.filter_congr
    intro n _
    simp only [Nat.cast_zero, add_zero]
  · have hc := card_level hK hodd hstep hhp h1 he b hb 1 le_rfl
    unfold early
    rw [hKz, ← hc]
    congr 1

end Core

/-- Level counts over a period are invariant under rotation. -/
theorem card_shift {K : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f (i + K) = f i) (d : ℕ) (m : ℕ) :
    ((range K).filter (fun i => f (i + m) = d)).card = ((range K).filter (fun i => f i = d)).card := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih, Finset.card_filter, Finset.card_filter]
    have h1 := Finset.sum_range_succ (fun i => if f (i + m) = d then 1 else 0) K
    have h2 := Finset.sum_range_succ' (fun i => if f (i + m) = d then 1 else 0) K
    have h3 : f (K + m) = f (0 + m) := by rw [add_comm K m, hf, zero_add]
    have h4 : ∑ i ∈ range K, (if f (i + (m + 1)) = d then 1 else 0) =
        ∑ i ∈ range K, (if f (i + 1 + m) = d then 1 else 0) :=
      Finset.sum_congr rfl (fun i _ => by rw [show i + (m + 1) = i + 1 + m by ring])
    simp only [h3] at h1
    rw [h4]
    omega

/-- **Bridge** (any number of levels): odd-only cycle data `(x, e, h)` with `h i ≤ L'` gives a
shortcut orbit `z` with `MinCycle z S`, `oddCount z S = K`, the level sandwich of
`LevelTemplateDistance.prefix_of_level` with `L' = L'`, and, for two levels, `late` and `early`
equal to the level counts `#{i < K | h i = 0}` and `#{i < K | h i = 1}`. -/
theorem exists_minCycle {K S L' : ℕ} (hK : 1 ≤ K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ L') (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    ∃ z : ℕ → ℕ, MinCycle z S ∧ oddCount z S = K ∧ ∃ b a : ℤ,
      (∀ n, tcount K S b n + a ≤ oddCount z n) ∧
      (∀ n, (oddCount z n : ℤ) ≤ tcount K S b (n + L') + a) ∧
      ((∀ i, h i ≤ 1) → late z S b a = ((range K).filter (fun i => h i = 0)).card ∧
        early z S b a = ((range K).filter (fun i => h i = 1)).card) := by
  have hK0 : 0 < K := hK
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image (range K) x ⟨0, Finset.mem_range.mpr hK0⟩
  have hxp : Function.Periodic x K := hx
  have hmin : ∀ i, x (0 + m) ≤ x (i + m) := by
    intro i
    rw [zero_add, ← hxp.map_mod_nat (i + m)]
    exact hm _ (Finset.mem_range.mpr (Nat.mod_lt _ hK0))
  obtain ⟨hc, hKz, b, a, hlo, hhi, hlev⟩ := bridge_core (x := fun i => x (i + m)) (e := fun i => e (i + m))
    (h := fun i => h (i + m)) (m := m) (S := S) (L' := L') hK0
    (fun i => by rw [show i + K + m = i + m + K by ring, hx])
    (fun i => hodd _)
    (fun i j hij => Nat.ModEq.add_right_cancel' m (hinj _ _ hij))
    (fun i => by rw [show i + 1 + m = i + m + 1 by ring]; exact hstep _)
    (fun i => hh _)
    (fun i => by rw [show i + K + m = i + m + K by ring, hhp])
    (fun i => by rw [show i + 1 + m = i + m + 1 by ring]; exact he _)
    hmin
  refine ⟨_, hc, hKz, b, a, hlo, hhi, fun h1 => ?_⟩
  obtain ⟨hl, hr⟩ := hlev (fun i => h1 _)
  rw [card_shift hhp 0 m] at hl
  rw [card_shift hhp 1 m] at hr
  exact ⟨hl, hr⟩

/-- **Two-level sparse bound in `(x, e, h)` form**: `LevelTemplateDistance.two_level_sparse` for
the cycle data of `TwoLevelAllK`. With a one-sided bound `c K^(-μ) ≤ S ln 2 - K ln 3` at `(K, S)`
(an explicit hypothesis), the smaller level count `r = min(#{h = 0}, #{h = 1})` satisfies
`θK - 2 < (2r + 1)((μ + 7/6) log₂ K + 2θ + 1 + 1/(3 ln 2) + (log₂ 5)/6 - log₂(3c))`. -/
theorem two_level_sparse_cycle {K S : ℕ} (hK : 1 ≤ K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {c μ : ℝ} (hc0 : 0 < c)
    (hΛ : c * (K : ℝ) ^ (-μ) ≤ S * Real.log 2 - K * Real.log 3) :
    Real.logb 2 3 * K - 2 <
      (2 * ((min ((range K).filter (fun i => h i = 0)).card
        ((range K).filter (fun i => h i = 1)).card : ℕ) : ℝ) + 1) *
        ((μ + 7 / 6) * Real.logb 2 K +
          (2 * Real.logb 2 3 + 1 + 1 / (3 * Real.log 2) + Real.logb 2 5 / 6 -
            Real.logb 2 (3 * c))) := by
  obtain ⟨z, hz, hKz, b, a, hlo, hhi, hlev⟩ :=
    exists_minCycle (L' := 1) hK hx hodd hinj hstep hh hhp he
  obtain ⟨hl, hr⟩ := hlev hh
  have key := two_level_sparse hz b a (by rw [hKz]; exact hlo) (by rw [hKz]; exact hhi) hc0
    (by rw [hKz]; exact hΛ)
  rw [hKz, hl, hr] at key
  exact key

end CollatzConjecture.LevelTemplateBridge
