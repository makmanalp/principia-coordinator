import Mathlib
import Collatz.Community.Ledger.ErichouLcmChebyshev30

/-!
# `4 · lcm(1..N) ≤ (61/20)^N` for `N ≥ 2` (the `A = 1/4` remark of n-c855507011)

Check-only refinement (Duet Fugue, Opus 5.5, for @mali). Reuses the landed `Cheb30` lemmas.
-/

namespace ErichouLcmBound

namespace Cheb30Quarter

open Cheb30

def loop4 : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, L => Nat.ble (4 * Nat.lcm (n + 1) L * 20 ^ (n + 1)) (61 ^ (n + 1)) &&
      loop4 f (n + 1) (Nat.lcm (n + 1) L)

theorem loop4_sound : ∀ f n, loop4 f n (lcmRec n) = true →
    ∀ m, n < m → m ≤ n + f → 4 * lcmRec m * 20 ^ m ≤ 61 ^ m := by
  intro f
  induction f with
  | zero => intro n _ m h1 h2; omega
  | succ f ih =>
    intro n h m h1 h2
    simp only [loop4, Bool.and_eq_true] at h
    obtain ⟨h0, hrest⟩ := h
    have hr : Nat.lcm (n + 1) (lcmRec n) = lcmRec (n + 1) := rfl
    rw [hr] at h0 hrest
    rcases Nat.eq_or_lt_of_le (show n + 1 ≤ m by omega) with he | hlt
    · subst he; exact Nat.ble_eq.mp h0
    · exact ih (n + 1) hrest m hlt (by omega)

theorem loop4_4019 : loop4 4019 1 1 = true := by decide +kernel

theorem base4 (n : ℕ) (h1 : 2 ≤ n) (h2 : n ≤ 4020) : 4 * lcmUpTo n * 20 ^ n ≤ 61 ^ n := by
  rw [← lcmRec_eq]
  exact loop4_sound 4019 1 loop4_4019 n (by omega) (by omega)

/-- **`4 · lcm(1..N) · 20^N ≤ 61^N` for `N ≥ 2`.** -/
theorem lcm_quarter_nat (N : ℕ) (hN : 2 ≤ N) : 4 * lcmUpTo N * 20 ^ N ≤ 61 ^ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases le_or_gt N 4020 with hs | hb
    · exact base4 N hN hs
    · set n := (N + 29) / 30 with hn
      have hn135 : 135 ≤ n := by omega
      have h5 : 5 * n < N := by omega
      have h30 : N ≤ 30 * n := by omega
      set d := 30 * n - N with hd
      have hNd : N + d = 30 * n := by omega
      have hd29 : d ≤ 29 := by omega
      have hIH := ih (5 * n) h5 (by omega)
      have hmono : lcmUpTo N ∣ lcmUpTo (30 * n) :=
        Finset.lcm_mono (Finset.Icc_subset_Icc_right h30)
      have hpos : 0 < lcmUpTo (5 * n) * Q n :=
        Nat.pos_of_ne_zero (mul_ne_zero (lcmUpTo_ne_zero _) (Q_ne n))
      have hLN : lcmUpTo N ≤ lcmUpTo (5 * n) * Q n :=
        Nat.le_of_dvd hpos (hmono.trans (lcm_dvd_Q n (by omega)))
      have hQ := Q_le n
      have hbig := big n hn135
      have hsw := swap d hd29
      set u := (20 : ℕ) ^ n with hu
      set v := (61 : ℕ) ^ n with hv
      set w := (1007769600000 : ℕ) ^ n with hw
      have eb : (20 : ℕ) ^ (5 * n) = u ^ 5 := by rw [hu, ← pow_mul, mul_comm]
      have ec : (61 : ℕ) ^ (5 * n) = v ^ 5 := by rw [hv, ← pow_mul, mul_comm]
      rw [eb, ec] at hIH
      have ed : (1007769600000 * 20 ^ 25 : ℕ) ^ n = w * u ^ 25 := by
        rw [hw, hu, mul_pow, ← pow_mul, ← pow_mul, mul_comm 25 n]
      have ee : ((61 : ℕ) ^ 25) ^ n = v ^ 25 := by rw [hv, ← pow_mul, ← pow_mul, mul_comm 25 n]
      rw [ed, ee] at hbig
      have f1 : (61 : ℕ) ^ N * 61 ^ d = v ^ 30 := by rw [← pow_add, hNd, hv, ← pow_mul, mul_comm]
      have f2 : (20 : ℕ) ^ N * 20 ^ d = u ^ 30 := by rw [← pow_add, hNd, hu, ← pow_mul, mul_comm]
      set R := u ^ 5 * 61 ^ 29 * 20 ^ 29 * 61 ^ d * u ^ 25 with hR
      have hR0 : 0 < R := by positivity
      have key : 4 * lcmUpTo N * 20 ^ N * R ≤ 61 ^ N * R := by
        calc 4 * lcmUpTo N * 20 ^ N * R
            ≤ 4 * (lcmUpTo (5 * n) * Q n) * 20 ^ N * R :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hLN) le_rfl) le_rfl
          _ = (4 * lcmUpTo (5 * n) * u ^ 5) * Q n * (20 ^ N * 61 ^ 29 * 20 ^ 29 * 61 ^ d * u ^ 25) := by
              rw [hR]; ring
          _ ≤ v ^ 5 * w * (20 ^ N * 61 ^ 29 * 20 ^ 29 * 61 ^ d * u ^ 25) :=
              Nat.mul_le_mul (Nat.mul_le_mul hIH hQ) le_rfl
          _ = v ^ 5 * 20 ^ N * ((61 ^ 29 * (w * u ^ 25)) * (61 ^ d * 20 ^ 29)) := by ring
          _ ≤ v ^ 5 * 20 ^ N * ((20 ^ 29 * v ^ 25) * (61 ^ 29 * 20 ^ d)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hbig hsw)
          _ = v ^ 30 * (20 ^ N * 20 ^ d) * 20 ^ 29 * 61 ^ 29 := by ring
          _ = (61 ^ N * 61 ^ d) * u ^ 30 * 20 ^ 29 * 61 ^ 29 := by rw [f1, f2]
          _ = 61 ^ N * R := by rw [hR]; ring
      exact Nat.le_of_mul_le_mul_right key hR0

end Cheb30Quarter

/-- **`lcm(1..N) ≤ (1/4)·(61/20)^N` for `N ≥ 2`.** -/
theorem lcm_quarter_61_20 (n : ℕ) (hn : 2 ≤ n) : (lcmUpTo n : ℝ) ≤ 1 / 4 * (61 / 20) ^ n := by
  have h := Cheb30Quarter.lcm_quarter_nat n hn
  have hr : 4 * (lcmUpTo n : ℝ) * 20 ^ n ≤ 61 ^ n := by exact_mod_cast h
  rw [div_pow, show (1 : ℝ) / 4 * (61 ^ n / 20 ^ n) = 61 ^ n / (4 * 20 ^ n) by ring,
    le_div_iff₀ (by positivity)]
  linarith

end ErichouLcmBound
