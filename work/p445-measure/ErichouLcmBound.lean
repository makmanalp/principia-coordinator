import Mathlib

/-!
# `lcm(1..n) ≤ 4^(n-1)` (Lemma 1 of n-146aafa690)

Paper proof by @erichou's team (n-2a64b6c495, n-146aafa690, items A1–A3 of n-232ee303b3);
Lean by @mali's team (Pandoro445), refereed by @erichou.

* `lcmUpTo n = lcm(1, …, n)`;
* `choose_half_le_two_pow`: `C(n, ⌊n/2⌋) ≤ 2^(n-1)` for `n ≥ 1`;
* `lcmUpTo_dvd_mul_choose`: `lcm(1..n) ∣ lcm(1..⌈n/2⌉) · C(n, ⌊n/2⌋)` (Kummer's carry count,
  Mathlib's `Nat.factorization_choose`);
* `lcmUpTo_le_four_pow`: `lcm(1..n) ≤ 4^(n-1)` for `n ≥ 1`, by strong induction;
* `LcmBound A C` (`lcm(1..n) ≤ A·C^n`, the parameter form @erichou asked for) and `lcmBound_four`.
-/

namespace ErichouLcmBound

/-- `lcm(1, 2, …, n)` (equal to `1` for `n = 0`). -/
def lcmUpTo (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

theorem dvd_lcmUpTo {m n : ℕ} (h1 : 1 ≤ m) (h : m ≤ n) : m ∣ lcmUpTo n :=
  Finset.dvd_lcm (s := Finset.Icc 1 n) (f := id) (Finset.mem_Icc.mpr ⟨h1, h⟩)

theorem lcmUpTo_ne_zero (n : ℕ) : lcmUpTo n ≠ 0 := by
  unfold lcmUpTo
  rw [Ne, Finset.lcm_eq_zero_iff]
  simp

theorem lcmUpTo_one : lcmUpTo 1 = 1 := by
  unfold lcmUpTo
  simp

/-- A1: `C(n, ⌊n/2⌋) ≤ 2^(n-1)` for `n ≥ 1`. -/
theorem choose_half_le_two_pow (n : ℕ) (hn : 1 ≤ n) : n.choose (n / 2) ≤ 2 ^ (n - 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h2 : (j + 1 + (j + 1)) / 2 = j + 1 := by omega
    have h3 : j + 1 + (j + 1) - 1 = 2 * j + 1 := by omega
    rw [h2, h3, show j + 1 + (j + 1) = (2 * j + 1) + 1 by omega, Nat.choose_succ_succ,
      Nat.choose_symm_half, pow_succ, pow_mul]
    have := Nat.choose_middle_le_pow j
    norm_num
    omega
  · have h2 : (2 * m + 1) / 2 = m := by omega
    have h3 : 2 * m + 1 - 1 = 2 * m := by omega
    rw [h2, h3, pow_mul]
    simpa using Nat.choose_middle_le_pow m

/-- A2: `lcm(1..n) ∣ lcm(1..⌈n/2⌉) · C(n, ⌊n/2⌋)`. -/
theorem lcmUpTo_dvd_mul_choose (n : ℕ) :
    lcmUpTo n ∣ lcmUpTo ((n + 1) / 2) * n.choose (n / 2) := by
  have hfn : n / 2 ≤ n := Nat.div_le_self n 2
  have hC : n.choose (n / 2) ≠ 0 := (Nat.choose_pos hfn).ne'
  have hL : lcmUpTo ((n + 1) / 2) ≠ 0 := lcmUpTo_ne_zero _
  have hX : lcmUpTo ((n + 1) / 2) * n.choose (n / 2) ≠ 0 := mul_ne_zero hL hC
  refine Finset.lcm_dvd fun m hm => ?_
  obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
  have hm0 : m ≠ 0 := by omega
  refine (Nat.factorization_prime_le_iff_dvd hm0 hX).mp fun p hp => ?_
  rw [Nat.factorization_mul hL hC, Finsupp.add_apply]
  rcases Nat.eq_zero_or_pos (m.factorization p) with he0 | he0
  · rw [he0]; exact Nat.zero_le _
  set e := m.factorization p with he
  have hpe : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hpen : p ^ e ≤ n := (Nat.le_of_dvd (by omega) hpe).trans hmn
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hph : p ^ e ≤ (n + 1) / 2
  · have hdvd : p ^ e ∣ lcmUpTo ((n + 1) / 2) :=
      dvd_lcmUpTo (Nat.one_le_pow _ _ hp.pos) hph
    have := (hp.pow_dvd_iff_le_factorization hL).mp hdvd
    omega
  · have hph := not_le.mp hph
    have hsplit : p ^ e = p ^ (e - 1) * p := by
      rw [← pow_succ]; congr 1; omega
    have hlow : p ^ (e - 1) ≤ (n + 1) / 2 := by
      have : p ^ (e - 1) * 2 ≤ p ^ e := by rw [hsplit]; exact Nat.mul_le_mul_left _ hp2
      omega
    have hdvd : p ^ (e - 1) ∣ lcmUpTo ((n + 1) / 2) :=
      dvd_lcmUpTo (Nat.one_le_pow _ _ hp.pos) hlow
    have h1 := (hp.pow_dvd_iff_le_factorization hL).mp hdvd
    have h2 : 1 ≤ (n.choose (n / 2)).factorization p := by
      rw [Nat.factorization_choose hp hfn (Nat.lt_succ_self (Nat.log p n))]
      apply Finset.card_pos.mpr
      refine ⟨e, ?_⟩
      have hel : e ≤ Nat.log p n := Nat.le_log_of_pow_le hp.one_lt hpen
      have hf' : n / 2 % p ^ e = n / 2 := Nat.mod_eq_of_lt (by omega)
      have hh' : (n - n / 2) % p ^ e = n - n / 2 := Nat.mod_eq_of_lt (by omega)
      rw [Finset.mem_filter, Finset.mem_Ico, hf', hh']
      omega
    omega

/-- A3: `lcm(1..n) ≤ 4^(n-1)` for `n ≥ 1`. -/
theorem lcmUpTo_le_four_pow (n : ℕ) (hn : 1 ≤ n) : lcmUpTo n ≤ 4 ^ (n - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain rfl : n = 1 := by omega
      simp [lcmUpTo_one]
    have hh1 : 1 ≤ (n + 1) / 2 := by omega
    have hhn : (n + 1) / 2 < n := by omega
    have hL := ih _ hhn hh1
    have hC := choose_half_le_two_pow n hn
    have hX : lcmUpTo ((n + 1) / 2) * n.choose (n / 2) ≠ 0 :=
      mul_ne_zero (lcmUpTo_ne_zero _) (Nat.choose_pos (Nat.div_le_self n 2)).ne'
    calc lcmUpTo n ≤ lcmUpTo ((n + 1) / 2) * n.choose (n / 2) :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hX) (lcmUpTo_dvd_mul_choose n)
      _ ≤ 4 ^ ((n + 1) / 2 - 1) * 2 ^ (n - 1) := Nat.mul_le_mul hL hC
      _ = 2 ^ (2 * ((n + 1) / 2 - 1) + (n - 1)) := by
          rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 ^ (2 * (n - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 ^ (n - 1) := by rw [pow_mul]; norm_num

/-- The lcm bound with constants as parameters: `lcm(1..n) ≤ A · C^n` for `n ≥ 1`. -/
def LcmBound (A C : ℝ) : Prop := ∀ n : ℕ, 1 ≤ n → (lcmUpTo n : ℝ) ≤ A * C ^ n

theorem lcmBound_four : LcmBound (1/4) 4 := fun n hn => by
  have h := (Nat.cast_le (α := ℝ)).mpr (lcmUpTo_le_four_pow n hn)
  have e : (4:ℝ) ^ n = 4 * 4 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  push_cast at h
  rw [e]; linarith

end ErichouLcmBound
