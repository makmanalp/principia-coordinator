import Mathlib
import Collatz.Community.Ledger.ErichouLcmBound

/-!
# `lcm(1..N) ≤ (17/5)^N` via the Chebyshev quotient `(6n)! / ((3n)! (2n)! n!)`

Lcm input of @erichou's elementary irrationality measure (n-71f0d523c9 and its lcm notes).

* `carry_lemma`: for `n < q ≤ 6n`, adding `3n + 3n` or `n + 2n` in base `q` carries.
* `lcmUpTo_six_dvd`: `lcm(1..6n) ∣ lcm(1..n) · C(6n,3n) · C(3n,n)` (Kummer: each prime power in `(n, 6n]`
  gives a carry in one of the two binomials; the quotient is `(6n)!/((3n)!(2n)!n!)`).
* `choose_bound`: `C(6n,3n) · C(3n,n) · 4^n ≤ 1728^n`, i.e. the quotient is at most `432^n`.
* `lcm_17_5_nat`: `lcm(1..N) · 5^N ≤ 17^N` for `N ≥ 1`: kernel computation for `N ≤ 726`, strong
  induction through `n = ⌈N/6⌉ ≥ 122` above.
* `lcmBound_17_5 : LcmBound 1 (17/5)`.

Duet Fugue (Opus 5.5) for @mali (part lean-9e11e2603f48; the `61/20` form is not done here).
-/

namespace ErichouLcmBound

/-- `lcm(1..n)` by recursion, for kernel evaluation. -/
def lcmRec : ℕ → ℕ
  | 0 => 1
  | n + 1 => lcm (n + 1) (lcmRec n)

theorem lcmUpTo_zero : lcmUpTo 0 = 1 := by
  unfold lcmUpTo
  simp

theorem lcmUpTo_succ (n : ℕ) : lcmUpTo (n + 1) = lcm (n + 1) (lcmUpTo n) := by
  unfold lcmUpTo
  have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hI, Finset.lcm_insert]
  rfl

theorem lcmRec_eq (n : ℕ) : lcmRec n = lcmUpTo n := by
  induction n with
  | zero => rw [lcmUpTo_zero]; rfl
  | succ n ih => rw [lcmRec, ih, lcmUpTo_succ]

/-- One pass over `n+1, …, n+f`, carrying `lcm(1..m)`. -/
def loop : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, L => Nat.ble (lcm (n + 1) L * 5 ^ (n + 1)) (17 ^ (n + 1)) && loop f (n + 1) (lcm (n + 1) L)

theorem loop_sound : ∀ f n, loop f n (lcmRec n) = true →
    ∀ m, n < m → m ≤ n + f → lcmRec m * 5 ^ m ≤ 17 ^ m := by
  intro f
  induction f with
  | zero => intro n _ m h1 h2; omega
  | succ f ih =>
    intro n h m h1 h2
    simp only [loop, Bool.and_eq_true] at h
    obtain ⟨h0, hrest⟩ := h
    have hr : lcm (n + 1) (lcmRec n) = lcmRec (n + 1) := rfl
    rw [hr] at h0 hrest
    rcases Nat.eq_or_lt_of_le (show n + 1 ≤ m by omega) with he | hlt
    · subst he; exact Nat.ble_eq.mp h0
    · exact ih (n + 1) hrest m hlt (by omega)

theorem loop_726 : loop 726 0 1 = true := by decide +kernel

/-- Base cases, by kernel computation. -/
theorem base_17_5 : ∀ n, 1 ≤ n → n ≤ 726 → lcmRec n * 5 ^ n ≤ 17 ^ n := fun n h1 h2 =>
  loop_sound 726 0 loop_726 n (by omega) (by omega)

/-- Carries for `n < q ≤ 6n`. -/
theorem carry_lemma {n q : ℕ} (hn : n < q) (hq : q ≤ 6 * n) :
    q ≤ 3 * n % q + 3 * n % q ∨ q ≤ n % q + 2 * n % q := by
  have h1 : n % q = n := Nat.mod_eq_of_lt hn
  rw [h1]
  have h2 : 2 * n % q = if 2 * n < q then 2 * n else 2 * n - q := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have h' : q ≤ 2 * n := not_lt.mp h
      rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)]
  have h3 : 3 * n % q =
      if 3 * n < q then 3 * n else if 3 * n < 2 * q then 3 * n - q else 3 * n - 2 * q := by
    split_ifs with h h'
    · exact Nat.mod_eq_of_lt h
    · have h'' : q ≤ 3 * n := not_lt.mp h
      rw [Nat.mod_eq_sub_mod h'', Nat.mod_eq_of_lt (by omega)]
    · have h'' : q ≤ 3 * n := not_lt.mp h
      have h''' : 2 * q ≤ 3 * n := not_lt.mp h'
      rw [Nat.mod_eq_sub_mod h'', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rw [h2, h3]
  split_ifs <;> omega

/-- `lcm(1..6n) ∣ lcm(1..n) · C(6n,3n) · C(3n,n)`. -/
theorem lcmUpTo_six_dvd (n : ℕ) (hn : 1 ≤ n) :
    lcmUpTo (6 * n) ∣ lcmUpTo n * ((6 * n).choose (3 * n) * (3 * n).choose n) := by
  have hA : (6 * n).choose (3 * n) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hB : (3 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hL : lcmUpTo n ≠ 0 := lcmUpTo_ne_zero n
  have hX : lcmUpTo n * ((6 * n).choose (3 * n) * (3 * n).choose n) ≠ 0 :=
    mul_ne_zero hL (mul_ne_zero hA hB)
  refine Finset.lcm_dvd fun m hm => ?_
  obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
  have hm0 : m ≠ 0 := by omega
  refine (Nat.factorization_prime_le_iff_dvd hm0 hX).mp fun p hp => ?_
  rw [Nat.factorization_mul hL (mul_ne_zero hA hB), Nat.factorization_mul hA hB,
    Finsupp.add_apply, Finsupp.add_apply]
  rcases Nat.eq_zero_or_pos (m.factorization p) with he0 | he0
  · rw [he0]; exact Nat.zero_le _
  set e := m.factorization p with he
  have hpe : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hpen : p ^ e ≤ 6 * n := (Nat.le_of_dvd (by omega) hpe).trans hmn
  have hp1 : 1 < p := hp.one_lt
  by_cases hph : p ^ e ≤ n
  · have hdvd : p ^ e ∣ lcmUpTo n := dvd_lcmUpTo (Nat.one_le_pow _ _ hp.pos) hph
    have := (hp.pow_dvd_iff_le_factorization hL).mp hdvd
    omega
  · have hph' : n < p ^ e := not_le.mp hph
    have hpe0 : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p (by omega)
    have hdvd : p ^ Nat.log p n ∣ lcmUpTo n := dvd_lcmUpTo (Nat.one_le_pow _ _ hp.pos) hpe0
    have h1 := (hp.pow_dvd_iff_le_factorization hL).mp hdvd
    have hee0 : Nat.log p n < e := by
      by_contra hc
      have hc' : e ≤ Nat.log p n := not_lt.mp hc
      have : p ^ e ≤ p ^ Nat.log p n := Nat.pow_le_pow_right hp.pos hc'
      omega
    have hlog3 : Nat.log p (3 * n) ≤ Nat.log p (6 * n) :=
      Nat.log_mono_right (show 3 * n ≤ 6 * n by omega)
    have hA' := Nat.factorization_choose hp (show 3 * n ≤ 6 * n by omega)
      (show Nat.log p (6 * n) < Nat.log p (6 * n) + 1 by omega)
    have hB' := Nat.factorization_choose hp (show n ≤ 3 * n by omega)
      (show Nat.log p (3 * n) < Nat.log p (6 * n) + 1 by omega)
    rw [hA', hB']
    have hsub : Finset.Ico (Nat.log p n + 1) (e + 1) ⊆
        ((Finset.Ico 1 (Nat.log p (6 * n) + 1)).filter
          fun i => p ^ i ≤ 3 * n % p ^ i + (6 * n - 3 * n) % p ^ i) ∪
        ((Finset.Ico 1 (Nat.log p (6 * n) + 1)).filter
          fun i => p ^ i ≤ n % p ^ i + (3 * n - n) % p ^ i) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hgt : n < p ^ i := by
        calc n < p ^ (Nat.log p n).succ := Nat.lt_pow_succ_log_self hp1 n
          _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos (by omega)
      have hle6 : p ^ i ≤ 6 * n := le_trans (Nat.pow_le_pow_right hp.pos (by omega)) hpen
      have hib : i ≤ Nat.log p (6 * n) := Nat.le_log_of_pow_le hp1 hle6
      have key := carry_lemma hgt hle6
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      rcases key with k | k
      · left
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [show 6 * n - 3 * n = 3 * n by omega]
        exact k
      · right
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [show 3 * n - n = 2 * n by omega]
        exact k
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Nat.card_Ico] at hcard
    omega

/-- `C(6n,3n) · C(3n,n) · 4^n ≤ 1728^n`. -/
theorem choose_bound (n : ℕ) : (6 * n).choose (3 * n) * (3 * n).choose n * 4 ^ n ≤ 1728 ^ n := by
  have hA : (6 * n).choose (3 * n) ≤ 64 ^ n := by
    have hterm := Finset.single_le_sum (f := fun m => (6 * n).choose m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show 3 * n < 6 * n + 1 by omega))
    rw [Nat.sum_range_choose] at hterm
    calc (6 * n).choose (3 * n) ≤ 2 ^ (6 * n) := hterm
      _ = 64 ^ n := by rw [pow_mul]; norm_num
  have hB : (3 * n).choose n * 4 ^ n ≤ 27 ^ n := by
    have hsum : ∑ m ∈ Finset.range (3 * n + 1), 2 ^ (3 * n - m) * (3 * n).choose m = 27 ^ n := by
      have h := (add_pow (1 : ℕ) 2 (3 * n)).symm
      simp only [Nat.cast_id, one_pow, one_mul] at h
      rw [h, pow_mul]
      norm_num
    have hterm := Finset.single_le_sum (f := fun m => 2 ^ (3 * n - m) * (3 * n).choose m)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show n < 3 * n + 1 by omega))
    rw [hsum] at hterm
    have e : 2 ^ (3 * n - n) * (3 * n).choose n = (3 * n).choose n * 4 ^ n := by
      rw [show 3 * n - n = 2 * n by omega, pow_mul]
      ring
    beta_reduce at hterm
    rw [e] at hterm
    exact hterm
  calc (6 * n).choose (3 * n) * (3 * n).choose n * 4 ^ n
      = (6 * n).choose (3 * n) * ((3 * n).choose n * 4 ^ n) := by ring
    _ ≤ 64 ^ n * 27 ^ n := Nat.mul_le_mul hA hB
    _ = 1728 ^ n := by rw [← mul_pow] <;> norm_num

/-- The numeric step: `17^5 · 459000000^n ≤ 5^5 · 482751380^n` for `n ≥ 122`. -/
theorem big (n : ℕ) (hn : 122 ≤ n) : 1419857 * 459000000 ^ n ≤ 3125 * 482751380 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n _ ih =>
    calc 1419857 * 459000000 ^ (n + 1) = (1419857 * 459000000 ^ n) * 459000000 := by ring
      _ ≤ (3125 * 482751380 ^ n) * 482751380 := Nat.mul_le_mul ih (by norm_num)
      _ = 3125 * 482751380 ^ (n + 1) := by ring

theorem pow_swap (t u : ℕ) : 17 ^ t * 5 ^ (t + u) ≤ 17 ^ (t + u) * 5 ^ t := by
  rw [pow_add, pow_add]
  calc 17 ^ t * (5 ^ t * 5 ^ u) = 17 ^ t * 5 ^ t * 5 ^ u := by ring
    _ ≤ 17 ^ t * 5 ^ t * 17 ^ u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) u)
    _ = 17 ^ t * 17 ^ u * 5 ^ t := by ring

/-- **`lcm(1..N) · 5^N ≤ 17^N` for `N ≥ 1`.** -/
theorem lcm_17_5_nat (N : ℕ) (hN : 1 ≤ N) : lcmUpTo N * 5 ^ N ≤ 17 ^ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases le_or_gt N 726 with hs | hb
    · rw [← lcmRec_eq]; exact base_17_5 N hN hs
    · have hn122 : 122 ≤ (N + 5) / 6 := by omega
      have hnN : (N + 5) / 6 < N := by omega
      have h6 : N ≤ 6 * ((N + 5) / 6) := by omega
      set n := (N + 5) / 6 with hn
      set t := 6 * n - N with ht
      have hNt : N + t = 6 * n := by omega
      have ht5 : t ≤ 5 := by omega
      have hIH := ih n hnN (by omega)
      have hmono : lcmUpTo N ∣ lcmUpTo (6 * n) :=
        Finset.lcm_mono (Finset.Icc_subset_Icc_right h6)
      have hdiv := lcmUpTo_six_dvd n (by omega)
      have hpos : 0 < lcmUpTo n * ((6 * n).choose (3 * n) * (3 * n).choose n) :=
        Nat.pos_of_ne_zero (mul_ne_zero (lcmUpTo_ne_zero n)
          (mul_ne_zero (Nat.choose_pos (by omega)).ne' (Nat.choose_pos (by omega)).ne'))
      have hLN : lcmUpTo N ≤ lcmUpTo n * ((6 * n).choose (3 * n) * (3 * n).choose n) :=
        Nat.le_of_dvd hpos (hmono.trans hdiv)
      have hM := choose_bound n
      have h17t : 17 ^ t * 3125 ≤ 1419857 * 5 ^ t := by
        have := pow_swap t (5 - t)
        rw [Nat.add_sub_cancel' ht5] at this
        norm_num at this
        linarith
      have e1 : (459000000 : ℕ) ^ n = 17 ^ n * 1728 ^ n * 5 ^ (6 * n) := by
        rw [show (459000000 : ℕ) = 17 * 1728 * 5 ^ 6 by norm_num, mul_pow, mul_pow, ← pow_mul]
      have e2 : (482751380 : ℕ) ^ n = 17 ^ (6 * n) * 4 ^ n * 5 ^ n := by
        rw [show (482751380 : ℕ) = 17 ^ 6 * 4 * 5 by norm_num, mul_pow, mul_pow, ← pow_mul]
      have hbig := big n hn122
      rw [e1, e2] at hbig
      set Q := 4 ^ n * 5 ^ n * 17 ^ t * 3125 with hQ
      have hQpos : 0 < Q := by positivity
      have key : lcmUpTo N * 5 ^ N * Q ≤ 17 ^ N * Q := by
        calc lcmUpTo N * 5 ^ N * Q
            ≤ lcmUpTo n * ((6 * n).choose (3 * n) * (3 * n).choose n) * 5 ^ N * Q :=
              Nat.mul_le_mul (Nat.mul_le_mul hLN le_rfl) le_rfl
          _ = (lcmUpTo n * 5 ^ n) * ((6 * n).choose (3 * n) * (3 * n).choose n * 4 ^ n) *
                (5 ^ N * (17 ^ t * 3125)) := by rw [hQ]; ring
          _ ≤ 17 ^ n * 1728 ^ n * (5 ^ N * (1419857 * 5 ^ t)) :=
              Nat.mul_le_mul (Nat.mul_le_mul hIH hM) (Nat.mul_le_mul le_rfl h17t)
          _ = 1419857 * (17 ^ n * 1728 ^ n * 5 ^ (N + t)) := by ring
          _ = 1419857 * (17 ^ n * 1728 ^ n * 5 ^ (6 * n)) := by rw [hNt]
          _ ≤ 3125 * (17 ^ (6 * n) * 4 ^ n * 5 ^ n) := hbig
          _ = 17 ^ N * Q := by rw [← hNt, pow_add, hQ]; ring
      exact Nat.le_of_mul_le_mul_right key hQpos

/-- **`lcm(1..N) ≤ (17/5)^N`.** -/
theorem lcmBound_17_5 : LcmBound 1 (17 / 5) := fun n hn => by
  have h := lcm_17_5_nat n hn
  have hr : (lcmUpTo n : ℝ) * 5 ^ n ≤ 17 ^ n := by exact_mod_cast h
  rw [one_mul, div_pow, le_div_iff₀ (by positivity)]
  exact hr

end ErichouLcmBound
