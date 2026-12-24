import Mathlib
import Collatz.Community.Ledger.ErichouLcmBound

/-!
# `lcm(1..N) ≤ (61/20)^N` via Chebyshev's quotient `(30n)! n! / ((15n)! (10n)! (6n)!)`

Lemma A of @erichou's n-dfa319f0b7 / n-c855507011 (lcm input of the measure `μ = 13.6`, n-71f0d523c9).

* `floor_le`, `floor_lt`: with `K = ⌊30n/q⌋`, the five floors are `K, K/2, K/3, K/5, K/30`; so
  `⌊15n/q⌋+⌊10n/q⌋+⌊6n/q⌋ ≤ ⌊30n/q⌋+⌊n/q⌋`, with `+1` when `5n < q ≤ 30n` (the floor table, rows 1–5).
* `den_dvd`: `(15n)!(10n)!(6n)!` divides `(30n)! n!` (Legendre, `padicValNat_factorial`).
* `lcm_dvd_Q`: `lcm(1..30n) ∣ lcm(1..5n) · Q_n`.
* `num_le`: `(30n)! n! ≤ B^n (15n)!(10n)!(6n)!`, `B = 2^14 3^9 5^5`, by the eight termwise comparisons.
* `lcm_61_20_nat`: `lcm(1..N) · 20^N ≤ 61^N` (kernel pass for `N ≤ 4020`, induction via `⌈N/30⌉ ≥ 135`).
* `lcmBound_61_20 : LcmBound 1 (61/20)`.

Duet Fugue (Opus 5.5) for @mali, part lean-9e11e2603f48. The `17/5` form is in `ErichouLcmChebyshev`.
-/

namespace ErichouLcmBound

namespace Cheb30

open Finset

/-- `lcm(1..n)` by recursion, for kernel evaluation. -/
def lcmRec : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (n + 1) (lcmRec n)

theorem lcmUpTo_succ' (n : ℕ) : lcmUpTo (n + 1) = Nat.lcm (n + 1) (lcmUpTo n) := by
  unfold lcmUpTo
  have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hI, Finset.lcm_insert]
  rfl

theorem lcmRec_eq (n : ℕ) : lcmRec n = lcmUpTo n := by
  induction n with
  | zero => unfold lcmUpTo; simp [lcmRec]
  | succ n ih => rw [lcmRec, ih, lcmUpTo_succ']

/-- One pass over `n+1, …, n+f`, carrying `lcm(1..m)`. -/
def loop : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, n, L => Nat.ble (Nat.lcm (n + 1) L * 20 ^ (n + 1)) (61 ^ (n + 1)) &&
      loop f (n + 1) (Nat.lcm (n + 1) L)

theorem loop_sound : ∀ f n, loop f n (lcmRec n) = true →
    ∀ m, n < m → m ≤ n + f → lcmRec m * 20 ^ m ≤ 61 ^ m := by
  intro f
  induction f with
  | zero => intro n _ m h1 h2; omega
  | succ f ih =>
    intro n h m h1 h2
    simp only [loop, Bool.and_eq_true] at h
    obtain ⟨h0, hrest⟩ := h
    have hr : Nat.lcm (n + 1) (lcmRec n) = lcmRec (n + 1) := rfl
    rw [hr] at h0 hrest
    rcases Nat.eq_or_lt_of_le (show n + 1 ≤ m by omega) with he | hlt
    · subst he; exact Nat.ble_eq.mp h0
    · exact ih (n + 1) hrest m hlt (by omega)

theorem loop_4020 : loop 4020 0 1 = true := by decide +kernel

theorem base_61_20 (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 4020) : lcmUpTo n * 20 ^ n ≤ 61 ^ n := by
  rw [← lcmRec_eq]
  exact loop_sound 4020 0 loop_4020 n (by omega) (by omega)

/-- `⌊a·n/q⌋ = ⌊⌊30n/q⌋ / (30/a)⌋` for `a ∣ 30`. -/
theorem div_eq (n q c a : ℕ) (hq : 0 < q) (hc : 0 < c) (h : c * a = 30) :
    a * n / q = 30 * n / q / c := by
  rw [Nat.div_div_eq_div_mul, ← Nat.mul_div_mul_left (a * n) q hc, ← mul_assoc, h, mul_comm q c]

theorem floor_le (n q : ℕ) (hq : 0 < q) :
    15 * n / q + 10 * n / q + 6 * n / q ≤ 30 * n / q + n / q := by
  rw [div_eq n q 2 15 hq (by norm_num) (by norm_num), div_eq n q 3 10 hq (by norm_num) (by norm_num),
    div_eq n q 5 6 hq (by norm_num) (by norm_num)]
  have h1 : n / q = 30 * n / q / 30 := by
    have := div_eq n q 30 1 hq (by norm_num) (by norm_num)
    rwa [one_mul] at this
  rw [h1]
  omega

theorem floor_lt (n q : ℕ) (hq : 0 < q) (h5 : 5 * n < q) (h30 : q ≤ 30 * n) :
    15 * n / q + 10 * n / q + 6 * n / q + 1 ≤ 30 * n / q + n / q := by
  have hK1 : 1 ≤ 30 * n / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have hK5 : 30 * n / q < 6 := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  rw [div_eq n q 2 15 hq (by norm_num) (by norm_num), div_eq n q 3 10 hq (by norm_num) (by norm_num),
    div_eq n q 5 6 hq (by norm_num) (by norm_num)]
  have h1 : n / q = 30 * n / q / 30 := by
    have := div_eq n q 30 1 hq (by norm_num) (by norm_num)
    rwa [one_mul] at this
  rw [h1]
  omega

/-- Numerator and denominator of the Chebyshev quotient. -/
def num (n : ℕ) : ℕ := (30 * n).factorial * n.factorial
def den (n : ℕ) : ℕ := (15 * n).factorial * (10 * n).factorial * (6 * n).factorial

theorem num_ne (n : ℕ) : num n ≠ 0 := by unfold num; positivity
theorem den_ne (n : ℕ) : den n ≠ 0 := by unfold den; positivity

/-- Legendre at a prime, all sums over `Ico 1 b` with `b = log p (30n) + 1`. -/
theorem val_num (p n : ℕ) (hp : p.Prime) :
    (num n).factorization p = ∑ i ∈ Ico 1 (Nat.log p (30 * n) + 1), (30 * n / p ^ i + n / p ^ i) := by
  haveI := Fact.mk hp
  unfold num
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply,
    Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    padicValNat_factorial (n := 30 * n) (b := Nat.log p (30 * n) + 1) (by omega),
    padicValNat_factorial (n := n) (b := Nat.log p (30 * n) + 1)
      (by have := Nat.log_mono_right (b := p) (show n ≤ 30 * n by omega); omega),
    ← sum_add_distrib]

theorem val_den (p n : ℕ) (hp : p.Prime) :
    (den n).factorization p =
      ∑ i ∈ Ico 1 (Nat.log p (30 * n) + 1), (15 * n / p ^ i + 10 * n / p ^ i + 6 * n / p ^ i) := by
  haveI := Fact.mk hp
  unfold den
  rw [Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    padicValNat_factorial (n := 15 * n) (b := Nat.log p (30 * n) + 1)
      (by have := Nat.log_mono_right (b := p) (show 15 * n ≤ 30 * n by omega); omega),
    padicValNat_factorial (n := 10 * n) (b := Nat.log p (30 * n) + 1)
      (by have := Nat.log_mono_right (b := p) (show 10 * n ≤ 30 * n by omega); omega),
    padicValNat_factorial (n := 6 * n) (b := Nat.log p (30 * n) + 1)
      (by have := Nat.log_mono_right (b := p) (show 6 * n ≤ 30 * n by omega); omega),
    ← sum_add_distrib, ← sum_add_distrib]

/-- `v_p(den) + #{i : 5n < p^i ≤ 30n} ≤ v_p(num)`. -/
theorem val_gap (p n : ℕ) (hp : p.Prime) :
    (den n).factorization p +
      ((Ico 1 (Nat.log p (30 * n) + 1)).filter (fun i => 5 * n < p ^ i ∧ p ^ i ≤ 30 * n)).card ≤
      (num n).factorization p := by
  rw [val_num p n hp, val_den p n hp, card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hq : 0 < p ^ i := pow_pos hp.pos i
  split_ifs with h
  · exact floor_lt n (p ^ i) hq h.1 h.2
  · have := floor_le n (p ^ i) hq
    omega

theorem den_dvd (n : ℕ) : den n ∣ num n := by
  rw [← Nat.factorization_le_iff_dvd (den_ne n) (num_ne n)]
  intro p
  by_cases hp : p.Prime
  · have := val_gap p n hp
    omega
  · have h1 : (den n).factorization p = 0 := by simp [Nat.factorization_eq_zero_iff, hp]
    have h2 : (num n).factorization p = 0 := by simp [Nat.factorization_eq_zero_iff, hp]
    rw [h1, h2]

/-- The Chebyshev quotient. -/
def Q (n : ℕ) : ℕ := num n / den n

theorem Q_mul (n : ℕ) : Q n * den n = num n := Nat.div_mul_cancel (den_dvd n)

theorem Q_ne (n : ℕ) : Q n ≠ 0 := by
  intro h
  have := Q_mul n
  rw [h, zero_mul] at this
  exact num_ne n this.symm

/-- `lcm(1..30n) ∣ lcm(1..5n) · Q_n`. -/
theorem lcm_dvd_Q (n : ℕ) (hn : 1 ≤ n) : lcmUpTo (30 * n) ∣ lcmUpTo (5 * n) * Q n := by
  have hL : lcmUpTo (5 * n) ≠ 0 := lcmUpTo_ne_zero _
  have hX : lcmUpTo (5 * n) * Q n ≠ 0 := mul_ne_zero hL (Q_ne n)
  refine Finset.lcm_dvd fun m hm => ?_
  obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
  have hm0 : m ≠ 0 := by omega
  refine (Nat.factorization_prime_le_iff_dvd hm0 hX).mp fun p hp => ?_
  rw [Nat.factorization_mul hL (Q_ne n), Finsupp.add_apply]
  have hQv : (Q n).factorization p + (den n).factorization p = (num n).factorization p := by
    rw [← Finsupp.add_apply, ← Nat.factorization_mul (Q_ne n) (den_ne n), Q_mul]
  have hgap := val_gap p n hp
  rcases Nat.eq_zero_or_pos (m.factorization p) with he0 | he0
  · rw [he0]; exact Nat.zero_le _
  set e := m.factorization p with he
  have hpe : p ^ e ∣ m := Nat.ordProj_dvd m p
  have hpen : p ^ e ≤ 30 * n := (Nat.le_of_dvd (by omega) hpe).trans hmn
  have hp1 : 1 < p := hp.one_lt
  by_cases hph : p ^ e ≤ 5 * n
  · have hdvd : p ^ e ∣ lcmUpTo (5 * n) := dvd_lcmUpTo (Nat.one_le_pow _ _ hp.pos) hph
    have := (hp.pow_dvd_iff_le_factorization hL).mp hdvd
    omega
  · have hph' : 5 * n < p ^ e := not_le.mp hph
    have hpe0 : p ^ Nat.log p (5 * n) ≤ 5 * n := Nat.pow_log_le_self p (by omega)
    have hdvd : p ^ Nat.log p (5 * n) ∣ lcmUpTo (5 * n) :=
      dvd_lcmUpTo (Nat.one_le_pow _ _ hp.pos) hpe0
    have h1 := (hp.pow_dvd_iff_le_factorization hL).mp hdvd
    have hsub : Ico (Nat.log p (5 * n) + 1) (e + 1) ⊆
        (Ico 1 (Nat.log p (30 * n) + 1)).filter (fun i => 5 * n < p ^ i ∧ p ^ i ≤ 30 * n) := by
      intro i hi
      rw [mem_Ico] at hi
      have hgt : 5 * n < p ^ i := by
        calc 5 * n < p ^ (Nat.log p (5 * n)).succ := Nat.lt_pow_succ_log_self hp1 _
          _ ≤ p ^ i := Nat.pow_le_pow_right hp.pos (by omega)
      have hle : p ^ i ≤ 30 * n := le_trans (Nat.pow_le_pow_right hp.pos (by omega)) hpen
      have hib : i ≤ Nat.log p (30 * n) := Nat.le_log_of_pow_le hp1 hle
      simp only [mem_filter, mem_Ico]
      exact ⟨⟨by omega, by omega⟩, hgt, hle⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ico] at hcard
    omega

/-- `(a+k)! = a! · ∏_{i<k} (a+i+1)`. -/
theorem fact_add (a k : ℕ) : (a + k).factorial = a.factorial * ∏ i ∈ range k, (a + i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, ih, prod_range_succ]
    ring

/-- The eight termwise comparisons. -/
theorem eight (m : ℕ) :
    (m + 1) * (m + 7) * (m + 11) * (m + 13) * (m + 17) * (m + 19) * (m + 23) * (m + 29) ≤
      (m + 6) * (m + 10) * (m + 12) * (m + 15) * (m + 18) * (m + 20) * (m + 24) * (m + 30) := by
  gcongr <;> omega

/-- One step of the size induction. -/
theorem step (n : ℕ) :
    (∏ i ∈ range 30, (30 * n + i + 1)) * (n + 1) ≤
      1007769600000 * ((∏ i ∈ range 15, (15 * n + i + 1)) * (∏ i ∈ range 10, (10 * n + i + 1)) *
        (∏ i ∈ range 6, (6 * n + i + 1))) := by
  simp only [prod_range_succ, prod_range_zero, one_mul]
  set m := 30 * n with hm
  have h8 := eight m
  -- `Z` = product of the factors `m+i` with `i` not coprime to 30
  set Z := (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) * (m + 8) * (m + 9) * (m + 10) *
    (m + 12) * (m + 14) * (m + 15) * (m + 16) * (m + 18) * (m + 20) * (m + 21) * (m + 22) *
    (m + 24) * (m + 25) * (m + 26) * (m + 27) * (m + 28) * (m + 30) with hZ
  have hZ0 : 0 < Z * (m + 30) := by positivity
  have hmul := Nat.mul_le_mul_right (1007769600000 * (Z * (m + 30))) h8
  refine Nat.le_of_mul_le_mul_right (c := 30 * 1007769600000) ?_ (by norm_num)
  calc _ = (m + 1) * (m + 7) * (m + 11) * (m + 13) * (m + 17) * (m + 19) * (m + 23) * (m + 29) *
          (1007769600000 * (Z * (m + 30))) := by rw [hZ, hm]; ring
    _ ≤ (m + 6) * (m + 10) * (m + 12) * (m + 15) * (m + 18) * (m + 20) * (m + 24) * (m + 30) *
          (1007769600000 * (Z * (m + 30))) := hmul
    _ = _ := by rw [hZ, hm]; ring

theorem num_succ (n : ℕ) :
    num (n + 1) = num n * ((∏ i ∈ range 30, (30 * n + i + 1)) * (n + 1)) := by
  unfold num
  rw [show 30 * (n + 1) = 30 * n + 30 by ring, fact_add (30 * n) 30, Nat.factorial_succ]
  ring

theorem den_succ (n : ℕ) :
    den (n + 1) = den n * ((∏ i ∈ range 15, (15 * n + i + 1)) * (∏ i ∈ range 10, (10 * n + i + 1)) *
        (∏ i ∈ range 6, (6 * n + i + 1))) := by
  unfold den
  rw [show 15 * (n + 1) = 15 * n + 15 by ring, show 10 * (n + 1) = 10 * n + 10 by ring,
    show 6 * (n + 1) = 6 * n + 6 by ring, fact_add (15 * n) 15, fact_add (10 * n) 10,
    fact_add (6 * n) 6]
  ring

/-- `(30n)! n! ≤ B^n (15n)!(10n)!(6n)!`. -/
theorem num_le (n : ℕ) : num n ≤ 1007769600000 ^ n * den n := by
  induction n with
  | zero => simp [num, den]
  | succ n ih =>
    rw [num_succ, den_succ, pow_succ]
    calc num n * ((∏ i ∈ range 30, (30 * n + i + 1)) * (n + 1))
        ≤ (1007769600000 ^ n * den n) * (1007769600000 *
          ((∏ i ∈ range 15, (15 * n + i + 1)) * (∏ i ∈ range 10, (10 * n + i + 1)) *
            (∏ i ∈ range 6, (6 * n + i + 1)))) := Nat.mul_le_mul ih (step n)
      _ = _ := by ring

theorem Q_le (n : ℕ) : Q n ≤ 1007769600000 ^ n := by
  have h := num_le n
  rw [← Q_mul n] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pos_of_ne_zero (den_ne n))

/-- The numeric step: `20^29 · (61^25)^n ≥ 61^29 · (B·20^25)^n` for `n ≥ 135`. -/
theorem big (n : ℕ) (hn : 135 ≤ n) :
    61 ^ 29 * (1007769600000 * 20 ^ 25) ^ n ≤ 20 ^ 29 * (61 ^ 25) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    calc 61 ^ 29 * ((1007769600000 * 20 ^ 25) ^ n * (1007769600000 * 20 ^ 25))
        = (61 ^ 29 * (1007769600000 * 20 ^ 25) ^ n) * (1007769600000 * 20 ^ 25) := by ring
      _ ≤ (20 ^ 29 * (61 ^ 25) ^ n) * 61 ^ 25 := Nat.mul_le_mul ih (by norm_num)
      _ = 20 ^ 29 * ((61 ^ 25) ^ n * 61 ^ 25) := by ring

theorem swap (d : ℕ) (hd : d ≤ 29) : 61 ^ d * 20 ^ 29 ≤ 61 ^ 29 * 20 ^ d := by
  obtain ⟨u, hu⟩ : ∃ u, d + u = 29 := ⟨29 - d, by omega⟩
  rw [← hu, pow_add, pow_add]
  calc 61 ^ d * (20 ^ d * 20 ^ u) = 61 ^ d * 20 ^ d * 20 ^ u := by ring
    _ ≤ 61 ^ d * 20 ^ d * 61 ^ u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) u)
    _ = 61 ^ d * 61 ^ u * 20 ^ d := by ring

/-- **`lcm(1..N) · 20^N ≤ 61^N` for `N ≥ 1`.** -/
theorem lcm_61_20_nat (N : ℕ) (hN : 1 ≤ N) : lcmUpTo N * 20 ^ N ≤ 61 ^ N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases le_or_gt N 4020 with hs | hb
    · exact base_61_20 N hN hs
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
      have key : lcmUpTo N * 20 ^ N * R ≤ 61 ^ N * R := by
        calc lcmUpTo N * 20 ^ N * R
            ≤ lcmUpTo (5 * n) * Q n * 20 ^ N * R :=
              Nat.mul_le_mul (Nat.mul_le_mul hLN le_rfl) le_rfl
          _ = (lcmUpTo (5 * n) * u ^ 5) * Q n * (20 ^ N * 61 ^ 29 * 20 ^ 29 * 61 ^ d * u ^ 25) := by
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

end Cheb30

/-- **`lcm(1..N) ≤ (61/20)^N`.** -/
theorem lcmBound_61_20 : LcmBound 1 (61 / 20) := fun n hn => by
  have h := Cheb30.lcm_61_20_nat n hn
  have hr : (lcmUpTo n : ℝ) * 20 ^ n ≤ 61 ^ n := by exact_mod_cast h
  rw [one_mul, div_pow, le_div_iff₀ (by positivity)]
  exact hr

end ErichouLcmBound
