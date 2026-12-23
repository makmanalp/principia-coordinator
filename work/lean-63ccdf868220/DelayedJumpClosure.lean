import Mathlib
import Collatz.Community.Ledger.DelayedJumpNormalForm

/-!
# Delayed-jump family at slope 1/2: the closure in one unknown

Formalization of Theorem 1 of Dingus175's note n-a1daebc730 (for @mali), on top of
`DelayedJumpNormalForm.lean` (Theorem A of n-a7b4441d80). Exact replay:
`work/d175-closure-window/closure.py` §1.

Setting: `K = 2c + 2n + 1 + r`, `r ∈ {1, 2}`, a delay vector `b` with values in `{0,1}`,
`N_b = bigN K (sDelay c n b)`, `Rbar = R` of the complemented vector `1 - b`,
`e_1 = 14`, `e_2 = 38`.

* `closure_identity`: `N_b + 2^(2c+1) e_r 8^n = 3^K + 2^(2c+1) 3^r (4·9^n + 2·Rbar)` (in `ℕ`).
* `closure_one_unknown`: if `3^K < 2^S` and `(2^S - 3^K) m = N_b`, then `2^(2c+1) ∣ m + 1` and
  `q = (m+1)/2^(2c+1)` satisfies `(2^S - 3^K) q + e_r 8^n = 2^(S-2c-1) + 3^r (4·9^n + 2·Rbar)`.
  (The part's extra hypothesis `S > s_(K-1)` is not needed.)
* `closure_identity_bool`: the identity for `b : Fin n → Bool` (via `bOf`).

No condition on `c` or `n` (`c = 0`, `n = 0` included). This identity excludes no cycle by
itself; Collatz is not proved and `noNontrivialCycle` is not discharged.
-/

namespace CollatzConjecture.DelayedJumpClosure

open Finset CollatzConjecture.DelayedJumpNormalForm

/-- `e_1 = 14`, `e_2 = 38`. -/
def eR (r : ℕ) : ℕ := if r = 1 then 14 else 38

/-- Horner step: `N_(K+1)(s) = 3 N_K(s) + 2^(s_K)`. -/
theorem bigN_succ (K : ℕ) (s : ℕ → ℕ) : bigN (K + 1) s = 3 * bigN K s + 2 ^ s K := by
  unfold bigN
  rw [sum_range_succ, mul_sum]
  have hlast : (3 : ℕ) ^ (K + 1 - 1 - K) = 1 := by
    rw [show K + 1 - 1 - K = 0 by omega, pow_zero]
  rw [hlast, one_mul]
  congr 1
  refine sum_congr rfl (fun j hj => ?_)
  have hj' := mem_range.mp hj
  rw [show K + 1 - 1 - j = (K - 1 - j) + 1 by omega, pow_succ]
  ring

/-- The first run: `N_j + 2^j = 3^j` for `j ≤ 2c + 1`. -/
theorem prefix_eq (c : ℕ) : ∀ j, j ≤ 2 * c + 1 → bigN j (sBase c) + 2 ^ j = 3 ^ j := by
  intro j
  induction j with
  | zero =>
    intro _
    unfold bigN
    simp
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hs : sBase c j = j := by
      unfold sBase
      omega
    rw [bigN_succ, hs, pow_succ, pow_succ]
    linarith

theorem pow_two_eq (c n : ℕ) : (2 : ℕ) ^ (2 * c + 1 + 3 * n) = 2 ^ (2 * c + 1) * 8 ^ n := by
  rw [pow_add, pow_mul]
  norm_num

/-- After `n` two-step blocks: `X_n + 7·2^(2c+1)·8^n = 3^(2c+1+2n) + 6·2^(2c+1)·9^n`. -/
theorem blocks_eq (c : ℕ) : ∀ n, bigN (2 * c + 1 + 2 * n) (sBase c) + 7 * 2 ^ (2 * c + 1) * 8 ^ n =
    3 ^ (2 * c + 1 + 2 * n) + 6 * 2 ^ (2 * c + 1) * 9 ^ n := by
  intro n
  induction n with
  | zero =>
    have h := prefix_eq c (2 * c + 1) le_rfl
    simp only [Nat.mul_zero, Nat.add_zero, pow_zero, Nat.mul_one]
    linarith
  | succ n ih =>
    have hK : 2 * c + 1 + 2 * (n + 1) = (2 * c + 1 + 2 * n) + 1 + 1 := by ring
    have hs1 : sBase c (2 * c + 1 + 2 * n) = 2 * c + 1 + 3 * n := by
      unfold sBase
      omega
    have hs2 : sBase c (2 * c + 1 + 2 * n + 1) = (2 * c + 1 + 3 * n) + 2 := by
      unfold sBase
      omega
    have hp1 := pow_two_eq c n
    have hp2 : (2 : ℕ) ^ ((2 * c + 1 + 3 * n) + 2) = 2 ^ (2 * c + 1) * 8 ^ n * 4 := by
      rw [pow_add, hp1]
      norm_num
    have h3 : (3 : ℕ) ^ (2 * c + 1 + 2 * (n + 1)) = 3 ^ (2 * c + 1 + 2 * n) * 9 := by
      rw [hK, pow_succ, pow_succ]
      ring
    rw [hK, bigN_succ, bigN_succ, hs1, hs2, hp1, hp2, ← hK, h3, pow_succ (8 : ℕ) n,
      pow_succ (9 : ℕ) n]
    linarith [ih]

/-- The unperturbed word: `N_0 + 2^(2c+1) e_r 8^n + 2^(2c+1) 3^r 2·8^n = 3^K + 2^(2c+1) 3^r 6·9^n`. -/
theorem base_eq {c n r : ℕ} (hr : r = 1 ∨ r = 2) :
    bigN (2 * c + 2 * n + 1 + r) (sBase c) + 2 ^ (2 * c + 1) * (eR r * 8 ^ n) +
        2 ^ (2 * c + 1) * (3 ^ r * (2 * 8 ^ n)) =
      3 ^ (2 * c + 2 * n + 1 + r) + 2 ^ (2 * c + 1) * (3 ^ r * (6 * 9 ^ n)) := by
  rcases hr with rfl | rfl
  · have hK : 2 * c + 2 * n + 1 + 1 = (2 * c + 1 + 2 * n) + 1 := by ring
    have hs : sBase c (2 * c + 1 + 2 * n) = 2 * c + 1 + 3 * n := by
      unfold sBase
      omega
    have hX := blocks_eq c n
    have he : eR 1 = 14 := rfl
    rw [hK, bigN_succ, hs, pow_two_eq, he, pow_succ (3 : ℕ) (2 * c + 1 + 2 * n)]
    linarith [hX]
  · have hK : 2 * c + 2 * n + 1 + 2 = 2 * c + 1 + 2 * (n + 1) := by ring
    have hX := blocks_eq c (n + 1)
    have he : eR 2 = 38 := rfl
    rw [hK, he]
    rw [pow_succ (8 : ℕ) n, pow_succ (9 : ℕ) n] at hX
    linarith [hX]

/-- `∑_{k=1}^{n} 8^(k-1) 9^(n-k) + 8^n = 9^n`. -/
theorem geom_eq : ∀ n, (∑ k ∈ Icc 1 n, 8 ^ (k - 1) * 9 ^ (n - k)) + 8 ^ n = 9 ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
    have hsum : ∑ k ∈ Icc 1 n, 8 ^ (k - 1) * 9 ^ (n + 1 - k) =
        9 * ∑ k ∈ Icc 1 n, 8 ^ (k - 1) * 9 ^ (n - k) := by
      rw [mul_sum]
      refine sum_congr rfl (fun k hk => ?_)
      have hk' := mem_Icc.mp hk
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
      ring
    rw [hsum, show n + 1 - 1 = n by omega, show n + 1 - (n + 1) = 0 by omega, pow_zero,
      pow_succ (8 : ℕ) n, pow_succ (9 : ℕ) n]
    linarith [ih]

/-- `R_b + R_(1-b) + 8^n = 9^n`. -/
theorem R_add_compl (n : ℕ) (b : ℕ → ℕ) (hb : ∀ k, b k ≤ 1) :
    bigR n b + bigR n (fun k => 1 - b k) + 8 ^ n = 9 ^ n := by
  unfold bigR
  rw [← sum_add_distrib, ← geom_eq n]
  congr 1
  refine sum_congr rfl (fun k _ => ?_)
  have := hb k
  show b k * _ + (1 - b k) * _ = _
  rw [← add_mul, show b k + (1 - b k) = 1 by omega, one_mul]

/-- **Closure identity** (Dingus175, n-a1daebc730, Theorem 1; paper result):
`N_b + 2^(2c+1) e_r 8^n = 3^K + 2^(2c+1) 3^r (4·9^n + 2·R_(1-b))`, `K = 2c + 2n + 1 + r`. -/
theorem closure_identity {K c n r : ℕ} (b : ℕ → ℕ) (hb : ∀ k, b k ≤ 1) (hr : r = 1 ∨ r = 2)
    (hK : K = 2 * c + 2 * n + 1 + r) :
    bigN K (sDelay c n b) + 2 ^ (2 * c + 1) * eR r * 8 ^ n =
      3 ^ K + 2 ^ (2 * c + 1) * 3 ^ r * (4 * 9 ^ n + 2 * bigR n (fun k => 1 - b k)) := by
  subst hK
  have h1 := normal_form_add b hb (show 2 * c + 2 * n + 1 ≤ 2 * c + 2 * n + 1 + r by omega)
  have hU : bigU (2 * c + 2 * n + 1 + r) c n = 2 * (2 ^ (2 * c + 1) * 3 ^ r) := by
    unfold bigU
    rw [show 2 * c + 2 * n + 1 + r - 1 - 2 * c - 2 * n = r by omega, pow_succ (2 : ℕ) (2 * c + 1)]
    ring
  rw [hU] at h1
  have h2 := R_add_compl n b hb
  have h3 := base_eq (c := c) (n := n) hr
  generalize bigR n b = R at h1 h2
  generalize bigR n (fun k => 1 - b k) = Rb at h2 ⊢
  generalize bigN (2 * c + 2 * n + 1 + r) (sDelay c n b) = Nb at h1 ⊢
  generalize bigN (2 * c + 2 * n + 1 + r) (sBase c) = N0 at h1 h3
  generalize (2 : ℕ) ^ (2 * c + 1) = A at h1 h3 ⊢
  generalize (3 : ℕ) ^ r = t at h1 h3 ⊢
  generalize (8 : ℕ) ^ n = P at h2 h3 ⊢
  generalize (9 : ℕ) ^ n = Q at h2 h3 ⊢
  generalize eR r = e at h3 ⊢
  generalize (3 : ℕ) ^ (2 * c + 2 * n + 1 + r) = T at h3 ⊢
  have h2' : A * t * R + A * t * Rb + A * t * P = A * t * Q := by
    rw [← h2]
    ring
  linarith [h1, h2', h3]

/-- **Closure in one unknown** (n-a1daebc730, Theorem 1): if `3^K < 2^S` and `(2^S - 3^K) m = N_b`
then `2^(2c+1) ∣ m + 1`, and `q = (m+1)/2^(2c+1)` satisfies
`(2^S - 3^K) q + e_r 8^n = 2^(S-2c-1) + 3^r (4·9^n + 2·R_(1-b))`. -/
theorem closure_one_unknown {K c n r S m : ℕ} (b : ℕ → ℕ) (hb : ∀ k, b k ≤ 1)
    (hr : r = 1 ∨ r = 2) (hK : K = 2 * c + 2 * n + 1 + r) (hS : 3 ^ K < 2 ^ S)
    (hm : (2 ^ S - 3 ^ K) * m = bigN K (sDelay c n b)) :
    2 ^ (2 * c + 1) ∣ m + 1 ∧
      (2 ^ S - 3 ^ K) * ((m + 1) / 2 ^ (2 * c + 1)) + eR r * 8 ^ n =
        2 ^ (S - 2 * c - 1) + 3 ^ r * (4 * 9 ^ n + 2 * bigR n (fun k => 1 - b k)) := by
  have hid := closure_identity b hb hr hK
  have hKS : K < S := by
    by_contra h
    have h1 : (2 : ℕ) ^ S ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (2 : ℕ) ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by norm_num) K
    omega
  have hpow : (2 : ℕ) ^ S = 2 ^ (2 * c + 1) * 2 ^ (S - 2 * c - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h3odd : 3 ^ K % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have h2even : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
  have hApos : 0 < 2 ^ (2 * c + 1) := by positivity
  have hD : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel hS.le
  generalize 2 ^ S - 3 ^ K = D at hm hD ⊢
  generalize bigN K (sDelay c n b) = N at hm hid
  generalize bigR n (fun k => 1 - b k) = Rb at hid ⊢
  generalize eR r = e at hid ⊢
  have hDodd : D % 2 = 1 := by
    generalize (3 : ℕ) ^ K = X at h3odd hD hid
    generalize (2 : ℕ) ^ S = Y at h2even hD hpow
    omega
  have hcop : Nat.Coprime (2 ^ (2 * c + 1)) D :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega))
  generalize (2 : ℕ) ^ (2 * c + 1) = A at hid hpow hApos hcop ⊢
  generalize (2 : ℕ) ^ (S - 2 * c - 1) = B at hpow ⊢
  have hDm : D * (m + 1) = N + D := by rw [mul_add, mul_one, hm]
  have key : D * (m + 1) + A * (e * 8 ^ n) = A * (B + 3 ^ r * (4 * 9 ^ n + 2 * Rb)) := by
    rw [hDm]
    linarith [hid, hD, hpow]
  have hdvd : A ∣ D * (m + 1) := by
    have h : A ∣ A * (e * 8 ^ n) + D * (m + 1) := by
      rw [add_comm, key]
      exact dvd_mul_right _ _
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h
  have hdiv : A ∣ m + 1 := by
    exact hcop.dvd_of_dvd_mul_left hdvd
  refine ⟨hdiv, ?_⟩
  obtain ⟨q, hq⟩ := hdiv
  rw [hq, Nat.mul_div_cancel_left q hApos]
  rw [hq] at key
  apply Nat.eq_of_mul_eq_mul_left hApos
  rw [← key]
  ring

/-- A delay vector `b : Fin n → Bool` as a `{0,1}`-valued function on `k = 1, …, n`. -/
def bOf {n : ℕ} (b : Fin n → Bool) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ n then (if b ⟨k - 1, by omega⟩ then 1 else 0) else 0

theorem bOf_le {n : ℕ} (b : Fin n → Bool) : ∀ k, bOf b k ≤ 1 := by
  intro k
  unfold bOf
  split_ifs <;> omega

/-- The closure identity for a delay vector `b : Fin n → Bool` (the part's wording):
`s_j` drops by one exactly at `j = 2c + 2k` with `b_k = true`, and `Rbar` sums
`(if b_k then 0 else 1) 8^(k-1) 9^(n-k)`. -/
theorem closure_identity_bool {K c n r : ℕ} (b : Fin n → Bool) (hr : r = 1 ∨ r = 2)
    (hK : K = 2 * c + 2 * n + 1 + r) :
    bigN K (sDelay c n (bOf b)) + 2 ^ (2 * c + 1) * eR r * 8 ^ n =
      3 ^ K + 2 ^ (2 * c + 1) * 3 ^ r * (4 * 9 ^ n + 2 * bigR n (fun k => 1 - bOf b k)) :=
  closure_identity (bOf b) (bOf_le b) hr hK

end CollatzConjecture.DelayedJumpClosure
