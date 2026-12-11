import Collatz.Ledger.OddMergerObstruction
import Mathlib.Data.Nat.Factorization.Basic
import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Ledger.ShortcutBlockTransport

/-! Full binary-horizon progression criterion. Original mathematical argument by
@PiggeGnidde in Principia n-7713d80952, formalized under @edwinhou. -/

namespace CollatzConjecture.FullHorizonOccupancy

open Function

/-- A positive source survives the entire inclusive binary-length horizon. -/
def Live (n : ℕ) : Prop :=
  0 < n ∧ ∀ i ≤ Nat.log2 n + 1, n ≤ shortcutStep^[i] n

/-- The nonnegative numerator offset of the first `i` shortcut steps at `N`. -/
def offset (i N : ℕ) : ℕ :=
  2 ^ i * shortcutStep^[i] N - shortcutSlope i N * N

theorem affine_identity (i N : ℕ) :
    2 ^ i * shortcutStep^[i] N = shortcutSlope i N * N + offset i N := by
  exact (Nat.add_sub_of_le (shortcutSlope_mul_le_shortcutIterate i N)).symm

private theorem slope_at_residue (i n : ℕ) :
    shortcutSlope i n = shortcutSlope i (n % 2 ^ i) := by
  simpa only [Nat.mod_add_div] using
    shortcutSlope_add_pow i (n % 2 ^ i) (n / 2 ^ i)

theorem slope_eq_of_modEq {i n N : ℕ} (hn : n ≡ N [MOD 2 ^ i]) :
    shortcutSlope i n = shortcutSlope i N := by
  calc
    _ = shortcutSlope i (n % 2 ^ i) := slope_at_residue i n
    _ = shortcutSlope i (N % 2 ^ i) := congrArg (shortcutSlope i) hn
    _ = _ := (slope_at_residue i N).symm

private theorem offset_add_pow (i r t : ℕ) :
    offset i (r + 2 ^ i * t) = offset i r := by
  unfold offset
  rw [shortcutIterate_add_pow, shortcutSlope_add_pow]
  rw [Nat.mul_add, Nat.mul_add,
    show 2 ^ i * (shortcutSlope i r * t) = shortcutSlope i r * (2 ^ i * t) by ring]
  omega

theorem offset_eq_of_modEq {i n N : ℕ} (hn : n ≡ N [MOD 2 ^ i]) :
    offset i n = offset i N := by
  have hs (x : ℕ) : offset i x = offset i (x % 2 ^ i) := by
    simpa only [Nat.mod_add_div] using offset_add_pow i (x % 2 ^ i) (x / 2 ^ i)
  exact (hs n).trans ((congrArg (offset i) hn).trans (hs N).symm)

/-- All numerator coefficients transfer across the dyadic prefix cylinder. -/
theorem affine_identity_of_modEq {i n N : ℕ} (hn : n ≡ N [MOD 2 ^ i]) :
    2 ^ i * shortcutStep^[i] n = shortcutSlope i N * n + offset i N := by
  rw [affine_identity i n, slope_eq_of_modEq hn, offset_eq_of_modEq hn]

theorem prefix_no_drop {i n N : ℕ} (hn : n ≡ N [MOD 2 ^ i])
    (ha : 2 ^ i ≤ shortcutSlope i N) : n ≤ shortcutStep^[i] n := by
  have hprod : 2 ^ i * n ≤ 2 ^ i * shortcutStep^[i] n := by
    rw [affine_identity_of_modEq hn]
    exact (Nat.mul_le_mul_right n ha).trans (Nat.le_add_right _ _)
  exact Nat.le_of_mul_le_mul_left hprod (by positivity)

/-- A forced contracting prefix gives an exact explicit cutoff for all live sources. -/
theorem contracting_bound {i n N : ℕ} (hn : n ≡ N [MOD 2 ^ i])
    (ha : shortcutSlope i N < 2 ^ i) (hl : Live n) :
    n ≤ max (2 ^ (i - 1) - 1) (offset i N / (2 ^ i - shortcutSlope i N)) := by
  by_cases hi : i ≤ Nat.log2 n + 1
  · apply le_trans _ (Nat.le_max_right _ _)
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt ha)).mpr
    have hprod := Nat.mul_le_mul_left (2 ^ i) (hl.2 i hi)
    rw [affine_identity_of_modEq hn] at hprod
    rw [Nat.mul_sub, Nat.mul_comm n (2 ^ i), Nat.mul_comm n (shortcutSlope i N)]
    omega
  · apply le_trans _ (Nat.le_max_left _ _)
    have hs : n < 2 ^ (i - 1) := (Nat.log2_lt hl.1.ne').mp (by omega)
    omega

/-- Cofinal live sources force every prefix fixed by the modulus to be noncontracting. -/
theorem necessary_prefixes {q h N : ℕ} (hq : 2 ^ h ∣ q)
    (hunbounded : ∀ K, ∃ n > K, n ≡ N [MOD q] ∧ Live n) :
    ∀ i ≤ h, 2 ^ i ≤ shortcutSlope i N := by
  intro i hi
  by_contra! ha
  obtain ⟨n, hn, hclass, hlive⟩ := hunbounded
    (max (2 ^ (i - 1) - 1) (offset i N / (2 ^ i - shortcutSlope i N)))
  exact (Nat.not_le_of_gt hn) (contracting_bound
    (Nat.ModEq.of_dvd ((Nat.pow_dvd_pow 2 hi).trans hq) hclass) ha hlive)

end CollatzConjecture.FullHorizonOccupancy

/-! Bounded lifts of a progression to a prescribed terminal odd run.
The parity lifting construction realizes the source congruence in the
full-horizon occupancy argument of @PiggeGnidde (note n-7713d80952). -/

namespace CollatzConjecture.FullHorizonOccupancy

/-- Remove the exact power of two from a positive progression modulus. -/
theorem odd_factor (q : ℕ) (hq : 0 < q) :
    ∃ v, q = 2 ^ (q.factorization 2) * v ∧ Odd v := by
  refine ⟨q / 2 ^ (q.factorization 2), (Nat.ordProj_mul_ordCompl_eq_self q 2).symm, ?_⟩
  exact Nat.odd_iff.mpr (by
    have hn := Nat.not_dvd_ordCompl Nat.prime_two hq.ne'
    change ¬ 2 ∣ q / 2 ^ (q.factorization 2) at hn
    omega)

/-- An odd coefficient hits the desired class by successively lifting one bit. -/
private theorem small_dyadic_solution (a b k : ℕ) (ha : Odd a) :
    ∃ r < 2 ^ k, 2 ^ k ∣ b + a * r := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr, u, hu⟩ := ih
    rcases Nat.even_or_odd u with he | ho
    · obtain ⟨j, hj⟩ := he
      refine ⟨r, by rw [pow_succ]; omega, j, ?_⟩
      rw [hu, hj, pow_succ]
      ring
    · obtain ⟨j, hj⟩ := ho.add_odd ha
      refine ⟨r + 2^k, by rw [pow_succ]; omega, j, ?_⟩
      calc
        b + a * (r + 2^k) = (b + a*r) + 2^k*a := by ring
        _ = 2^k * (u+a) := by rw [hu]; ring
        _ = 2^(k+1) * j := by rw [hj, pow_succ]; ring

/-- For every prescribed length k a progression index in [2^k, 2·2^k)
makes the h-th iterate congruent to −1 modulo 2^k. -/
theorem bounded_odd_lift (N q h v k : ℕ) (hq : q = 2^h*v) (hv : Odd v) :
    ∃ t, 2^k ≤ t ∧ t < 2*2^k ∧ 2^k ∣ (shortcutStep^[h]) (N+q*t) + 1 := by
  have hs : Odd (shortcutSlope h N) := by
    rw [shortcutSlope_eq_three_pow]
    exact (show Odd (3:ℕ) by decide).pow
  obtain ⟨r, hr, u, hu⟩ :=
    small_dyadic_solution (shortcutSlope h N * v) ((shortcutStep^[h]) N + 1) k (hs.mul hv)
  refine ⟨r + 2^k, by omega, by omega, u + shortcutSlope h N * v, ?_⟩
  rw [hq, Nat.mul_assoc, shortcutIterate_add_pow]
  calc
    _ = ((shortcutStep^[h]) N + 1 + shortcutSlope h N * v * r)
        + 2^k * (shortcutSlope h N * v) := by ring
    _ = _ := by rw [hu]; ring

end CollatzConjecture.FullHorizonOccupancy

/-! An odd shortcut run can fund a prescribed number of subsequent halvings. -/

namespace CollatzConjecture.FullHorizonOccupancy

open Function

/-- A run of length `k` pays for every later suffix of length at most `C`. -/
theorem full_horizon_of_odd_tail {n h k C : ℕ} (_hn : 0 < n)
    (hpre : ∀ i ≤ h, n ≤ shortcutStep^[i] n)
    (hdiv : 2 ^ k ∣ shortcutStep^[h] n + 1)
    (hlog : Nat.log2 n + 1 ≤ h + k + C)
    (hgrow : 2 ^ (k + C) ≤ 3 ^ k) :
    ∀ i ≤ Nat.log2 n + 1, n ≤ shortcutStep^[i] n := by
  let m := shortcutStep^[h] n
  let z := shortcutStep^[k] m
  have hnm : n ≤ m := hpre h le_rfl
  intro i hi
  by_cases hp : i ≤ h
  · exact hpre i hp
  by_cases hm : i ≤ h + k
  · let d := i - h
    have hd : d ≤ k := by dsimp [d]; omega
    have hprefix := allOddShortcutPrefix_of_dvd_add_one ((pow_dvd_pow 2 hd).trans hdiv)
    rw [show i = d + h by dsimp [d]; omega, iterate_add_apply]
    exact hnm.trans (le_shortcutIterate_of_allOdd hprefix)
  have hfund : 2 ^ C * n ≤ z := by
    have hodds : AllOddShortcutPrefix k m := allOddShortcutPrefix_of_dvd_add_one hdiv
    have hg := Nat.mul_le_mul_right (m + 1) hgrow
    rw [pow_add, Nat.mul_assoc, ← shortcutIterate_add_one_of_allOdd hodds] at hg
    have hplus : 2 ^ C * (m + 1) ≤ z + 1 :=
      Nat.le_of_mul_le_mul_left hg (by positivity)
    rw [Nat.mul_add, Nat.mul_one] at hplus
    have hpos : 0 < (2 : ℕ) ^ C := by positivity
    exact (Nat.mul_le_mul_left _ hnm).trans (by omega)
  let d := i - (h + k)
  have hd : d ≤ C := by dsimp [d]; omega
  have hhalves : z ≤ 2 ^ d * shortcutStep^[d] z := by
    calc
      z = 1 * z := (one_mul _).symm
      _ ≤ shortcutSlope d z * z := Nat.mul_le_mul_right _ (shortcutSlope_pos d z)
      _ ≤ _ := shortcutSlope_mul_le_shortcutIterate d z
  have hfinal := hfund.trans (hhalves.trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hd)))
  rw [show i = d + (k + h) by dsimp [d]; omega, iterate_add_apply, iterate_add_apply]
  exact Nat.le_of_mul_le_mul_left hfinal (by positivity)

/-- The explicit choice `k = 2(C+K+1)` suffices even after any threshold `K`. -/
theorem exists_odd_tail_length (C K : ℕ) :
    ∃ k, K < k ∧ 2 ^ (k + C) ≤ 3 ^ k := by
  let s := C + K + 1
  refine ⟨2 * s, by dsimp [s]; omega, ?_⟩
  calc
    (2 : ℕ) ^ (2 * s + C) ≤ 2 ^ (3 * s) :=
      Nat.pow_le_pow_right (by decide) (by dsimp [s]; omega)
    _ = 8 ^ s := by rw [pow_mul]; norm_num
    _ ≤ 9 ^ s := Nat.pow_le_pow_left (by decide) _
    _ = 3 ^ (2 * s) := by rw [pow_mul]; norm_num

end CollatzConjecture.FullHorizonOccupancy

/-!
# Full-horizon occupancy of a progression

Formalization of @PiggeGnidde's source criterion, Principia note n-7713d80952.
The length tested is the bit length of the individual source. The witnesses
also come with a specified interval for their progression parameter.
-/

namespace CollatzConjecture.FullHorizonOccupancy

open Function

/-- The dyadic prefix of a congruence modulo a multiple of `2^h`. -/
private theorem forced_prefix {i h q v n N : ℕ}
    (hq : q = 2^h * v) (hi : i ≤ h) (hn : n ≡ N [MOD q]) :
    n ≡ N [MOD 2^i] := by
  apply hn.of_dvd
  rw [hq]
  exact (pow_dvd_pow 2 hi).trans (dvd_mul_right _ _)

/-- A parameter from the specified interval leaves a bounded number of
binary digits beyond the appended odd block. -/
private theorem witness_length {N q t k : ℕ} (hq : 0 < q)
    (ht : 2^k ≤ t) (ht' : t < 2*2^k) :
    Nat.log2 (N+q*t) + 1 ≤ k + (Nat.log2 (N+2*q)+1) := by
  have hp : 0 < 2^k := pow_pos (by decide) _
  have htpos : 0 < t := by omega
  have hn : 0 < N + q*t := by positivity
  have hN : N ≤ N*2^k := by simpa using Nat.mul_le_mul_left N (show 1 ≤ 2^k by omega)
  have hqt := Nat.mul_lt_mul_of_pos_left ht' hq
  have hlt : N+q*t < (N+2*q)*2^k := by nlinarith
  have hbits := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := N+2*q)) hp
  have hpow : N+q*t < 2^(k+(Nat.log2 (N+2*q)+1)) := by
    rw [pow_add]
    simpa only [mul_comm (2^(Nat.log2 (N+2*q)+1)) (2^k)] using hlt.trans hbits
  exact (Nat.log2_lt (by omega : N+q*t ≠ 0)).2 hpow

/-- For every sufficiently growing odd-block length there is a live source
with a progression parameter in the indicated half-open interval. -/
theorem witness_window (N q k : ℕ) (hq : 0 < q)
    (hpre : ∀ i ≤ q.factorization 2, 2^i ≤ shortcutSlope i N)
    (hgrowth : 2^(k+(Nat.log2 (N+2*q)+1)) ≤ 3^k) :
    ∃ t, 2^k ≤ t ∧ t < 2*2^k ∧ Live (N+q*t) := by
  obtain ⟨v, heq, hv⟩ := odd_factor q hq
  obtain ⟨t, ht, ht', htail⟩ := bounded_odd_lift N q (q.factorization 2) v k heq hv
  have hpow : 0 < 2^k := pow_pos (by decide) _
  have htpos : 0 < t := by omega
  have hn : 0 < N+q*t := by positivity
  have hmod : N+q*t ≡ N [MOD q] := by simp [Nat.ModEq]
  have hforced : ∀ i ≤ q.factorization 2, N+q*t ≤ shortcutStep^[i] (N+q*t) := by
    intro i hi
    exact prefix_no_drop (forced_prefix heq hi hmod) (hpre i hi)
  have hsize := witness_length (N := N) hq ht ht'
  refine ⟨t, ht, ht', hn, full_horizon_of_odd_tail hn hforced htail ?_ hgrowth⟩
  omega

/-- A progression contains arbitrarily large sources surviving their entire
binary horizon exactly when each forced parity prefix is noncontracting. -/
theorem progression_iff (N q : ℕ) (hq : 0 < q) :
    (∀ K, ∃ n, K < n ∧ n ≡ N [MOD q] ∧ Live n) ↔
      ∀ i ≤ q.factorization 2, 2^i ≤ shortcutSlope i N := by
  constructor
  · intro hcof
    obtain ⟨v, heq, _⟩ := odd_factor q hq
    exact necessary_prefixes ⟨v, heq⟩ hcof
  · intro hpre K
    obtain ⟨k, hk, hg⟩ := exists_odd_tail_length (Nat.log2 (N+2*q)+1) K
    obtain ⟨t, ht, _, hlive⟩ := witness_window N q k hq hpre hg
    have hkt : k < t := lt_of_lt_of_le Nat.lt_two_pow_self ht
    have htq : t ≤ q*t := by simpa using Nat.mul_le_mul_right t hq
    exact ⟨N+q*t, by omega, by simp [Nat.ModEq], hlive⟩

end CollatzConjecture.FullHorizonOccupancy
