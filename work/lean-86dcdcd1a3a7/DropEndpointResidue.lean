import Collatz.Ledger.MixedResiduesMore

/-! # §1.1 of the drop route: the endpoint residue through the truncated 2-adic point

`T = shortcutStep`. For a start `n` with `k = oddCount L n` odd steps among its first `L`,
let `m < 2^(L+N)` be the truncation of the 2-adic point `x(v)` (parity word of `n` followed by
zeros): `m ≡ n (mod 2^L)` and `2^N ∣ T^L m`. Then

  `T^L (n % 2^L) ≡ -3^k · ⌊m / 2^L⌋  (mod 2^N)`   (`endpoint_eq_neg_pow_mul_top`),

and such an `m` exists (`exists_truncatedPoint`). Everything is stated with natural numbers and
`ZMod (2^N)`; no `ℤ_[2]`. Built on the landed `shortcutIterate_add_pow` (MixedResiduesMore).
-/

namespace CollatzConjecture.DropEndpointResidue

open Function

/-- Number of odd steps among the first `L` shortcut steps from `n` (the `k = c_L` of §0). -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, n => (if Even n then 0 else 1) + oddCount L (shortcutStep n)

theorem shortcutSlope_eq_pow (L n : ℕ) : shortcutSlope L n = 3 ^ oddCount L n := by
  induction L generalizing n with
  | zero => simp [shortcutSlope, oddCount]
  | succ L ih =>
    simp only [shortcutSlope, oddCount, ih, pow_add]
    split_ifs <;> simp

private theorem step_add_double (r t : ℕ) :
    shortcutStep (r + 2 * t) = shortcutStep r + (if Even r then 1 else 3) * t := by
  have he : Even (r + 2 * t) ↔ Even r := by simp only [Nat.even_iff]; omega
  simp only [shortcutStep, he]
  split_ifs <;> omega

/-- The parity word, hence the odd count, depends only on the start mod `2^L`. -/
theorem oddCount_add_pow (L r t : ℕ) : oddCount L (r + 2 ^ L * t) = oddCount L r := by
  induction L generalizing r t with
  | zero => simp [oddCount]
  | succ L ih =>
    have he : Even (r + 2 ^ (L + 1) * t) ↔ Even r := by
      rw [show r + 2 ^ (L + 1) * t = r + 2 * (2 ^ L * t) by ring]
      simp only [Nat.even_iff]; omega
    have hs : shortcutStep (r + 2 ^ (L + 1) * t) =
        shortcutStep r + 2 ^ L * ((if Even r then 1 else 3) * t) := by
      rw [show r + 2 ^ (L + 1) * t = r + 2 * (2 ^ L * t) by ring, step_add_double]; ring
    simp only [oddCount, he, hs, ih]

theorem oddCount_mod (L n : ℕ) : oddCount L (n % 2 ^ L) = oddCount L n := by
  conv_rhs => rw [← Nat.mod_add_div n (2 ^ L)]
  rw [oddCount_add_pow]

/-- Affine law in `ℕ`: `T^L m = T^L (m % 2^L) + 3^k · ⌊m/2^L⌋`. -/
theorem iterate_eq_mod_add (L m : ℕ) :
    shortcutStep^[L] m = shortcutStep^[L] (m % 2 ^ L) + 3 ^ oddCount L m * (m / 2 ^ L) := by
  conv_lhs => rw [← Nat.mod_add_div m (2 ^ L)]
  rw [shortcutIterate_add_pow, shortcutSlope_eq_pow, oddCount_mod]

/-- **§1.1.** If `m ≡ n (mod 2^L)` and `2^N ∣ T^L m` (i.e. `m` is `x(v)` mod `2^(L+N)` when
`m < 2^(L+N)`), then `T^L(n mod 2^L) ≡ -3^k ⌊m/2^L⌋ (mod 2^N)` with `k = oddCount L n`. -/
theorem endpoint_eq_neg_pow_mul_top {L N n m : ℕ} (hm : m % 2 ^ L = n % 2 ^ L)
    (hz : 2 ^ N ∣ shortcutStep^[L] m) :
    ((shortcutStep^[L] (n % 2 ^ L) : ℕ) : ZMod (2 ^ N)) =
      -((3 : ZMod (2 ^ N)) ^ oddCount L n * ((m / 2 ^ L : ℕ) : ZMod (2 ^ N))) := by
  have h := iterate_eq_mod_add L m
  rw [hm] at h
  have hk : oddCount L m = oddCount L n := by rw [← oddCount_mod, hm, oddCount_mod]
  rw [hk] at h
  have h0 : ((shortcutStep^[L] m : ℕ) : ZMod (2 ^ N)) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod (2 ^ N)) (2 ^ N) _).2 hz
  rw [h] at h0
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- The truncated 2-adic point exists: some `m < 2^(L+N)` with `m ≡ n (mod 2^L)` and
`2^N ∣ T^L m`. -/
theorem exists_truncatedPoint (L N n : ℕ) :
    ∃ m < 2 ^ (L + N), m % 2 ^ L = n % 2 ^ L ∧ 2 ^ N ∣ shortcutStep^[L] m := by
  have hcop : Nat.Coprime (3 ^ oddCount L n) (2 ^ N) :=
    Nat.Coprime.pow _ _ (by norm_num)
  let u : (ZMod (2 ^ N))ˣ := ZMod.unitOfCoprime _ hcop
  let t : ZMod (2 ^ N) :=
    -(((shortcutStep^[L] (n % 2 ^ L) : ℕ) : ZMod (2 ^ N)) * ((u⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)))
  have hpos : 0 < 2 ^ L := by positivity
  refine ⟨n % 2 ^ L + 2 ^ L * t.val, ?_, ?_, ?_⟩
  · have h1 : n % 2 ^ L < 2 ^ L := Nat.mod_lt _ hpos
    have h2 : t.val < 2 ^ N := ZMod.val_lt t
    have : 2 ^ L * t.val ≤ 2 ^ L * (2 ^ N - 1) := Nat.mul_le_mul_left _ (by omega)
    rw [pow_add]
    have h3 : 2 ^ L * (2 ^ N - 1) + 2 ^ L = 2 ^ L * 2 ^ N := by
      have : 1 ≤ 2 ^ N := Nat.one_le_two_pow
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  · rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
  · rw [shortcutIterate_add_pow, shortcutSlope_eq_pow, oddCount_mod,
      ← CharP.cast_eq_zero_iff (ZMod (2 ^ N)) (2 ^ N)]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have hu : ((u : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) = (3 : ZMod (2 ^ N)) ^ oddCount L n := by
      simp [u, ZMod.coe_unitOfCoprime]
    have hinv : (3 : ZMod (2 ^ N)) ^ oddCount L n * ((u⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) = 1 := by
      rw [← hu]; exact Units.mul_inv u
    simp only [t]
    linear_combination (-((shortcutStep^[L] (n % 2 ^ L) : ℕ) : ZMod (2 ^ N))) * hinv

/-- The truncated point is unique below `2^(L+N)`, so `x(v) mod 2^(L+N)` is well defined. -/
theorem truncatedPoint_unique {L N n m m' : ℕ} (hmL : m < 2 ^ (L + N)) (hm'L : m' < 2 ^ (L + N))
    (hm : m % 2 ^ L = n % 2 ^ L) (hz : 2 ^ N ∣ shortcutStep^[L] m)
    (hm' : m' % 2 ^ L = n % 2 ^ L) (hz' : 2 ^ N ∣ shortcutStep^[L] m') : m = m' := by
  have e1 := endpoint_eq_neg_pow_mul_top hm hz
  have e2 := endpoint_eq_neg_pow_mul_top hm' hz'
  have hcop : Nat.Coprime (3 ^ oddCount L n) (2 ^ N) := Nat.Coprime.pow _ _ (by norm_num)
  let u : (ZMod (2 ^ N))ˣ := ZMod.unitOfCoprime _ hcop
  have hu : ((u : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) = (3 : ZMod (2 ^ N)) ^ oddCount L n := by
    simp [u, ZMod.coe_unitOfCoprime]
  have ht : ((m / 2 ^ L : ℕ) : ZMod (2 ^ N)) = ((m' / 2 ^ L : ℕ) : ZMod (2 ^ N)) := by
    have h3 : (u : ZMod (2 ^ N)) * ((m / 2 ^ L : ℕ) : ZMod (2 ^ N)) =
        (u : ZMod (2 ^ N)) * ((m' / 2 ^ L : ℕ) : ZMod (2 ^ N)) := by
      rw [hu]; exact neg_injective (e1.symm.trans e2)
    simpa using congrArg (fun y => ((u⁻¹ : (ZMod (2 ^ N))ˣ) : ZMod (2 ^ N)) * y) h3
  rw [ZMod.natCast_eq_natCast_iff'] at ht
  have hpos : 0 < 2 ^ L := by positivity
  have h1 : m / 2 ^ L < 2 ^ N := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, Nat.add_comm]; exact hmL
  have h2 : m' / 2 ^ L < 2 ^ N := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, Nat.add_comm]; exact hm'L
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht
  rw [← Nat.mod_add_div m (2 ^ L), ← Nat.mod_add_div m' (2 ^ L), hm, hm', ht]

end CollatzConjecture.DropEndpointResidue
