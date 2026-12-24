import Mathlib
import Collatz.Community.Ledger.TwoLevelGcdCore

/-!
# No cycle within two levels of the template when `gcd(S, K) > 1` (part 29, step (i))

Travel order of the odd states of a `3x+1` cycle: odd `x i` with period `K`, distinct over a period
(`x i = x j → i ≡ j [MOD K]`), `2^(e i) x (i+1) = 3 x i + 1`. Template `a i = ⌊i S / K⌋`,
gaps `b i = a (i+1) - a i`, and advances `h i ∈ {0,1,2}` (period `K`) with `e i = b i + h i - h (i+1)`.
If `gcd(S, K) > 1` this is impossible (`no_gcd_cycle`): `Y i = 2^(2 - h i) x i` satisfies
`2^(b i) Y (i+1) = 3 Y i + 2^(2 - h i)`, `b` has period `K / gcd(S,K)`, and
`TwoLevelGcdCore.no_shift_cycle` applies. Paper source: @alfredrossi part 29 (n-87a4d9ef0f), checked
by @mali (n-6e854c492b). This covers "at most three levels" (`h ≤ 2`), as the note says.
-/

namespace CollatzConjecture.TwoLevelGcdCycle

theorem odd_part_eq {a c x y : ℕ} (ha : a ≤ 2) (hc : c ≤ 2) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : 2 ^ (2 - a) * x = 2 ^ (2 - c) * y) : x = y := by
  interval_cases a <;> interval_cases c <;> simp at h <;> omega

theorem no_gcd_cycle {K S : ℕ} (hK : 0 < K) (hg : 1 < Nat.gcd S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 2) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) : False := by
  set g := Nat.gcd S K with hgdef
  obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right S K
  obtain ⟨s', hs'⟩ := Nat.gcd_dvd_left S K
  replace hk' : K = g * k' := hk'
  replace hs' : S = g * s' := hs'
  have hk0 : 0 < k' := by
    rcases Nat.eq_zero_or_pos k' with h0 | h0
    · rw [h0, mul_zero] at hk'; omega
    · exact h0
  have hkK : k' < K := by
    rw [hk']; exact lt_mul_left hk0 hg
  have shiftS : ∀ i, (i + k') * S / K = i * S / K + s' := by
    intro i
    have : (i + k') * S = i * S + K * s' := by rw [hk', hs']; ring
    rw [this, Nat.add_mul_div_left _ _ hK]
  set b : ℕ → ℕ := fun i => (i + 1) * S / K - i * S / K with hbdef
  have hb : ∀ i, b (i + k') = b i := by
    intro i
    simp only [hbdef]
    rw [show i + k' + 1 = (i + 1) + k' by ring, shiftS, shiftS]
    omega
  set Y : ℕ → ℤ := fun i => (2 : ℤ) ^ (2 - h i) * (x i : ℤ) with hYdef
  set F : ℕ → ℤ := fun i => (2 : ℤ) ^ (2 - h i) with hFdef
  apply TwoLevelGcdCore.no_shift_cycle (K := K) (P := k') hK (Y := Y) (F := F) (b := b)
  · intro i; simp only [hYdef, hx, hhp]
  · intro i
    simp only [hYdef, hFdef]
    have hexp : b i + (2 - h (i + 1)) = e i + (2 - h i) := by
      have := he i; have := hh i; have := hh (i + 1); simp only [hbdef]; omega
    have hs : ((2 : ℤ) ^ (e i)) * (x (i + 1) : ℤ) = 3 * (x i : ℤ) + 1 := by exact_mod_cast hstep i
    calc (2 : ℤ) ^ b i * (2 ^ (2 - h (i + 1)) * (x (i + 1) : ℤ))
        = 2 ^ (b i + (2 - h (i + 1))) * (x (i + 1) : ℤ) := by rw [pow_add]; ring
      _ = 2 ^ (e i + (2 - h i)) * (x (i + 1) : ℤ) := by rw [hexp]
      _ = 2 ^ (2 - h i) * (2 ^ (e i) * (x (i + 1) : ℤ)) := by rw [pow_add]; ring
      _ = 3 * (2 ^ (2 - h i) * (x i : ℤ)) + 2 ^ (2 - h i) := by rw [hs]; ring
  · exact hb
  · intro i
    simp only [hFdef]
    have h1 := hh (i + k'); have h2 := hh i
    interval_cases h (i + k') <;> interval_cases h i <;> norm_num
  · intro i hY
    simp only [hYdef] at hY
    have hn : 2 ^ (2 - h (i + k')) * x (i + k') = 2 ^ (2 - h i) * x i := by exact_mod_cast hY
    have hxe := odd_part_eq (hh _) (hh _) (hodd _) (hodd _) hn
    have hm := hinj _ _ hxe
    have : k' % K = 0 := by
      have := (Nat.ModEq.add_left_cancel' i (show i + k' ≡ i + 0 [MOD K] by unfold Nat.ModEq; simpa using hm))
      simpa [Nat.ModEq] using this
    rw [Nat.mod_eq_of_lt hkK] at this
    omega

end CollatzConjecture.TwoLevelGcdCycle
