import Collatz.Ledger.MixedResiduesMore

/-!
# Paired parity choices on phase-six cofactors (orbit layer)

Orbit layer for the paired-parity block coverage of note n-aa66181ce1
(@ryansandford): odd-slope affine arms stay odd-slope affine under the shortcut
map, each arm is odd on exactly one child bit, the two arms' parities either
agree on both children or are complementary on both, the parity after `i`
steps depends only on the low `i+1` bits, and every leaf class of
`m mod 2^n` has at least `2^(h-21-n)` representatives `m ≡ 0 mod 9` in the
cofactor band `2^(h-17) ≤ m < 2^(h-16)` (i.e. `2^h < u = 1 + 2^17 m < 2^(h+1)`).
Supports PhaseSixCoverageBlocks (ChoiceTree.pow_le_count, stop_leaf_slack).
-/

namespace CollatzConjecture.PhaseSixPairedParity

open Function

theorem step_affine (c s z : ℕ) :
    shortcutStep (c + 2 * s * z) =
      shortcutStep c + (if Even c then s else 3 * s) * z := by
  unfold shortcutStep
  by_cases hc : Even c
  · have he : Even (c + 2 * s * z) := hc.add ⟨s * z, by ring⟩
    rw [if_pos he, if_pos hc, if_pos hc]
    obtain ⟨k, rfl⟩ := hc
    have e1 : k + k + 2 * s * z = 2 * (k + s * z) := by ring
    have e2 : k + k = 2 * k := by ring
    rw [e1, e2, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]
  · have ho : Odd c := Nat.not_even_iff_odd.mp hc
    have he : ¬ Even (c + 2 * s * z) := by
      rw [Nat.not_even_iff_odd]
      exact ho.add_even ⟨s * z, by ring⟩
    rw [if_neg he, if_neg hc, if_neg hc]
    obtain ⟨k, rfl⟩ := ho
    have e1 : 3 * (2 * k + 1 + 2 * s * z) + 1 = 2 * (3 * k + 2 + 3 * s * z) := by ring
    have e2 : 3 * (2 * k + 1) + 1 = 2 * (3 * k + 2) := by ring
    rw [e1, e2, Nat.mul_div_cancel_left _ two_pos, Nat.mul_div_cancel_left _ two_pos]

/-- Odd steps among the first `k` shortcut steps (same recursion as the ledger's
`shortcutOddCount`). -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => oddCount k (shortcutStep n) + if Even n then 0 else 1

/-- An affine expression with any slope `s` on the quotient by `2^n` stays affine
after `n` shortcut steps, with slope `s * 3^(odd count of the base)`. -/
theorem iterate_affine (n : ℕ) : ∀ c s z : ℕ,
    shortcutStep^[n] (c + 2 ^ n * s * z) =
      shortcutStep^[n] c + s * 3 ^ (oddCount n c) * z := by
  induction n with
  | zero => intro c s z; simp [oddCount]
  | succ n ih =>
    intro c s z
    have e : c + 2 ^ (n + 1) * s * z = c + 2 * (2 ^ n * s) * z := by ring
    rw [iterate_succ_apply, iterate_succ_apply, e, step_affine]
    by_cases hc : Even c
    · rw [if_pos hc, ih]
      try simp only [oddCount, if_pos hc, Nat.add_zero]
    · rw [if_neg hc]
      have e2 : 3 * (2 ^ n * s) = 2 ^ n * (3 * s) := by ring
      rw [e2, ih]
      try simp only [oddCount, if_neg hc, pow_succ]
      try ring

theorem odd_slope (s k : ℕ) (hs : Odd s) : Odd (s * 3 ^ k) :=
  hs.mul (Odd.pow (by decide))

/-- Under an odd slope, the parity after `n` steps is the base parity flipped by
the parity of the next quotient bit. -/
theorem parity_iterate (n c s z : ℕ) (hs : Odd s) :
    Even (shortcutStep^[n] (c + 2 ^ n * s * z)) ↔
      (Even (shortcutStep^[n] c) ↔ Even z) := by
  rw [iterate_affine]
  have ho := odd_slope s (oddCount n c) hs
  rw [Nat.even_add, Nat.even_mul]
  constructor
  · intro h
    constructor
    · intro hc; rcases h.mp hc with h1 | h1
      · exact absurd h1 (Nat.not_even_iff_odd.mpr ho)
      · exact h1
    · intro hz; by_contra hc
      exact hc (h.mpr (Or.inr hz))
  · intro h
    constructor
    · intro hc; exact Or.inr (h.mp hc)
    · rintro (h1 | h1)
      · exact absurd h1 (Nat.not_even_iff_odd.mpr ho)
      · exact h.mpr h1

/-- Prefix determinacy: the parity after `i` steps of an affine arm depends only
on the low `i+1` bits of the cofactor quotient `m`. -/
theorem parity_prefix (i c s r z : ℕ) :
    Even (shortcutStep^[i] (c + s * (r + 2 ^ (i + 1) * z))) ↔
      Even (shortcutStep^[i] (c + s * r)) := by
  have e : c + s * (r + 2 ^ (i + 1) * z) = (c + s * r) + 2 ^ i * s * (2 * z) := by
    rw [pow_succ]; ring
  rw [e, iterate_affine, Nat.even_add]
  have he : Even (s * 3 ^ (oddCount i (c + s * r)) * (2 * z)) :=
    Nat.even_mul.mpr (Or.inr ⟨z, by ring⟩)
  constructor
  · intro h; exact h.mpr he
  · intro h; exact ⟨fun _ => he, fun _ => h⟩

/-- Each arm is odd on exactly one of the two child bits. -/
theorem odd_on_exactly_one (n c s z : ℕ) (hs : Odd s) :
    (Even (shortcutStep^[n] (c + 2 ^ n * s * (2 * z))) ↔
      ¬ Even (shortcutStep^[n] (c + 2 ^ n * s * (2 * z + 1)))) := by
  rw [parity_iterate n c s _ hs, parity_iterate n c s _ hs]
  have h0 : Even (2 * z) := ⟨z, by ring⟩
  have h1 : ¬ Even (2 * z + 1) := Nat.not_even_iff_odd.mpr ⟨z, rfl⟩
  constructor
  · intro h hb; exact h1 (hb.mp (h.mpr h0))
  · intro h; constructor
    · intro _; exact h0
    · intro _; by_contra hc
      exact h ⟨fun _ => absurd h0 (by tauto), fun hz => absurd hz h1⟩

/-- Pair type: two odd-slope arms have equal parity at a child iff their base
parities agree, independently of the child bit. So the children give parity
pairs `(0,0),(1,1)` or `(0,1),(1,0)`. -/
theorem pair_type (n cL sL cU sU z : ℕ) (hL : Odd sL) (hU : Odd sU) :
    (Even (shortcutStep^[n] (cL + 2 ^ n * sL * z)) ↔
        Even (shortcutStep^[n] (cU + 2 ^ n * sU * z))) ↔
      (Even (shortcutStep^[n] cL) ↔ Even (shortcutStep^[n] cU)) := by
  rw [parity_iterate n cL sL z hL, parity_iterate n cU sU z hU]
  tauto

/-- Every leaf class `m ≡ r mod 2^n` meets at least `2^(h-21-n)` multiples of 9 in
the cofactor band `2^(h-17) ≤ m < 2^(h-16)`. -/
theorem class_count (h n r : ℕ) (hn : n + 21 ≤ h) (hr : r < 2 ^ n) :
    2 ^ (h - 21 - n) ≤ ((Finset.Ico (2 ^ (h - 17)) (2 ^ (h - 16))).filter
      (fun m => m % 2 ^ n = r ∧ m % 9 = 0)).card := by
  have cop : Nat.Coprime (2 ^ n) 9 := Nat.Coprime.pow_left n (by norm_num)
  have hxlt : ((Nat.chineseRemainder cop r 0 : ℕ)) < 2 ^ n * 9 :=
    Nat.chineseRemainder_lt_mul cop r 0 (by positivity) (by norm_num)
  have hx1 : (Nat.chineseRemainder cop r 0 : ℕ) % 2 ^ n = r % 2 ^ n :=
    (Nat.chineseRemainder cop r 0).2.1
  have hx2 : (Nat.chineseRemainder cop r 0 : ℕ) % 9 = 0 % 9 :=
    (Nat.chineseRemainder cop r 0).2.2
  generalize (Nat.chineseRemainder cop r 0 : ℕ) = x at hxlt hx1 hx2
  set N := h - 21 - n with hN
  have p17 : 2 ^ (h - 17) = 2 ^ n * 16 * 2 ^ N := by
    rw [show h - 17 = n + 4 + N by omega, pow_add, pow_add]; ring
  have p16 : 2 ^ (h - 16) = 2 ^ n * 32 * 2 ^ N := by
    rw [show h - 16 = n + 5 + N by omega, pow_add, pow_add]; ring
  have card_range : (Finset.range (2 ^ N)).card = 2 ^ N := Finset.card_range _
  refine le_trans (le_of_eq card_range.symm) ?_
  apply Finset.card_le_card_of_injOn (fun j => (x : ℕ) + 2 ^ n * 9 * (2 * 2 ^ N + j))
  · intro j hj
    have hj' : j < 2 ^ N := Finset.mem_range.mp (by simpa using hj)
    simp only [Finset.mem_coe, Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq,
      Finset.mem_Ico]
    have hP : 0 < 2 ^ n := by positivity
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [p17]
      nlinarith [Nat.zero_le (x : ℕ), Nat.zero_le (2 ^ n * 9 * j)]
    · rw [p16]
      have hQ : 0 < 2 ^ N := by positivity
      have hm := Nat.mul_le_mul_left (2 ^ n * 9) (show j + 1 ≤ 2 ^ N from hj')
      have hpq := Nat.mul_pos hP hQ
      nlinarith
    · have : ((x : ℕ) + 2 ^ n * 9 * (2 * 2 ^ N + j)) % 2 ^ n = (x : ℕ) % 2 ^ n := by
        rw [show 2 ^ n * 9 * (2 * 2 ^ N + j) = 2 ^ n * (9 * (2 * 2 ^ N + j)) by ring,
          Nat.add_mul_mod_self_left]
      rw [this, hx1, Nat.mod_eq_of_lt hr]
    · have : ((x : ℕ) + 2 ^ n * 9 * (2 * 2 ^ N + j)) % 9 = (x : ℕ) % 9 := by
        rw [show 2 ^ n * 9 * (2 * 2 ^ N + j) = 9 * (2 ^ n * (2 * 2 ^ N + j)) by ring,
          Nat.add_mul_mod_self_left]
      rw [this, hx2]
  · intro i _ j _ hij
    have hP : 0 < 2 ^ n * 9 := by positivity
    have hij' : x + 2 ^ n * 9 * (2 * 2 ^ N + i) = x + 2 ^ n * 9 * (2 * 2 ^ N + j) := hij
    have := Nat.add_left_cancel hij'
    have := Nat.eq_of_mul_eq_mul_left hP this
    omega

/-- Leaf exponent for the block `(f,v) = (65,19)`, `d = 84`, `w = 103`: the slack
inequality of `PhaseSixCoverageBlocks.stop_leaf_slack` turns into the per-leaf
exponent used with `ChoiceTree.pow_le_count`. -/
theorem leaf_exponent_65_19 {h b e : ℕ}
    (slack : 84 * b + 19 * h / 103 ≤ h + e + 84) (room : 84 * b + 21 ≤ h) :
    (19 * h / 103 - 105) - e ≤ h - 21 - 84 * b := by
  omega

#print axioms step_affine
#print axioms iterate_affine
#print axioms parity_iterate
#print axioms parity_prefix
#print axioms odd_on_exactly_one
#print axioms pair_type
#print axioms class_count
#print axioms leaf_exponent_65_19

end CollatzConjecture.PhaseSixPairedParity
