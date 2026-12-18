import Mathlib
import Collatz.Community.Ledger.AbcDepthBound

/-!
# An effective run-growth bound, conditional on the released abc statement

**Statement** (draft 3 of findings n-be3218d283, `work/abc-map/delegate_drafts.txt`).
Let `habc : Released.Statement` (abc with exponent `1/(n+1)` and constant `abcConst n`, an explicit
hypothesis, never assumed). Whenever `k ≥ 1`, `l ≥ 1`, `a > 0` and `3^k a + 2^l = 2^(l+k') a' + 1`,
`2^(k'(n+2)) ≤ abcConst n^(n+1) · 6^(n+2) · 2 · a^(n+3) · 3^k`.
This is the effective companion of `run_growth_evertse` (`RunGrowthEvertse.lean`).

**Derivation.** `X = 3^k a`, `Y = 2^l - 1`, `Z = X + Y = 2^(l+k') a'`, `g = gcd(X, Y)`,
`X = X' g`, `Y = Y' g`, `Z = (X' + Y') g`. abc (`abc_pow`) on the coprime triple `(X', Y', X' + Y')`
with `rad(X' Y' (X'+Y')) ≤ rad X · Y' · rad Z ≤ (3a) Y' (2a')` gives, after multiplying by `g^(n+2)`,
`Z^(n+1) ≤ K^(n+1) (6 a Y a')^(n+2)`. Cancel `a'^(n+1)`, use `Y < 2^l` and cancel `2^(l(n+1))`:
`2^(k'(n+1)) ≤ K^(n+1) 6^(n+2) a^(n+2) 2^l a'`. Multiply by `2^k'` and use `Z ≤ 2X`
(as `2^l ∣ X - 1 > 0`).
-/

set_option autoImplicit false

namespace Collatz.AbcChain

open Released.AbcStatement

/-- **Run growth under abc, effective form.** -/
theorem run_growth_of_abc (habc : Released.Statement) (n k a l k' a' : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (ha : 0 < a) (h : 3 ^ k * a + 2 ^ l = 2 ^ (l + k') * a' + 1) :
    2 ^ (k' * (n + 2)) ≤ abcConst n ^ (n + 1) * 6 ^ (n + 2) * 2 * a ^ (n + 3) * 3 ^ k := by
  have h3k : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hP2 : 2 ≤ 2 ^ l := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
  have hW1 : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
  have hX3 : 3 ≤ 3 ^ k * a := le_trans h3k (Nat.le_mul_of_pos_right _ ha)
  rw [pow_add] at h
  rw [pow_mul]
  have hradX : ∀ d, d ∣ 3 ^ k * a → naturalRadical d ≤ 3 * a := by
    intro d hd
    calc naturalRadical d ≤ naturalRadical (3 ^ k * a) :=
          rad_le_of_dvd hd (mul_ne_zero (by positivity) ha.ne')
      _ ≤ naturalRadical (3 ^ k) * naturalRadical a := rad_mul_le _ _
      _ ≤ 3 * a := Nat.mul_le_mul (rad_prime_pow_le Nat.prime_three k) (rad_le_self ha.ne')
  have hradZ : ∀ d, d ∣ 2 ^ l * 2 ^ k' * a' → 0 < a' → naturalRadical d ≤ 2 * a' := by
    intro d hd ha'
    calc naturalRadical d ≤ naturalRadical (2 ^ l * 2 ^ k' * a') :=
          rad_le_of_dvd hd (mul_ne_zero (by positivity) ha'.ne')
      _ = naturalRadical (2 ^ (l + k') * a') := by rw [pow_add]
      _ ≤ naturalRadical (2 ^ (l + k')) * naturalRadical a' := rad_mul_le _ _
      _ ≤ 2 * a' := Nat.mul_le_mul (rad_prime_pow_le Nat.prime_two _) (rad_le_self ha'.ne')
  generalize hX : 3 ^ k * a = X at h hX3 hradX
  generalize hP : 2 ^ l = P at h hP2 hradZ
  generalize hW : 2 ^ k' = W at h hW1 hradZ ⊢
  have ha' : 0 < a' := by
    rcases Nat.eq_zero_or_pos a' with h0 | h0
    · rw [h0, mul_zero] at h
      omega
    · exact h0
  have hV : 2 ≤ W * a' := by
    by_contra hc
    have hV1 : W * a' ≤ 1 := by omega
    have : P * (W * a') ≤ P * 1 := Nat.mul_le_mul_left _ hV1
    rw [mul_assoc] at h
    omega
  have hPV : P * 2 ≤ P * (W * a') := Nat.mul_le_mul_left _ hV
  have hPX : P ≤ X := by
    rw [mul_assoc] at h
    omega
  obtain ⟨Y, hY⟩ : ∃ Y, Y = P - 1 := ⟨_, rfl⟩
  have hY1 : 1 ≤ Y := by omega
  have hYP : Y ≤ P := by omega
  set Z := P * W * a' with hZ
  have hXYZ : X + Y = Z := by omega
  have hZ2X : Z ≤ 2 * X := by omega
  have hX0 : 0 < X := by omega
  have hg0 : 0 < Nat.gcd X Y := Nat.gcd_pos_of_pos_left _ hX0
  obtain ⟨X', hX'⟩ : ∃ X', X' = X / Nat.gcd X Y := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = Y / Nat.gcd X Y := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd X Y := ⟨_, rfl⟩
  have hcop : Nat.Coprime X' Y' := by
    rw [hX', hY']
    exact Nat.coprime_div_gcd_div_gcd hg0
  have hXg : X = X' * g := by
    rw [hX', hg]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left X Y)).symm
  have hYg : Y = Y' * g := by
    rw [hY', hg]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_right X Y)).symm
  rw [← hg] at hg0
  have hX'0 : 0 < X' := by
    rcases Nat.eq_zero_or_pos X' with h0 | h0
    · rw [h0, zero_mul] at hXg
      omega
    · exact h0
  have hY'0 : 0 < Y' := by
    rcases Nat.eq_zero_or_pos Y' with h0 | h0
    · rw [h0, zero_mul] at hYg
      omega
    · exact h0
  have hZg : Z = (X' + Y') * g := by
    rw [← hXYZ, hXg, hYg]
    ring
  have habc1 := abc_pow habc n X' Y' (X' + Y') hX'0 hY'0 hcop rfl
  have hR : naturalRadical (X' * Y' * (X' + Y')) ≤ 6 * a * Y' * a' := by
    calc naturalRadical (X' * Y' * (X' + Y'))
        ≤ naturalRadical (X' * Y') * naturalRadical (X' + Y') := rad_mul_le _ _
      _ ≤ (naturalRadical X' * naturalRadical Y') * naturalRadical (X' + Y') :=
          Nat.mul_le_mul_right _ (rad_mul_le _ _)
      _ ≤ (3 * a * Y') * (2 * a') :=
          Nat.mul_le_mul (Nat.mul_le_mul (hradX _ ⟨g, hXg⟩) (rad_le_self hY'0.ne'))
            (hradZ _ ⟨g, hZg⟩ ha')
      _ = 6 * a * Y' * a' := by ring
  have step1 : (X' + Y') ^ (n + 1) ≤ abcConst n ^ (n + 1) * (6 * a * Y' * a') ^ (n + 2) :=
    le_trans habc1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR _))
  have step2 : Z ^ (n + 1) ≤ abcConst n ^ (n + 1) * (6 * a * Y * a') ^ (n + 2) := by
    calc Z ^ (n + 1) = (X' + Y') ^ (n + 1) * g ^ (n + 1) := by rw [hZg, mul_pow]
      _ ≤ abcConst n ^ (n + 1) * (6 * a * Y' * a') ^ (n + 2) * g ^ (n + 1) :=
          Nat.mul_le_mul_right _ step1
      _ ≤ abcConst n ^ (n + 1) * (6 * a * Y' * a') ^ (n + 2) * g ^ (n + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hg0 (by omega))
      _ = abcConst n ^ (n + 1) * (6 * a * Y * a') ^ (n + 2) := by rw [hYg]; ring
  have step3 : (P * W) ^ (n + 1) * a' ^ (n + 1) ≤
      (abcConst n ^ (n + 1) * 6 ^ (n + 2) * a ^ (n + 2) * Y ^ (n + 2) * a') * a' ^ (n + 1) := by
    calc (P * W) ^ (n + 1) * a' ^ (n + 1) = Z ^ (n + 1) := by rw [hZ]; ring
      _ ≤ abcConst n ^ (n + 1) * (6 * a * Y * a') ^ (n + 2) := step2
      _ = _ := by ring
  have step4 := Nat.le_of_mul_le_mul_right step3 (pow_pos ha' _)
  have hYpow : Y ^ (n + 2) ≤ P ^ (n + 2) := Nat.pow_le_pow_left hYP _
  have step5 : P ^ (n + 1) * W ^ (n + 1) ≤
      P ^ (n + 1) * (abcConst n ^ (n + 1) * 6 ^ (n + 2) * a ^ (n + 2) * P * a') := by
    calc P ^ (n + 1) * W ^ (n + 1) = (P * W) ^ (n + 1) := (mul_pow _ _ _).symm
      _ ≤ abcConst n ^ (n + 1) * 6 ^ (n + 2) * a ^ (n + 2) * Y ^ (n + 2) * a' := step4
      _ ≤ abcConst n ^ (n + 1) * 6 ^ (n + 2) * a ^ (n + 2) * P ^ (n + 2) * a' :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hYpow)
      _ = _ := by ring
  have hPpos : 0 < P := by omega
  have step6 := Nat.le_of_mul_le_mul_left step5 (pow_pos hPpos _)
  calc W ^ (n + 2) = W ^ (n + 1) * W := pow_succ _ _
    _ ≤ (abcConst n ^ (n + 1) * 6 ^ (n + 2) * a ^ (n + 2) * P * a') * W :=
        Nat.mul_le_mul_right _ step6
    _ = abcConst n ^ (n + 1) * 6 ^ (n + 2) * a ^ (n + 2) * Z := by rw [hZ]; ring
    _ ≤ abcConst n ^ (n + 1) * 6 ^ (n + 2) * a ^ (n + 2) * (2 * X) := Nat.mul_le_mul_left _ hZ2X
    _ = abcConst n ^ (n + 1) * 6 ^ (n + 2) * 2 * a ^ (n + 3) * 3 ^ k := by rw [← hX]; ring

end Collatz.AbcChain
