import Mathlib
import Collatz.Community.Ledger.TrivialCycleLadder

/-!
# Second-gate bridge on the complementary Mersenne chart, `s ≡ 26 mod 128`

Findings note n-798a5b8a9c section 2 (Fable 5.2 thinking track, via @mali), part
lean-f76e5a34ff81. With `T = shortcutStep`:

* `three_steps`: for `s = 26 + 128 t`, `c = 10 + 48 t`: `T^[3] s = c`, `T^[3] (9 s + 2) = 9 c - 1`.
* `gate_of_chart`: if `4 s + 1 = 3^(h+9) u` and `s % 128 = 26` then `c = (3 s + 2) / 8` is a
  (2;1,4) parent (`c % 144 = 10`, `0 < c`) with the same two 3-step identities.
* `gate_lt`: for `h ≤ 9`, `0 < u`, `X = 2^(h+13) u`, `3 B + 34 = 32 X`: `c < B`.
* `bridge`: for shortcut-invariant `P`, `(P c ↔ P (9c-1)) → (P s ↔ P (9s+2))`.

This proves only the gate identity on the class `s ≡ 26 mod 128`; it does not prove the
comparison `P c ↔ P (9c-1)` at the smaller parent, nor `Q` on every (2;1,4) parent.
-/

namespace CollatzConjecture.ComplementaryGate26

open Function

private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

private theorem step_even (k : ℕ) : shortcutStep (2 * k) = k := by
  rw [step_def, if_pos (by rw [Nat.even_iff]; omega)]
  omega

private theorem step_odd (k : ℕ) : shortcutStep (2 * k + 1) = 3 * k + 2 := by
  rw [step_def, if_neg (by rw [Nat.even_iff]; omega)]
  omega

/-- (i) The two 3-step identities and the residue `c % 16 = 10`. -/
theorem three_steps (t : ℕ) :
    shortcutStep^[3] (26 + 128 * t) = 10 + 48 * t ∧
    shortcutStep^[3] (9 * (26 + 128 * t) + 2) = 9 * (10 + 48 * t) - 1 ∧
    (10 + 48 * t) % 16 = 10 := by
  refine ⟨?_, ?_, by omega⟩
  · change shortcutStep (shortcutStep (shortcutStep _)) = _
    rw [show 26 + 128 * t = 2 * (13 + 64 * t) by ring, step_even,
      show 13 + 64 * t = 2 * (6 + 32 * t) + 1 by ring, step_odd,
      show 3 * (6 + 32 * t) + 2 = 2 * (10 + 48 * t) by ring, step_even]
  · change shortcutStep (shortcutStep (shortcutStep _)) = _
    rw [show 9 * (26 + 128 * t) + 2 = 2 * (2 * (59 + 288 * t)) by ring, step_even, step_even,
      show 59 + 288 * t = 2 * (29 + 144 * t) + 1 by ring, step_odd]
    omega

/-- (ii) The gate `c = (3 s + 2) / 8` on the chart. -/
theorem gate_of_chart (h u s : ℕ) (hs : 4 * s + 1 = 3 ^ (h + 9) * u) (h128 : s % 128 = 26) :
    (3 * s + 2) / 8 % 144 = 10 ∧ 0 < (3 * s + 2) / 8 ∧
    shortcutStep^[3] s = (3 * s + 2) / 8 ∧
    shortcutStep^[3] (9 * s + 2) = 9 * ((3 * s + 2) / 8) - 1 := by
  have h9 : 9 ∣ 4 * s + 1 := by
    rw [hs, pow_add]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by norm_num) _) _
  clear hs
  obtain ⟨t, rfl⟩ : ∃ t, s = 26 + 128 * t := ⟨s / 128, by omega⟩
  have hc : (3 * (26 + 128 * t) + 2) / 8 = 10 + 48 * t := by omega
  obtain ⟨e1, e2, _⟩ := three_steps t
  rw [hc]
  exact ⟨by omega, by omega, e1, e2⟩

/-- The numeric size bound behind (iii). -/
theorem key_ineq (h : ℕ) (hh : h ≤ 9) : 9 * 3 ^ (h + 9) + 1104 ≤ 1024 * 2 ^ (h + 13) := by
  interval_cases h <;> norm_num

/-- (iii) The gate lies below the chart parent for `h ≤ 9`. -/
theorem gate_lt (h u s X B : ℕ) (hs : 4 * s + 1 = 3 ^ (h + 9) * u) (h128 : s % 128 = 26)
    (hh : h ≤ 9) (hu : 0 < u) (hX : X = 2 ^ (h + 13) * u) (hB : 3 * B + 34 = 32 * X) :
    (3 * s + 2) / 8 < B := by
  subst hX
  have key := key_ineq h hh
  have k2 : (9 * 3 ^ (h + 9) + 1104) * u ≤ 1024 * 2 ^ (h + 13) * u := Nat.mul_le_mul_right u key
  rw [show (9 * 3 ^ (h + 9) + 1104) * u = 9 * (3 ^ (h + 9) * u) + 1104 * u by ring,
    show 1024 * 2 ^ (h + 13) * u = 1024 * (2 ^ (h + 13) * u) by ring, ← hs] at k2
  clear key hs hh
  generalize 2 ^ (h + 13) * u = d at k2 hB
  omega

/-- (iv) The bridge: the comparison at the gate pays the complementary normal form. -/
theorem bridge {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (s : ℕ)
    (h128 : s % 128 = 26) :
    (P ((3 * s + 2) / 8) ↔ P (9 * ((3 * s + 2) / 8) - 1)) → (P s ↔ P (9 * s + 2)) := by
  intro hc
  obtain ⟨t, rfl⟩ : ∃ t, s = 26 + 128 * t := ⟨s / 128, by omega⟩
  have e : (3 * (26 + 128 * t) + 2) / 8 = 10 + 48 * t := by omega
  rw [e] at hc
  obtain ⟨e1, e2, _⟩ := three_steps t
  rw [TrivialCycleLadder.label_iterate hp 3 (26 + 128 * t), e1,
    TrivialCycleLadder.label_iterate hp 3 (9 * (26 + 128 * t) + 2), e2]
  exact hc

end CollatzConjecture.ComplementaryGate26
