import Collatz.Ledger.MixedResiduesMore
import Mathlib.Tactic

/-!
# Variable-depth 303-to-224 paired correspondence, every depth e >= 2

One theorem with the depth `e` unbounded. For a shortcut-invariant `P`, every `e >= 2`
and every `n > 0` with `3^e n = 19 (mod 32)` and `4^e n = 2 (mod 27)`, the 303 parent
`B = 1 + 3^e n` and the 224 parent `C = (1 + 4^e n)/3` carry the same two ordinary
labels, because their forward orbits meet: `T^[3] B = T^[2e+3] C = (3B+4)/8` and
`T^[4](9B-1) = T^[2e+4](9C-1) = (81B-4)/16`. The variable-depth stretch of both words
is the symbolic `OH` loop `T^[2a] (1 + 4^a M) = 1 + 3^a M`, proved by induction on `a`,
so nothing here is a finite replay.

Parity words: `B : HHO`; `C : O (OH)^(e-1) O O H H`; `9B-1 : OOHH`;
`9C-1 : H (OH)^(e-1) O O O H O`.

From `e >= 4` the file also proves the original-parent prices `B < C` and
`128 B < 122 C`, together with `((C-91)/144) % 8 = 5`, and exports `Q B -> Q C` with
`Q x := (P x <-> P (9x-1))` under those inequalities only. No `Below` premise, no rank
wrapper, no `Low0` and no unit-scaling law is assumed, and no density input is used.

Credit: the specializations `e = 2, 3, 4` are ryanhe's (note n-9c1c14e230 and the
earlier 224 returns); `e >= 5` is the universal extension. Task data: note n-820920b59f
(@kolpakovalexander). The `OH` loop also appears as `ladder` in
`Collatz/Community/Ledger/TrivialCycleLadder.lean` and is reproved here in five lines
to keep this file at one Collatz import.
-/

namespace CollatzConjecture.TriplingThreeVariableDepth303

open Function

-- BEGIN SUBMISSION BODY
/-- One shortcut step restated, without declaring the foreign equation lemma. -/
private theorem step_eq (m : ℕ) :
    shortcutStep m = if Even m then m / 2 else (3 * m + 1) / 2 := rfl

/-- An even step: `2k ↦ k`. -/
private theorem stepE (m k : ℕ) (h : m = 2 * k) : shortcutStep m = k := by
  have he : Even m := by rw [Nat.even_iff]; omega
  rw [step_eq, if_pos he]; omega

/-- An odd step: `2k+1 ↦ 3k+2`. -/
private theorem stepO (m k r : ℕ) (h : m = 2 * k + 1) (hr : r = 3 * k + 2) :
    shortcutStep m = r := by
  have he : ¬ Even m := by rw [Nat.even_iff]; omega
  rw [step_eq, if_neg he]; omega

private theorem it1 (f : ℕ → ℕ) (z : ℕ) : f^[1] z = f z := rfl
private theorem it3 (f : ℕ → ℕ) (z : ℕ) : f^[3] z = f (f (f z)) := rfl
private theorem it4 (f : ℕ → ℕ) (z : ℕ) : f^[4] z = f (f (f (f z))) := rfl
private theorem it5 (f : ℕ → ℕ) (z : ℕ) : f^[5] z = f (f (f (f (f z)))) := rfl

/-- A shortcut-invariant predicate is constant along any number of forward steps. -/
private theorem iter_label {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m)) (k : ℕ) :
    ∀ x : ℕ, (P x ↔ P (shortcutStep^[k] x)) := by
  induction k with
  | zero => intro x; rw [Function.iterate_zero_apply]
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih (shortcutStep x))

/-- The symbolic `OH` loop. For EVERY `a` and `M`, `2a` shortcut steps carry
`1 + 4^a M` to `1 + 3^a M`, and the parity word of that run is `(OH)^a`.
This is the step that makes the depth `e` unbounded: no finite replay is used.
The same identity appears as `ladder` in `Collatz/Community/Ledger/TrivialCycleLadder.lean`;
it is reproved here in five lines to keep the import surface at one module. -/
private theorem ohLadder (a : ℕ) :
    ∀ M : ℕ, shortcutStep^[2 * a] (1 + 4 ^ a * M) = 1 + 3 ^ a * M := by
  induction a with
  | zero => intro M; simp
  | succ a ih =>
    intro M
    have hsplit : 2 * (a + 1) = 2 * a + 1 + 1 := by ring
    rw [hsplit, Function.iterate_succ_apply, Function.iterate_succ_apply,
      stepO (1 + 4 ^ (a + 1) * M) (2 * (4 ^ a * M)) (6 * (4 ^ a * M) + 2) (by ring) (by ring),
      stepE (6 * (4 ^ a * M) + 2) (1 + 4 ^ a * (3 * M)) (by ring), ih (3 * M)]
    ring

/-- `4^e` beats `3·3^e` by at least 13 from `e = 4` on (equality at `e = 4`). -/
private theorem gap_lt (e : ℕ) (he : 4 ≤ e) : 3 * 3 ^ e + 13 ≤ 4 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    have h1 : 4 * (3 * 3 ^ e + 13) ≤ 4 * 4 ^ e := Nat.mul_le_mul (le_refl 4) ih
    have h2 : (0 : ℕ) ≤ 3 ^ e := Nat.zero_le _
    calc 3 * 3 ^ (e + 1) + 13 = 9 * 3 ^ e + 13 := by ring
      _ ≤ 4 * (3 * 3 ^ e + 13) := by linarith
      _ ≤ 4 * 4 ^ e := h1
      _ = 4 ^ (e + 1) := by ring

/-- The refined price gap, from `e = 5` on. At `e = 4` the gap is only 128 per unit
cofactor, which is why the `e = 4` case of the price is closed from `n % 32 = 3` instead. -/
private theorem gap_price (e : ℕ) (he : 5 ≤ e) : 384 * 3 ^ e + 263 ≤ 122 * 4 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    have h1 : 4 * (384 * 3 ^ e + 263) ≤ 4 * (122 * 4 ^ e) := Nat.mul_le_mul (le_refl 4) ih
    have h2 : (0 : ℕ) ≤ 3 ^ e := Nat.zero_le _
    calc 384 * 3 ^ (e + 1) + 263 = 1152 * 3 ^ e + 263 := by ring
      _ ≤ 4 * (384 * 3 ^ e + 263) := by linarith
      _ ≤ 4 * (122 * 4 ^ e) := h1
      _ = 122 * 4 ^ (e + 1) := by ring

/-- The divisibility that makes `C = (1 + 4^e n)/3` an integer. -/
theorem three_dvd_one_add (e n : ℕ) (h27 : 4 ^ e * n % 27 = 2) : 3 ∣ 1 + 4 ^ e * n := by
  obtain ⟨Y, hY⟩ : ∃ Y, 4 ^ e * n = Y := ⟨_, rfl⟩
  rw [hY] at h27 ⊢
  omega

set_option maxHeartbeats 1000000 in
/-- **Variable-depth 303-to-224 paired correspondence, every `e ≥ 2`.**

One statement, with the depth `e` unbounded. For every shortcut-invariant `P`, every
`e ≥ 2` and every `n > 0` with `3^e n ≡ 19 (mod 32)` and `4^e n ≡ 2 (mod 27)`, the
pair `B = 1 + 3^e n`, `C = (1 + 4^e n)/3` satisfies

* `B % 288 = 244`, `C % 144 = 91`, `0 < B`, `0 < C`;
* the forward clocks `T^[3] B = T^[2e+3] C = (3B+4)/8`, along the parity words
  `HHO` for `B` and `O (OH)^(e-1) O O H H` for `C`;
* the upper clocks `T^[4] (9B-1) = T^[2e+4] (9C-1) = (81B-4)/16`, along the parity
  words `OOHH` for `9B-1` and `H (OH)^(e-1) O O O H O` for `9C-1`;
* hence both ordinary label identities `P B ↔ P C` and `P (9B-1) ↔ P (9C-1)`, and so
  `Q B ↔ Q C` for `Q x := (P x ↔ P (9x-1))`;
* and, from `e ≥ 4` on, the original-parent prices `B < C` and `128 B < 122 C`
  together with `((C - 91)/144) % 8 = 5`, which make the implication `Q B → Q C`
  available at the original Three `Below (C)` and at the refined rank
  `R C = 122 C`, `R B ≤ 128 B`. No `Below` premise, no rank wrapper and no density
  input is assumed anywhere.

The variable-depth part of both words is the symbolic `OH` loop `ohLadder`, proved by
induction on the depth, so the statement covers every `e` and not a finite replay.
The specializations `e = 2, 3, 4` are ryanhe's (note n-9c1c14e230 and the earlier 224
returns); `e ≥ 5` is the extension. Task data: note n-820920b59f. -/
theorem paired_correspondence {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (e n B C : ℕ) (he : 2 ≤ e) (hn : 0 < n)
    (h32 : 3 ^ e * n % 32 = 19) (h27 : 4 ^ e * n % 27 = 2)
    (hB : B = 1 + 3 ^ e * n) (hC : 3 * C = 1 + 4 ^ e * n) :
    B % 288 = 244 ∧ C % 144 = 91 ∧ 0 < B ∧ 0 < C ∧
      shortcutStep^[3] B = (3 * B + 4) / 8 ∧
      shortcutStep^[2 * e + 3] C = (3 * B + 4) / 8 ∧
      shortcutStep^[4] (9 * B - 1) = (81 * B - 4) / 16 ∧
      shortcutStep^[2 * e + 4] (9 * C - 1) = (81 * B - 4) / 16 ∧
      (P B ↔ P C) ∧ (P (9 * B - 1) ↔ P (9 * C - 1)) ∧
      ((P B ↔ P (9 * B - 1)) ↔ (P C ↔ P (9 * C - 1))) ∧
      (4 ≤ e → B < C ∧ 128 * B < 122 * C ∧ (C - 91) / 144 % 8 = 5 ∧
        ((P B ↔ P (9 * B - 1)) → (P C ↔ P (9 * C - 1)))) := by
  -- depth bookkeeping: e = g + 2 with g ≥ 0, so the OH loop runs at a = g + 1 = e - 1
  obtain ⟨g, hg⟩ : ∃ g, e = g + 2 := ⟨e - 2, by omega⟩
  subst hg
  obtain ⟨X, hX⟩ : ∃ X, 3 ^ g * n = X := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, 4 ^ g * n = Y := ⟨_, rfl⟩
  have h3e : 3 ^ (g + 2) * n = 9 * X := by rw [← hX]; ring
  have h4e : 4 ^ (g + 2) * n = 16 * Y := by rw [← hY]; ring
  rw [h3e] at h32 hB
  rw [h4e] at h27 hC
  -- the dyadic parameter of the 303 parent
  obtain ⟨s, hs⟩ : ∃ s, 9 * X = 19 + 32 * s := ⟨(9 * X - 19) / 32, by omega⟩
  have hBs : B = 20 + 32 * s := by omega
  -- residues and positivity
  have hB288 : B % 288 = 244 := by omega
  have hC144 : C % 144 = 91 := by omega
  have hBpos : 0 < B := by omega
  have hCpos : 0 < C := by omega
  -- forward clock of B: word H H O
  have hb1 : shortcutStep (20 + 32 * s) = 10 + 16 * s := stepE (20 + 32 * s) (10 + 16 * s) (by ring)
  have hb2 : shortcutStep (10 + 16 * s) = 5 + 8 * s := stepE (10 + 16 * s) (5 + 8 * s) (by ring)
  have hb3 : shortcutStep (5 + 8 * s) = 8 + 12 * s :=
    stepO (5 + 8 * s) (2 + 4 * s) (8 + 12 * s) (by ring) (by ring)
  have hBorbit : shortcutStep^[3] B = 8 + 12 * s := by rw [hBs, it3, hb1, hb2, hb3]
  -- upper clock of B: word O O H H
  have hUB : 9 * B - 1 = 179 + 288 * s := by omega
  have ha1 : shortcutStep (179 + 288 * s) = 269 + 432 * s :=
    stepO (179 + 288 * s) (89 + 144 * s) (269 + 432 * s) (by ring) (by ring)
  have ha2 : shortcutStep (269 + 432 * s) = 404 + 648 * s :=
    stepO (269 + 432 * s) (134 + 216 * s) (404 + 648 * s) (by ring) (by ring)
  have ha3 : shortcutStep (404 + 648 * s) = 202 + 324 * s :=
    stepE (404 + 648 * s) (202 + 324 * s) (by ring)
  have ha4 : shortcutStep (202 + 324 * s) = 101 + 162 * s :=
    stepE (202 + 324 * s) (101 + 162 * s) (by ring)
  have hUBorbit : shortcutStep^[4] (9 * B - 1) = 101 + 162 * s := by
    rw [hUB, it4, ha1, ha2, ha3, ha4]
  -- forward clock of C: word O (OH)^(e-1) O O H H
  obtain ⟨k, hk⟩ : ∃ k, C = 2 * k + 1 := ⟨C / 2, by omega⟩
  have hstep1 : shortcutStep C = 1 + 4 ^ (g + 1) * (2 * n) := by
    rw [stepO C k (1 + 8 * Y) (by omega) (by omega), ← hY]; ring
  have hladC : shortcutStep^[2 * (g + 1)] (1 + 4 ^ (g + 1) * (2 * n)) = 1 + 6 * X := by
    rw [ohLadder (g + 1) (2 * n), ← hX]; ring
  have hc1 : shortcutStep (1 + 6 * X) = 21 + 32 * s := by
    rw [stepO (1 + 6 * X) (3 * X) (9 * X + 2) (by ring) (by ring)]; omega
  have hc2 : shortcutStep (21 + 32 * s) = 32 + 48 * s :=
    stepO (21 + 32 * s) (10 + 16 * s) (32 + 48 * s) (by ring) (by ring)
  have hc3 : shortcutStep (32 + 48 * s) = 16 + 24 * s :=
    stepE (32 + 48 * s) (16 + 24 * s) (by ring)
  have hc4 : shortcutStep (16 + 24 * s) = 8 + 12 * s :=
    stepE (16 + 24 * s) (8 + 12 * s) (by ring)
  have hCorbit : shortcutStep^[2 * (g + 2) + 3] C = 8 + 12 * s := by
    have e1 : 2 * (g + 2) + 3 = 4 + (2 * (g + 1) + 1) := by ring
    rw [e1, Function.iterate_add_apply, Function.iterate_add_apply, it1, hstep1, hladC, it4,
      hc1, hc2, hc3, hc4]
  -- upper clock of C: word H (OH)^(e-1) O O O H O
  have hu0 : shortcutStep (9 * C - 1) = 1 + 4 ^ (g + 1) * (6 * n) := by
    rw [stepE (9 * C - 1) (1 + 24 * Y) (by omega), ← hY]; ring
  have hladU : shortcutStep^[2 * (g + 1)] (1 + 4 ^ (g + 1) * (6 * n)) = 1 + 18 * X := by
    rw [ohLadder (g + 1) (6 * n), ← hX]; ring
  have hu1 : shortcutStep (1 + 18 * X) = 59 + 96 * s := by
    rw [stepO (1 + 18 * X) (9 * X) (27 * X + 2) (by ring) (by ring)]; omega
  have hu2 : shortcutStep (59 + 96 * s) = 89 + 144 * s :=
    stepO (59 + 96 * s) (29 + 48 * s) (89 + 144 * s) (by ring) (by ring)
  have hu3 : shortcutStep (89 + 144 * s) = 134 + 216 * s :=
    stepO (89 + 144 * s) (44 + 72 * s) (134 + 216 * s) (by ring) (by ring)
  have hu4 : shortcutStep (134 + 216 * s) = 67 + 108 * s :=
    stepE (134 + 216 * s) (67 + 108 * s) (by ring)
  have hu5 : shortcutStep (67 + 108 * s) = 101 + 162 * s :=
    stepO (67 + 108 * s) (33 + 54 * s) (101 + 162 * s) (by ring) (by ring)
  have hUorbit : shortcutStep^[2 * (g + 2) + 4] (9 * C - 1) = 101 + 162 * s := by
    have e2 : 2 * (g + 2) + 4 = 5 + (2 * (g + 1) + 1) := by ring
    rw [e2, Function.iterate_add_apply, Function.iterate_add_apply, it1, hu0, hladU, it5,
      hu1, hu2, hu3, hu4, hu5]
  -- the two ends, in the shape the task states them
  have htgt1 : (3 * B + 4) / 8 = 8 + 12 * s := by omega
  have htgt2 : (81 * B - 4) / 16 = 101 + 162 * s := by omega
  -- the labels
  have hlabB : P B ↔ P (8 + 12 * s) := by rw [← hBorbit]; exact iter_label hp 3 B
  have hlabC : P C ↔ P (8 + 12 * s) := by rw [← hCorbit]; exact iter_label hp _ C
  have hlabUB : P (9 * B - 1) ↔ P (101 + 162 * s) := by
    rw [← hUBorbit]; exact iter_label hp 4 (9 * B - 1)
  have hlabUC : P (9 * C - 1) ↔ P (101 + 162 * s) := by
    rw [← hUorbit]; exact iter_label hp _ (9 * C - 1)
  have hlow : P B ↔ P C := hlabB.trans hlabC.symm
  have hupp : P (9 * B - 1) ↔ P (9 * C - 1) := hlabUB.trans hlabUC.symm
  refine ⟨hB288, hC144, hBpos, hCpos, by rw [hBorbit, htgt1], by rw [hCorbit, htgt1],
    by rw [hUBorbit, htgt2], by rw [hUorbit, htgt2], hlow, hupp, iff_congr hlow hupp, ?_⟩
  -- the original Three prices, from e = 4 on
  intro he4
  obtain ⟨g', hg'⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  subst hg'
  -- B < C
  have hgap := gap_lt (g' + 2 + 2) he4
  have hm : (3 * 3 ^ (g' + 2 + 2) + 13) * n ≤ 4 ^ (g' + 2 + 2) * n :=
    Nat.mul_le_mul hgap (le_refl n)
  have hm2 : 27 * X + 13 * n ≤ 16 * Y := by
    have expand : (3 * 3 ^ (g' + 2 + 2) + 13) * n = 3 * (3 ^ (g' + 2 + 2) * n) + 13 * n := by ring
    rw [expand, h3e, h4e] at hm
    omega
  have hBC : B < C := by omega
  -- 128 B < 122 C
  have hprice : 128 * B < 122 * C := by
    rcases Nat.lt_or_ge (g' + 2 + 2) 5 with h5 | h5
    · -- e = 4: the mod-32 hypothesis forces n % 32 = 3, so n ≥ 3
      have hg0 : g' = 0 := by omega
      subst hg0
      have hXn : X = 9 * n := by rw [← hX]; norm_num
      have hYn : Y = 16 * n := by rw [← hY]; norm_num
      have hn3 : 3 ≤ n := by omega
      omega
    · have hpr := gap_price (g' + 2 + 2) h5
      have hm3 : (384 * 3 ^ (g' + 2 + 2) + 263) * n ≤ 122 * 4 ^ (g' + 2 + 2) * n :=
        Nat.mul_le_mul hpr (le_refl n)
      have ex1 : (384 * 3 ^ (g' + 2 + 2) + 263) * n
          = 384 * (3 ^ (g' + 2 + 2) * n) + 263 * n := by ring
      have ex2 : 122 * 4 ^ (g' + 2 + 2) * n = 122 * (4 ^ (g' + 2 + 2) * n) := by ring
      rw [ex1, ex2, h3e, h4e] at hm3
      omega
  -- ((C - 91)/144) % 8 = 5
  have hslot : (C - 91) / 144 % 8 = 5 := by
    obtain ⟨Z, hZ⟩ : ∃ Z, Y = 16 * Z := ⟨4 ^ g' * n, by rw [← hY]; ring⟩
    have hZ27 : Z % 27 = 23 := by omega
    have hC1152 : C % 1152 = 811 := by omega
    omega
  exact ⟨hBC, hprice, hslot, fun h => (iff_congr hlow hupp).mp h⟩

/-- The same statement with `C` written as the literal quotient `(1 + 4^e n)/3`. -/
theorem paired_correspondence_div {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (e n : ℕ) (he : 2 ≤ e) (hn : 0 < n)
    (h32 : 3 ^ e * n % 32 = 19) (h27 : 4 ^ e * n % 27 = 2) :
    (1 + 3 ^ e * n) % 288 = 244 ∧ ((1 + 4 ^ e * n) / 3) % 144 = 91 ∧
      0 < 1 + 3 ^ e * n ∧ 0 < (1 + 4 ^ e * n) / 3 ∧
      shortcutStep^[3] (1 + 3 ^ e * n) = (3 * (1 + 3 ^ e * n) + 4) / 8 ∧
      shortcutStep^[2 * e + 3] ((1 + 4 ^ e * n) / 3) = (3 * (1 + 3 ^ e * n) + 4) / 8 ∧
      shortcutStep^[4] (9 * (1 + 3 ^ e * n) - 1) = (81 * (1 + 3 ^ e * n) - 4) / 16 ∧
      shortcutStep^[2 * e + 4] (9 * ((1 + 4 ^ e * n) / 3) - 1)
        = (81 * (1 + 3 ^ e * n) - 4) / 16 ∧
      (P (1 + 3 ^ e * n) ↔ P ((1 + 4 ^ e * n) / 3)) ∧
      (P (9 * (1 + 3 ^ e * n) - 1) ↔ P (9 * ((1 + 4 ^ e * n) / 3) - 1)) ∧
      ((P (1 + 3 ^ e * n) ↔ P (9 * (1 + 3 ^ e * n) - 1)) ↔
        (P ((1 + 4 ^ e * n) / 3) ↔ P (9 * ((1 + 4 ^ e * n) / 3) - 1))) ∧
      (4 ≤ e → 1 + 3 ^ e * n < (1 + 4 ^ e * n) / 3 ∧
        128 * (1 + 3 ^ e * n) < 122 * ((1 + 4 ^ e * n) / 3) ∧
        ((1 + 4 ^ e * n) / 3 - 91) / 144 % 8 = 5 ∧
        ((P (1 + 3 ^ e * n) ↔ P (9 * (1 + 3 ^ e * n) - 1)) →
          (P ((1 + 4 ^ e * n) / 3) ↔ P (9 * ((1 + 4 ^ e * n) / 3) - 1)))) := by
  have hdvd := three_dvd_one_add e n h27
  have hC : 3 * ((1 + 4 ^ e * n) / 3) = 1 + 4 ^ e * n := Nat.mul_div_cancel' hdvd
  exact paired_correspondence hp e n (1 + 3 ^ e * n) ((1 + 4 ^ e * n) / 3) he hn h32 h27 rfl hC

#print axioms three_dvd_one_add
#print axioms paired_correspondence
#print axioms paired_correspondence_div
-- END

end CollatzConjecture.TriplingThreeVariableDepth303
