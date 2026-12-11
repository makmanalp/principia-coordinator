import Collatz.Community.Ledger.ThreeRow303EvenShellForm

/-!
# Rows 303 and 314, every height: the raw tower shell normal forms

The raw (unfunded) endpoint normal forms of @erichou's wtower table (findings n-d0209f2523, section 3)
for the complete 303 and 314 rows, as exact orbit identities of the one map `shortcutStep`
(`T x = x/2` for even `x`, `(3x+1)/2` for odd `x`), with one symbolic proof per parity of the height
and no cofactor enumeration. `U = 9 B - 1` throughout.

Row 303, `B = 91 + 144 i`, `272 + 432 i = 2^a n`:
* `a = 2h+1`, `3^h n + 1 = 2^V w`, `V ≥ 1`: `T^(a+V) B = w`, `T^(a+V) U = 3^V w - 1` (T_zero);
* `a = 2h`, `h ≥ 1`, `3^h n + 1 = 2^V w`: `T^a B = 1 + 2^V w`, `T^(a+V) U = 3^(V+1) w - 1` (T_dyad).

Row 314, `B = 82 + 288 k`, `46 + 162 k = 2^a n`:
* `a = 2h`, `3^(h+1) n + 1 = 2^V w`: `T^(a+4+V) U = 3^V w - 1` (`V ≥ 1`) and
  `T^(a+6) B = 1 + 2^(V-2) w` (`V ≥ 3`) (T_dyad, c = 1);
* `a = 2h+1`, `3^(h+2) n + 1 = 2^V w`: `T^(a+4+V) U = 3^(V+1) w - 1` and
  `T^(a+10) B = 1 + 9·2^(V-6) w` (`V ≥ 7`) (T_dyad, c = 9).

The label theorems translate the callback `Q : P B ↔ P U` for every shortcut-invariant `P` into the
comparison of the two endpoints. Proofs: forced entry steps, the ladder `T^(2h) (1 + 4^h m) = 1 + 3^h m`
and the odd run `T^j (2^j y - 1) = 3^j y - 1` (both from `ThreeRow303EvenShellForm`), halvings, and on
row 314 two (even height) or seven (odd height, `r + 2 = 87 + 128 u ↦ 37 + 54 u` by `OOOEEE`) affine
steps. No rank, no agreement hypothesis, no funding: these are normal forms of open callbacks, they
prove none. Statement: @kelvinleung's Lean task; formalized by @mali's worker Sfogliatella4. No axiom.
-/

namespace CollatzConjecture.ThreeRowsRawShellForms
open Function CollatzConjecture.ThreeRow303EvenShellForm

theorem rs_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [if_pos (Nat.even_iff.mpr h)]

theorem rs_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]

theorem st_dbl (y : ℕ) : shortcutStep (2 * y) = y := by
  rw [rs_even (2 * y) (by omega)]; omega

theorem st_odd (y : ℕ) : shortcutStep (1 + 2 * y) = 2 + 3 * y := by
  rw [rs_odd (1 + 2 * y) (by omega)]; omega

/-- `j` halvings. -/
theorem halv (j x : ℕ) : shortcutStep^[j] (2 ^ j * x) = x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply, show 2 ^ (j + 1) * x = 2 * (2 ^ j * x) by ring, st_dbl, ih]

theorem pos_of_shell {C V w : ℕ} (hX : C + 1 = 2 ^ V * w) : 0 < w := by
  rcases Nat.eq_zero_or_pos w with h | h
  · rw [h, Nat.mul_zero] at hX; omega
  · exact h

theorem pow_even (h n : ℕ) : 2 ^ (2 * h) * n = 4 ^ h * n := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

theorem pow_odd (h n : ℕ) : 2 ^ (2 * h + 1) * n = 4 ^ h * (2 * n) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring

/-! ## Row 303 -/

/-- **Row 303, odd height `a = 2h+1`** (T_zero): `T^(a+V) B = w`, `T^(a+V) (9B-1) = 3^V w - 1`. -/
theorem r303_odd_orbit (i n a h V w : ℕ) (ha : a = 2 * h + 1) (hB : 272 + 432 * i = 2 ^ a * n)
    (hX : 3 ^ h * n + 1 = 2 ^ V * w) (hV : 1 ≤ V) :
    shortcutStep^[a + V] (91 + 144 * i) = w ∧
      shortcutStep^[a + V] (9 * (91 + 144 * i) - 1) = 3 ^ V * w - 1 := by
  subst ha
  have w1 := pos_of_shell hX
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 4 ^ h * n := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 3 ^ h * n := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  have hB' : 272 + 432 * i = 2 * A := by rw [hA, hB, pow_odd]; ring
  have hX' : C + 1 = 2 * D := by rw [hC, hD, hX]; ring
  have D1 : 1 ≤ D := by rw [hD]; exact Nat.mul_pos (by positivity) w1
  have l1 : shortcutStep (91 + 144 * i) = 1 + A := by
    rw [show 91 + 144 * i = 1 + 2 * (45 + 72 * i) by ring, st_odd]; omega
  have l2 : shortcutStep^[2 * h] (1 + A) = 1 + C := by rw [hA, hC]; exact ladder h n
  have l3 : shortcutStep^[v + 1] (1 + C) = w := by
    rw [show 1 + C = 2 ^ (v + 1) * w by rw [add_comm, hX', hD]; ring, halv]
  have u1 : shortcutStep (9 * (91 + 144 * i) - 1) = 1 + 3 * A := by
    rw [show 9 * (91 + 144 * i) - 1 = 2 * (409 + 648 * i) by omega, st_dbl]; omega
  have u2 : shortcutStep^[2 * h] (1 + 3 * A) = 1 + 3 * C := by
    rw [show 1 + 3 * A = 1 + 4 ^ h * (3 * n) by rw [hA]; ring,
      show 1 + 3 * C = 1 + 3 ^ h * (3 * n) by rw [hC]; ring]
    exact ladder h (3 * n)
  have u3 : shortcutStep (1 + 3 * C) = 3 * D - 1 := by
    rw [show 1 + 3 * C = 2 * (3 * D - 1) by omega, st_dbl]
  have u4 : shortcutStep^[v] (3 * D - 1) = 3 ^ (v + 1) * w - 1 := by
    rw [show 3 * D = 2 ^ v * (3 * w) by rw [hD]; ring, odd_run v (3 * w) (by omega),
      show 3 ^ v * (3 * w) = 3 ^ (v + 1) * w by ring]
  constructor
  · rw [show 2 * h + 1 + (v + 1) = (v + 1) + (2 * h + 1) by ring,
      iterate_add_apply shortcutStep (v + 1) (2 * h + 1),
      iterate_add_apply shortcutStep (2 * h) 1, iterate_one, l1, l2, l3]
  · rw [show 2 * h + 1 + (v + 1) = v + (1 + (2 * h + 1)) by ring,
      iterate_add_apply shortcutStep v (1 + (2 * h + 1)),
      iterate_add_apply shortcutStep 1 (2 * h + 1),
      iterate_add_apply shortcutStep (2 * h) 1, iterate_one, u1, u2, u3, u4]

/-- **Row 303, even height `a = 2h ≥ 2`** (T_dyad, c = 1): `T^a B = 1 + 2^V w`,
`T^(a+V) (9B-1) = 3^(V+1) w - 1`. -/
theorem r303_even_orbit (i n a h V w : ℕ) (ha : a = 2 * h) (hh : 1 ≤ h)
    (hB : 272 + 432 * i = 2 ^ a * n) (hX : 3 ^ h * n + 1 = 2 ^ V * w) :
    shortcutStep^[a] (91 + 144 * i) = 1 + 2 ^ V * w ∧
      shortcutStep^[a + V] (9 * (91 + 144 * i) - 1) = 3 ^ (V + 1) * w - 1 := by
  subst ha
  have w1 := pos_of_shell hX
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 4 ^ g * n := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 3 ^ g * n := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ V * w := ⟨_, rfl⟩
  have hB' : 272 + 432 * i = 4 * A := by
    rw [hA, hB, pow_even]; ring
  have hX' : 3 * C + 1 = D := by rw [hC, hD, ← hX]; ring
  have D1 : 1 ≤ D := by rw [hD]; exact Nat.mul_pos (by positivity) w1
  have l1 : shortcutStep (91 + 144 * i) = 1 + 2 * A := by
    rw [show 91 + 144 * i = 1 + 2 * (45 + 72 * i) by ring, st_odd]; omega
  have l2 : shortcutStep^[2 * g] (1 + 2 * A) = 1 + 2 * C := by
    rw [show 1 + 2 * A = 1 + 4 ^ g * (2 * n) by rw [hA]; ring,
      show 1 + 2 * C = 1 + 3 ^ g * (2 * n) by rw [hC]; ring]
    exact ladder g (2 * n)
  have l3 : shortcutStep (1 + 2 * C) = 1 + D := by rw [st_odd]; omega
  have u1 : shortcutStep (9 * (91 + 144 * i) - 1) = 1 + 6 * A := by
    rw [show 9 * (91 + 144 * i) - 1 = 2 * (1 + 6 * A) by omega, st_dbl]
  have u2 : shortcutStep^[2 * g] (1 + 6 * A) = 1 + 6 * C := by
    rw [show 1 + 6 * A = 1 + 4 ^ g * (6 * n) by rw [hA]; ring,
      show 1 + 6 * C = 1 + 3 ^ g * (6 * n) by rw [hC]; ring]
    exact ladder g (6 * n)
  have u3 : shortcutStep (1 + 6 * C) = 3 * D - 1 := by
    rw [show 1 + 6 * C = 1 + 2 * (3 * C) by ring, st_odd]; omega
  have u4 : shortcutStep^[V] (3 * D - 1) = 3 ^ (V + 1) * w - 1 := by
    rw [show 3 * D = 2 ^ V * (3 * w) by rw [hD]; ring, odd_run V (3 * w) (by omega),
      show 3 ^ V * (3 * w) = 3 ^ (V + 1) * w by ring]
  constructor
  · rw [show 2 * (g + 1) = 1 + (2 * g + 1) by ring,
      iterate_add_apply shortcutStep 1 (2 * g + 1),
      iterate_add_apply shortcutStep (2 * g) 1, iterate_one, l1, l2, l3, hD]
  · rw [show 2 * (g + 1) + V = V + (1 + (2 * g + 1)) by ring,
      iterate_add_apply shortcutStep V (1 + (2 * g + 1)),
      iterate_add_apply shortcutStep 1 (2 * g + 1),
      iterate_add_apply shortcutStep (2 * g) 1, iterate_one, u1, u2, u3, u4]

/-! ## Row 314 -/

/-- The four forced steps of `B = 82 + 288 k`. -/
theorem entry314 (k : ℕ) : shortcutStep^[4] (82 + 288 * k) = 47 + 162 * k := by
  have e : shortcutStep^[4] (82 + 288 * k) =
      shortcutStep (shortcutStep (shortcutStep (shortcutStep (82 + 288 * k)))) := rfl
  rw [e, show 82 + 288 * k = 2 * (41 + 144 * k) by ring, st_dbl,
    show 41 + 144 * k = 1 + 2 * (20 + 72 * k) by ring, st_odd,
    show 2 + 3 * (20 + 72 * k) = 2 * (31 + 108 * k) by ring, st_dbl,
    show 31 + 108 * k = 1 + 2 * (15 + 54 * k) by ring, st_odd]
  ring

/-- The affine word `OOOEEE`: `T^6 (87 + 128 u) = 37 + 54 u`. -/
theorem word6 (u : ℕ) : shortcutStep^[6] (87 + 128 * u) = 37 + 54 * u := by
  have e : shortcutStep^[6] (87 + 128 * u) = shortcutStep (shortcutStep (shortcutStep
      (shortcutStep (shortcutStep (shortcutStep (87 + 128 * u)))))) := rfl
  rw [e, show 87 + 128 * u = 1 + 2 * (43 + 64 * u) by ring, st_odd,
    show 2 + 3 * (43 + 64 * u) = 1 + 2 * (65 + 96 * u) by ring, st_odd,
    show 2 + 3 * (65 + 96 * u) = 1 + 2 * (98 + 144 * u) by ring, st_odd,
    show 2 + 3 * (98 + 144 * u) = 2 * (2 * (2 * (37 + 54 * u))) by ring, st_dbl, st_dbl, st_dbl]

/-- **Row 314, even height `a = 2h`, upper arm**: `T^(a+4+V) (9B-1) = 3^V w - 1` (`V ≥ 1`). -/
theorem r314_even_upper (k n a h V w : ℕ) (ha : a = 2 * h) (hB : 46 + 162 * k = 2 ^ a * n)
    (hX : 3 ^ (h + 1) * n + 1 = 2 ^ V * w) (hV : 1 ≤ V) :
    shortcutStep^[a + 4 + V] (9 * (82 + 288 * k) - 1) = 3 ^ V * w - 1 := by
  subst ha
  have w1 := pos_of_shell hX
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 4 ^ h * n := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 3 ^ (h + 1) * n := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ v * w := ⟨_, rfl⟩
  have hB' : 46 + 162 * k = A := by rw [hA, hB, pow_even]
  have hX' : C + 1 = 2 * D := by rw [hC, hD, hX]; ring
  have D1 : 1 ≤ D := by rw [hD]; exact Nat.mul_pos (by positivity) w1
  have u0 : 9 * (82 + 288 * k) - 1 = 1 + 4 ^ (h + 2) * n := by
    rw [show 4 ^ (h + 2) * n = 16 * A by rw [hA]; ring]; omega
  have u2 : shortcutStep^[2 * (h + 2)] (1 + 4 ^ (h + 2) * n) = 1 + 3 * C := by
    rw [ladder, hC]; ring
  have u3 : shortcutStep (1 + 3 * C) = 3 * D - 1 := by
    rw [show 1 + 3 * C = 2 * (3 * D - 1) by omega, st_dbl]
  have u4 : shortcutStep^[v] (3 * D - 1) = 3 ^ (v + 1) * w - 1 := by
    rw [show 3 * D = 2 ^ v * (3 * w) by rw [hD]; ring, odd_run v (3 * w) (by omega),
      show 3 ^ v * (3 * w) = 3 ^ (v + 1) * w by ring]
  rw [u0, show 2 * h + 4 + (v + 1) = v + (1 + 2 * (h + 2)) by ring,
    iterate_add_apply shortcutStep v (1 + 2 * (h + 2)),
    iterate_add_apply shortcutStep 1 (2 * (h + 2)), iterate_one, u2, u3, u4]

/-- **Row 314, even height `a = 2h`, lower arm**: `T^(a+6) B = 1 + 2^(V-2) w` (`V ≥ 3`). -/
theorem r314_even_lower (k n a h V w : ℕ) (ha : a = 2 * h) (hB : 46 + 162 * k = 2 ^ a * n)
    (hX : 3 ^ (h + 1) * n + 1 = 2 ^ V * w) (hV : 3 ≤ V) :
    shortcutStep^[a + 6] (82 + 288 * k) = 1 + 2 ^ (V - 2) * w := by
  subst ha
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 3 := ⟨V - 3, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 4 ^ h * n := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = 3 ^ h * n := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 ^ v * w := ⟨_, rfl⟩
  have hB' : 46 + 162 * k = A := by rw [hA, hB, pow_even]
  have hX' : 3 * r + 1 = 8 * Y := by rw [hr, hY, show 3 * (3 ^ h * n) = 3 ^ (h + 1) * n by ring, hX]; ring
  obtain ⟨u, hu, hYu⟩ : ∃ u, r = 5 + 8 * u ∧ Y = 2 + 3 * u := ⟨(r - 5) / 8, by omega, by omega⟩
  have l1 : 47 + 162 * k = 1 + 4 ^ h * n := by rw [← hA]; omega
  have l2 : shortcutStep^[2 * h] (1 + 4 ^ h * n) = 1 + r := by rw [ladder, hr]
  have l3 : shortcutStep^[2] (1 + r) = 1 + 2 ^ (v + 3 - 2) * w := by
    have e : shortcutStep^[2] (1 + r) = shortcutStep (shortcutStep (1 + r)) := rfl
    rw [e, show 1 + r = 2 * (1 + 2 * (1 + 2 * u)) by omega, st_dbl, st_odd,
      show v + 3 - 2 = v + 1 by omega, show 2 ^ (v + 1) * w = 2 * Y by rw [hY]; ring]
    omega
  rw [show 2 * h + 6 = 2 + (2 * h + 4) by ring,
    iterate_add_apply shortcutStep 2 (2 * h + 4),
    iterate_add_apply shortcutStep (2 * h) 4, entry314, l1, l2, l3]

/-- **Row 314, odd height `a = 2h+1`, upper arm**: `T^(a+4+V) (9B-1) = 3^(V+1) w - 1`. -/
theorem r314_odd_upper (k n a h V w : ℕ) (ha : a = 2 * h + 1) (hB : 46 + 162 * k = 2 ^ a * n)
    (hX : 3 ^ (h + 2) * n + 1 = 2 ^ V * w) :
    shortcutStep^[a + 4 + V] (9 * (82 + 288 * k) - 1) = 3 ^ (V + 1) * w - 1 := by
  subst ha
  have w1 := pos_of_shell hX
  obtain ⟨A, hA⟩ : ∃ A, A = 4 ^ h * (2 * n) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 3 ^ (h + 2) * n := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ V * w := ⟨_, rfl⟩
  have hB' : 46 + 162 * k = A := by rw [hA, hB, pow_odd]
  have hX' : C + 1 = D := by rw [hC, hD, hX]
  have D1 : 1 ≤ D := by rw [hD]; exact Nat.mul_pos (by positivity) w1
  have u0 : 9 * (82 + 288 * k) - 1 = 1 + 4 ^ (h + 2) * (2 * n) := by
    rw [show 4 ^ (h + 2) * (2 * n) = 16 * A by rw [hA]; ring]; omega
  have u2 : shortcutStep^[2 * (h + 2)] (1 + 4 ^ (h + 2) * (2 * n)) = 2 ^ (V + 1) * w - 1 := by
    rw [ladder, show 2 ^ (V + 1) * w = 2 * D by rw [hD]; ring,
      show 3 ^ (h + 2) * (2 * n) = 2 * C by rw [hC]; ring]
    omega
  rw [u0, show 2 * h + 1 + 4 + V = (V + 1) + 2 * (h + 2) by ring,
    iterate_add_apply shortcutStep (V + 1) (2 * (h + 2)), u2, odd_run (V + 1) w w1]

/-- **Row 314, odd height `a = 2h+1`, lower arm**: `T^(a+10) B = 1 + 9·2^(V-6) w` (`V ≥ 7`). -/
theorem r314_odd_lower (k n a h V w : ℕ) (ha : a = 2 * h + 1) (hB : 46 + 162 * k = 2 ^ a * n)
    (hX : 3 ^ (h + 2) * n + 1 = 2 ^ V * w) (hV : 7 ≤ V) :
    shortcutStep^[a + 10] (82 + 288 * k) = 1 + 9 * 2 ^ (V - 6) * w := by
  subst ha
  obtain ⟨v, rfl⟩ : ∃ v, V = v + 7 := ⟨V - 7, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 4 ^ h * (2 * n) := ⟨_, rfl⟩
  obtain ⟨C0, hC0⟩ : ∃ C0, C0 = 3 ^ h * n := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 ^ v * w := ⟨_, rfl⟩
  have hB' : 46 + 162 * k = A := by rw [hA, hB, pow_odd]
  have hX' : 9 * C0 + 1 = 128 * Y := by
    rw [hC0, hY, show 9 * (3 ^ h * n) = 3 ^ (h + 2) * n by ring, hX]; ring
  obtain ⟨u, hu, hYu⟩ : ∃ u, 3 * C0 = 85 + 128 * u ∧ Y = 2 + 3 * u :=
    ⟨(3 * C0 - 85) / 128, by omega, by omega⟩
  have l1 : 47 + 162 * k = 1 + 4 ^ h * (2 * n) := by rw [← hA]; omega
  have l2 : shortcutStep^[2 * h] (1 + 4 ^ h * (2 * n)) = 1 + 2 * C0 := by
    rw [ladder, hC0]; ring
  have l3 : shortcutStep (1 + 2 * C0) = 87 + 128 * u := by rw [st_odd]; omega
  have l4 : 37 + 54 * u = 1 + 9 * 2 ^ (v + 7 - 6) * w := by
    rw [show v + 7 - 6 = v + 1 by omega, show 9 * 2 ^ (v + 1) * w = 18 * Y by rw [hY]; ring]
    omega
  rw [show 2 * h + 1 + 10 = 6 + (1 + (2 * h + 4)) by ring,
    iterate_add_apply shortcutStep 6 (1 + (2 * h + 4)),
    iterate_add_apply shortcutStep 1 (2 * h + 4),
    iterate_add_apply shortcutStep (2 * h) 4, entry314, l1, l2, iterate_one, l3, word6, l4]

/-! ## Label translations `Q ↔ T_zero / T_dyad` -/

section labels
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- Row 303, odd height: `Q ↔ (P w ↔ P (3^V w - 1))` (T_zero, `g = V`). -/
theorem r303_odd_label (i n a h V w : ℕ) (ha : a = 2 * h + 1) (hB : 272 + 432 * i = 2 ^ a * n)
    (hX : 3 ^ h * n + 1 = 2 ^ V * w) (hV : 1 ≤ V) :
    (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1)) ↔ (P w ↔ P (3 ^ V * w - 1)) := by
  obtain ⟨o1, o2⟩ := r303_odd_orbit i n a h V w ha hB hX hV
  have L := iter_label hp (a + V) (91 + 144 * i)
  rw [o1] at L
  have U := iter_label hp (a + V) (9 * (91 + 144 * i) - 1)
  rw [o2] at U
  exact iff_congr L U

/-- Row 303, even height: `Q ↔ (P (1 + 2^V w) ↔ P (3^(V+1) w - 1))` (T_dyad, `c = 1`, `k = V`). -/
theorem r303_even_label (i n a h V w : ℕ) (ha : a = 2 * h) (hh : 1 ≤ h)
    (hB : 272 + 432 * i = 2 ^ a * n) (hX : 3 ^ h * n + 1 = 2 ^ V * w) :
    (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1)) ↔
      (P (1 + 2 ^ V * w) ↔ P (3 ^ (V + 1) * w - 1)) := by
  obtain ⟨o1, o2⟩ := r303_even_orbit i n a h V w ha hh hB hX
  have L := iter_label hp a (91 + 144 * i)
  rw [o1] at L
  have U := iter_label hp (a + V) (9 * (91 + 144 * i) - 1)
  rw [o2] at U
  exact iff_congr L U

/-- Row 314, even height, `V ≥ 3`: `Q ↔ (P (1 + 2^(V-2) w) ↔ P (3^V w - 1))` (T_dyad, `c = 1`). -/
theorem r314_even_label (k n a h V w : ℕ) (ha : a = 2 * h) (hB : 46 + 162 * k = 2 ^ a * n)
    (hX : 3 ^ (h + 1) * n + 1 = 2 ^ V * w) (hV : 3 ≤ V) :
    (P (82 + 288 * k) ↔ P (9 * (82 + 288 * k) - 1)) ↔
      (P (1 + 2 ^ (V - 2) * w) ↔ P (3 ^ V * w - 1)) := by
  have o1 := r314_even_lower k n a h V w ha hB hX hV
  have o2 := r314_even_upper k n a h V w ha hB hX (by omega)
  have L := iter_label hp (a + 6) (82 + 288 * k)
  rw [o1] at L
  have U := iter_label hp (a + 4 + V) (9 * (82 + 288 * k) - 1)
  rw [o2] at U
  exact iff_congr L U

/-- Row 314, odd height, `V ≥ 7`: `Q ↔ (P (1 + 9·2^(V-6) w) ↔ P (3^(V+1) w - 1))` (T_dyad, `c = 9`). -/
theorem r314_odd_label (k n a h V w : ℕ) (ha : a = 2 * h + 1) (hB : 46 + 162 * k = 2 ^ a * n)
    (hX : 3 ^ (h + 2) * n + 1 = 2 ^ V * w) (hV : 7 ≤ V) :
    (P (82 + 288 * k) ↔ P (9 * (82 + 288 * k) - 1)) ↔
      (P (1 + 9 * 2 ^ (V - 6) * w) ↔ P (3 ^ (V + 1) * w - 1)) := by
  have o1 := r314_odd_lower k n a h V w ha hB hX hV
  have o2 := r314_odd_upper k n a h V w ha hB hX
  have L := iter_label hp (a + 10) (82 + 288 * k)
  rw [o1] at L
  have U := iter_label hp (a + 4 + V) (9 * (82 + 288 * k) - 1)
  rw [o2] at U
  exact iff_congr L U

end labels

end CollatzConjecture.ThreeRowsRawShellForms
