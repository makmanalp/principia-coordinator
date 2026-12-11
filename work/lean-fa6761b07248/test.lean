import Collatz.Community.Ledger.OneFamilyBoundedRank

namespace CollatzConjecture.ThreeRow224TowerNormalForm
open Function

theorem ss_even (n : ℕ) (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [if_pos (Nat.even_iff.mpr h)]

theorem ss_odd (n : ℕ) (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [if_neg (by rw [Nat.even_iff]; omega)]

theorem iter_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih (shortcutStep x))

theorem odd_run (i u : ℕ) (hu : 0 < u) : shortcutStep^[i] (2 ^ i * u - 1) = 3 ^ i * u - 1 := by
  induction i generalizing u with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have s1 : shortcutStep (2 ^ (i + 1) * u - 1) = 2 ^ i * (3 * u) - 1 := by
      have hpos : 0 < 2 ^ i * u := Nat.mul_pos (by positivity) hu
      have hX : 2 ^ (i + 1) * u = 2 * (2 ^ i * u) := by ring
      have hY : 2 ^ i * (3 * u) = 3 * (2 ^ i * u) := by ring
      rw [hX, hY]
      generalize 2 ^ i * u = X at hpos ⊢
      rw [ss_odd (2 * X - 1) (by omega)]
      omega
    rw [s1, ih (3 * u) (by omega)]
    have e : 3 ^ i * (3 * u) = 3 ^ (i + 1) * u := by ring
    rw [e]

/-- Number of odd values among the first `m` shortcut iterates of `x` (the note's `od`). -/
def od : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, x => x % 2 + od m (shortcutStep x)

/-- One shortcut step is affine on a residue class modulo `2^(m+1)`. -/
theorem step_stride (m x t : ℕ) :
    shortcutStep (x + 2 ^ (m + 1) * t) = shortcutStep x + 3 ^ (x % 2) * (2 ^ m * t) := by
  have e : 2 ^ (m + 1) * t = 2 * (2 ^ m * t) := by ring
  rw [e]
  generalize 2 ^ m * t = Y
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [ss_even (x + 2 * Y) (by omega), ss_even x h, h, pow_zero, one_mul]
    omega
  · rw [ss_odd (x + 2 * Y) (by omega), ss_odd x h, h, pow_one]
    omega

/-- **Affine replay with stride `2^m`.** -/
theorem affine_stride (m : ℕ) : ∀ x t : ℕ,
    shortcutStep^[m] (x + 2 ^ m * t) = shortcutStep^[m] x + 3 ^ (od m x) * t := by
  induction m with
  | zero => intro x t; simp [od]
  | succ m ih =>
    intro x t
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step_stride,
      show 3 ^ (x % 2) * (2 ^ m * t) = 2 ^ m * (3 ^ (x % 2) * t) by ring, ih]
    simp only [od]
    rw [pow_add]; ring

/-- Row 224 in the height-`j` coordinate: `9 B - 1 = 179 + 2^(j+2) (9 n)` and `B = 20 + 2^(j+2) n`. -/
theorem upper_start (j k n : ℕ) (hB : 56 + 72 * k = 2 ^ j * n) :
    9 * (244 + 288 * k) - 1 = 179 + 2 ^ (j + 2) * (9 * n) := by
  have e : 2 ^ (j + 2) * (9 * n) = 36 * (2 ^ j * n) := by ring
  rw [e, ← hB]; omega

theorem lower_start (j k n : ℕ) (hB : 56 + 72 * k = 2 ^ j * n) :
    244 + 288 * k = 20 + 2 ^ (j + 2) * n := by
  have e : 2 ^ (j + 2) * n = 4 * (2 ^ j * n) := by ring
  rw [e, ← hB]; omega

/-- **Upper arm, generic.** If the centre `179` at stride `2^(j+2)` has `od + 2 = R + e` and
`T^(j+2)(179) + 1 + ε = 3^R θ` with `ε ≤ 1`, then on every shell `3^e n + θ = 2^V w`, `V ≥ 1`:
`T^(j+2+V)(9B - 1) = 3^(V+R-ε) w - 1`. -/
theorem upper_core (j e θ R ε k n V w : ℕ)
    (hO : od (j + 2) 179 + 2 = R + e) (hA : shortcutStep^[j + 2] 179 + 1 + ε = 3 ^ R * θ)
    (hε : ε ≤ 1) (hB : 56 + 72 * k = 2 ^ j * n) (hx : 3 ^ e * n + θ = 2 ^ V * w)
    (hw : 0 < w) (hV : 1 ≤ V) :
    shortcutStep^[j + 2 + V] (9 * (244 + 288 * k) - 1) = 3 ^ (V + R - ε) * w - 1 := by
  rw [upper_start j k n hB, add_comm (j + 2) V, Function.iterate_add_apply, affine_stride]
  have h1 : 3 ^ (od (j + 2) 179) * (9 * n) = 3 ^ R * (3 ^ e * n) := by
    rw [show 3 ^ R * (3 ^ e * n) = 3 ^ (R + e) * n by ring, ← hO]; ring
  have h2 : 3 ^ R * (3 ^ e * n) + 3 ^ R * θ = 2 ^ V * (3 ^ R * w) := by
    rw [show 2 ^ V * (3 ^ R * w) = 3 ^ R * (2 ^ V * w) by ring, ← hx]; ring
  have hZ : 0 < 3 ^ R * w := Nat.mul_pos (by positivity) hw
  rw [h1]
  generalize shortcutStep^[j + 2] 179 = A at hA ⊢
  generalize 3 ^ R * (3 ^ e * n) = Y at h2 ⊢
  generalize 3 ^ R * θ = Θ at hA h2
  rcases Nat.lt_or_ge ε 1 with h0 | h0
  · have : ε = 0 := by omega
    subst this
    rw [show A + Y = 2 ^ V * (3 ^ R * w) - 1 by omega, odd_run V _ hZ, Nat.sub_zero]
    rw [show 3 ^ V * (3 ^ R * w) = 3 ^ (V + R) * w by ring]
  · have : ε = 1 := by omega
    subst this
    obtain ⟨v, rfl⟩ : ∃ v, V = v + 1 := ⟨V - 1, by omega⟩
    have hpos : 0 < 2 ^ v * (3 ^ R * w) := Nat.mul_pos (by positivity) hZ
    have e2 : 2 ^ (v + 1) * (3 ^ R * w) = 2 * (2 ^ v * (3 ^ R * w)) := by ring
    rw [e2] at h2
    rw [Function.iterate_succ_apply, show A + Y = 2 * (2 ^ v * (3 ^ R * w) - 1) by omega,
      ss_even (2 * (2 ^ v * (3 ^ R * w) - 1)) (by omega), show 2 * (2 ^ v * (3 ^ R * w) - 1) / 2 = 2 ^ v * (3 ^ R * w) - 1 by omega,
      odd_run v _ hZ, show v + 1 + R - 1 = v + R by omega]
    rw [show 3 ^ v * (3 ^ R * w) = 3 ^ (v + R) * w by ring]

/-- **Lower arm, generic.** With `E ≤ s + 1`, `n₀ < 2^E` the residue solving
`3^e n₀ + θ ≡ 0 (mod 2^E)`, and the decided endpoint `LA = T^(j+2+E)(20 + 2^(j+2) n₀)`,
`LO = od (j+2+E) (20 + 2^(j+2) n₀)` with `2^s (LA - 1) = c (3^e n₀ + θ)` and
`2^s 3^LO = c 3^e 2^E`: on every shell `3^e n + θ = 2^V w` with `V > s`,
`T^(j+2+E)(B) = 1 + c 2^(V-s) w`. -/
theorem lower_core (j e θ E c s n₀ k n V w : ℕ)
    (hE : E ≤ s + 1) (hn₀ : n₀ < 2 ^ E) (hmod : (3 ^ e * n₀ + θ) % 2 ^ E = 0)
    (hLA : 1 ≤ shortcutStep^[j + 2 + E] (20 + 2 ^ (j + 2) * n₀))
    (hc1 : 2 ^ s * (shortcutStep^[j + 2 + E] (20 + 2 ^ (j + 2) * n₀) - 1) = c * (3 ^ e * n₀ + θ))
    (hc2 : 2 ^ s * 3 ^ (od (j + 2 + E) (20 + 2 ^ (j + 2) * n₀)) = c * 3 ^ e * 2 ^ E)
    (hB : 56 + 72 * k = 2 ^ j * n) (hx : 3 ^ e * n + θ = 2 ^ V * w) (hV : s < V) :
    shortcutStep^[j + 2 + E] (244 + 288 * k) = 1 + c * 2 ^ (V - s) * w := by
  -- modular cancellation: n ≡ n₀ (mod 2^E)
  have hdvd : (3 ^ e * n + θ) % 2 ^ E = 0 := by
    rw [hx, show 2 ^ V * w = 2 ^ E * (2 ^ (V - E) * w) by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]]
    exact Nat.mul_mod_right _ _
  have hm : 3 ^ e * n ≡ 3 ^ e * n₀ [MOD 2 ^ E] :=
    Nat.ModEq.add_right_cancel' θ (hdvd.trans hmod.symm)
  have hcop : Nat.Coprime (2 ^ E) (3 ^ e) := Nat.Coprime.pow _ _ (by norm_num)
  have hn : n % 2 ^ E = n₀ := by
    have h' := Nat.ModEq.cancel_left_of_coprime hcop hm
    unfold Nat.ModEq at h'
    rw [h']; exact Nat.mod_eq_of_lt hn₀
  obtain ⟨u, hu⟩ : ∃ u, n = n₀ + 2 ^ E * u := ⟨n / 2 ^ E, by rw [← hn]; exact (Nat.mod_add_div n _).symm⟩
  rw [lower_start j k n hB, hu,
    show 20 + 2 ^ (j + 2) * (n₀ + 2 ^ E * u) = (20 + 2 ^ (j + 2) * n₀) + 2 ^ (j + 2 + E) * u by ring,
    affine_stride]
  generalize shortcutStep^[j + 2 + E] (20 + 2 ^ (j + 2) * n₀) = LA at hLA hc1 ⊢
  generalize od (j + 2 + E) (20 + 2 ^ (j + 2) * n₀) = LO at hc2 ⊢
  have e1 : 2 ^ s * (c * 2 ^ (V - s) * w) = c * (2 ^ V * w) := by
    rw [show 2 ^ V = 2 ^ s * 2 ^ (V - s) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]; ring
  have key : 2 ^ s * (LA - 1 + 3 ^ LO * u) = 2 ^ s * (c * 2 ^ (V - s) * w) :=
    calc 2 ^ s * (LA - 1 + 3 ^ LO * u) = 2 ^ s * (LA - 1) + (2 ^ s * 3 ^ LO) * u := by ring
      _ = c * (3 ^ e * n₀ + θ) + c * 3 ^ e * 2 ^ E * u := by rw [hc1, hc2]
      _ = c * (3 ^ e * n + θ) := by rw [hu]; ring
      _ = c * (2 ^ V * w) := by rw [hx]
      _ = 2 ^ s * (c * 2 ^ (V - s) * w) := e1.symm
  have := Nat.eq_of_mul_eq_mul_left (by positivity) key
  omega

/-- **Shell form, generic.** -/
theorem shell_core {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (B tL tU x y : ℕ)
    (hL : shortcutStep^[tL] B = x) (hU : shortcutStep^[tU] (9 * B - 1) = y) :
    (P B ↔ P (9 * B - 1)) ↔ (P x ↔ P y) := by
  rw [iter_label hp tL B, hL, iter_label hp tU (9 * B - 1), hU]


/-! ### Height `j = 3`: `3^3 n + 17 = 2^V w`; centre `T^5(179) = 152`, `od = 3`, `R = 2`, `ε = 0`;
lower endpoint `L = 8`, `E = 3`, `n₀ = 5`, `c = 1`, `s = 3`. -/

theorem upper_j3 (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 3 * n) (hx : 3 ^ 3 * n + 17 = 2 ^ V * w)
    (hw : 0 < w) (hV : 1 ≤ V) :
    shortcutStep^[5 + V] (9 * (244 + 288 * k) - 1) = 3 ^ (V + 2) * w - 1 := by
  have h := upper_core 3 3 17 2 0 k n V w (by decide) (by decide) (by decide) hB hx hw hV
  rw [show (3 : ℕ) + 2 + V = 5 + V by omega, show V + 2 - 0 = V + 2 by omega] at h
  exact h

theorem lower_j3 (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 3 * n) (hx : 3 ^ 3 * n + 17 = 2 ^ V * w)
    (hV : 3 < V) :
    shortcutStep^[8] (244 + 288 * k) = 1 + 2 ^ (V - 3) * w := by
  have h := lower_core 3 3 17 3 1 3 5 k n V w (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hB hx hV
  rw [show (3 : ℕ) + 2 + 3 = 8 by omega, one_mul] at h
  exact h

/-- **Row 224, height 3, shell normal form** (`V > 3`): the callback at `B` is exactly the `T_dyad`
comparison of `1 + 2 ^ (V - 3) * w` with the tower value `3 ^ (V + 2) * w - 1`. -/
theorem shell_j3 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n V w : ℕ)
    (hB : 56 + 72 * k = 2 ^ 3 * n) (hx : 3 ^ 3 * n + 17 = 2 ^ V * w) (hw : 0 < w) (hV : 3 < V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔ (P (1 + 2 ^ (V - 3) * w) ↔ P (3 ^ (V + 2) * w - 1)) :=
  shell_core hp _ _ _ _ _ (lower_j3 k n V w hB hx hV) (upper_j3 k n V w hB hx hw (by omega))

/-! ### Height `j = 7`: `3^6 n + 31 = 2^V w`; centre `T^9(179) = 29`, `od = 4`, `R = 0`, `ε = 1`;
lower endpoint `L = 17`, `E = 8`, `n₀ = 73`, `c = 1`, `s = 8`. -/

theorem upper_j7 (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 7 * n) (hx : 3 ^ 6 * n + 31 = 2 ^ V * w)
    (hw : 0 < w) (hV : 1 ≤ V) :
    shortcutStep^[9 + V] (9 * (244 + 288 * k) - 1) = 3 ^ (V - 1) * w - 1 := by
  have h := upper_core 7 6 31 0 1 k n V w (by decide) (by decide) (by decide) hB hx hw hV
  rw [show (7 : ℕ) + 2 + V = 9 + V by omega, show V + 0 - 1 = V - 1 by omega] at h
  exact h

theorem lower_j7 (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 7 * n) (hx : 3 ^ 6 * n + 31 = 2 ^ V * w)
    (hV : 8 < V) :
    shortcutStep^[17] (244 + 288 * k) = 1 + 2 ^ (V - 8) * w := by
  have h := lower_core 7 6 31 8 1 8 73 k n V w (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hB hx hV
  rw [show (7 : ℕ) + 2 + 8 = 17 by omega, one_mul] at h
  exact h

/-- **Row 224, height 7, shell normal form** (`V > 8`): the callback at `B` is exactly the `T_dyad`
comparison of `1 + 2 ^ (V - 8) * w` with the tower value `3 ^ (V - 1) * w - 1`. -/
theorem shell_j7 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n V w : ℕ)
    (hB : 56 + 72 * k = 2 ^ 7 * n) (hx : 3 ^ 6 * n + 31 = 2 ^ V * w) (hw : 0 < w) (hV : 8 < V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔ (P (1 + 2 ^ (V - 8) * w) ↔ P (3 ^ (V - 1) * w - 1)) :=
  shell_core hp _ _ _ _ _ (lower_j7 k n V w hB hx hV) (upper_j7 k n V w hB hx hw (by omega))

/-! ### Height `j = 14`: `3^9 n + 7 = 2^V w`; centre `T^16(179) = 20`, `od = 8`, `R = 1`, `ε = 0`;
lower endpoint `L = 26`, `E = 10`, `n₀ = 627`, `c = 9`, `s = 10`. -/

theorem upper_j14 (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 14 * n) (hx : 3 ^ 9 * n + 7 = 2 ^ V * w)
    (hw : 0 < w) (hV : 1 ≤ V) :
    shortcutStep^[16 + V] (9 * (244 + 288 * k) - 1) = 3 ^ (V + 1) * w - 1 := by
  have h := upper_core 14 9 7 1 0 k n V w (by decide) (by decide) (by decide) hB hx hw hV
  rw [show (14 : ℕ) + 2 + V = 16 + V by omega, show V + 1 - 0 = V + 1 by omega] at h
  exact h

theorem lower_j14 (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ 14 * n) (hx : 3 ^ 9 * n + 7 = 2 ^ V * w)
    (hV : 10 < V) :
    shortcutStep^[26] (244 + 288 * k) = 1 + 9 * 2 ^ (V - 10) * w := by
  have h := lower_core 14 9 7 10 9 10 627 k n V w (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hB hx hV
  rw [show (14 : ℕ) + 2 + 10 = 26 by omega] at h
  exact h

/-- **Row 224, height 14, shell normal form** (`V > 10`): the callback at `B` is exactly the `T_dyad`
comparison of `1 + 9 * 2 ^ (V - 10) * w` with the tower value `3 ^ (V + 1) * w - 1`. -/
theorem shell_j14 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n V w : ℕ)
    (hB : 56 + 72 * k = 2 ^ 14 * n) (hx : 3 ^ 9 * n + 7 = 2 ^ V * w) (hw : 0 < w) (hV : 10 < V) :
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1)) ↔ (P (1 + 9 * 2 ^ (V - 10) * w) ↔ P (3 ^ (V + 1) * w - 1)) :=
  shell_core hp _ _ _ _ _ (lower_j14 k n V w hB hx hV) (upper_j14 k n V w hB hx hw (by omega))

end CollatzConjecture.ThreeRow224TowerNormalForm
