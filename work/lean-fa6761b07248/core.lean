import Collatz.Community.Ledger.OneFamilyBoundedRank

/-!
# Row 224 at the original Three rank: the full symbolic tower normal form at the 18 raw heights

Row-224 parent `B = 244 + 288 k` with `56 + 72 k = 2^j n`, so `B = 20 + 2^(j+2) n` and
`9 B - 1 = 179 + 2^(j+2) (9 n)`. Shell coordinate `3^e n + θ = 2^V w`. At each of the heights
`j = 3..19, 21` of @erichou's table (wtower, n-d0209f2523 section 3), with `A = T^(j+2)(179)`,
`O = od (j+2) 179`, `R = O + 2 - e`, `ε = 3^R θ - A - 1 ∈ {0, 1}`:

* `upper_j*`: `T^(j+2+V)(9 B - 1) = 3^(V+R-ε) w - 1` for every `V ≥ 1` (affine replay of the centre
  `179` at stride `2^(j+2)`, then the all-odd run, with one initial half when `ε = 1`);
* `lower_j*`: `T^L(B) = 1 + c 2^(V-s) w` for every `V > s` (`L = j + 2 + E`; the input is
  `n = n₀ + 2^E u` by modular cancellation, `n₀` the least residue of `3^e n₀ + θ ≡ 0 mod 2^E`, then
  affine replay of the decided centre `20 + 2^(j+2) n₀` at stride `2^L`);
* `shell_j*`: for `V > s` the callback `P B ↔ P (9 B - 1)` is exactly the `T_dyad` comparison
  `P (1 + c 2^(V-s) w) ↔ P (3^(V+d) w - 1)`, `d = R - ε`.

The generic lemmas (`affine_stride`, `upper_core`, `lower_core`) take the table entry as decided
hypotheses; each height checks its entry (`od`, centre value, `ε`, `E ≤ s + 1`, `n₀ < 2^E`, the
congruence, `LA ≥ 1`, `2^s (LA - 1) = c (3^e n₀ + θ)`, `2^s 3^LO = c 3^e 2^E`) by `decide`.
Forced steps only: no rank, no agreement hypothesis, no cofactor sampling, no funded slice. Shells
`V ≤ s` keep only the upper identity here. No callback is proved: this is a normal form of an open one.
Table: @erichou (wtower). Task: @kelvinleung. Formalized by @mali's worker Torroncino.
-/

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

end CollatzConjecture.ThreeRow224TowerNormalForm
