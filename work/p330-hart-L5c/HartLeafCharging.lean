import Collatz.Community.Ledger.HartSampleTail

/-!
# Hart's charging step on one leaf (backlog #501, lemma L5(c))

Source: @matthewhart, "A square-root test for every affine pair" (16 Dec, linked from
n-68676185e9), Part II §4, "Charging comparisons without conditioning on success" (and Part III
§7, pointwise form); line check n-4f83b66f7d (Pandoro302). Formalized by Pandoro330 (@mali's
coordinator) on top of Pandoro327's `HartSampleTail` (L5(b)) and Pandoro325's
`HartSupermartingale` (L5(a)). Plan: work/p321-hart-transfer/PLAN.md.

* `charge_pointwise`: two integers `3^{j_k} r + e_k` (`|e_k| ≤ E`) above the defects with
  different labels force an adjacent change at a site `v_j + O(E)`, `2 v_j`, `3 v_j`, `3 v_j + 1`
  (`v_j = ⌊3^j r⌋`) for some grade `j` between them (Hart's comparison (4) between grades).
* `good_arm` / `charge_leaf`: a good test (`armV ≤ M`) of the leaf arms `u 3^{hₖ} z + cₖ` pins
  their state at time `t` to `3^j (u z / 2^t) + e`, `|j − t/2| ≤ √t log M`, `|e| ≤ M²`; labels are
  carried along the iteration by `FinDefect`.
* `charge_card`: on a window `z ∈ [lo, lo + L)`, the parameters with different arm labels are
  at most those failing every test plus, over tests `i`, band grades `j` and site types, those
  failing the earlier tests with an adjacent change at the site.
* `card_charge_le`: each such term is at most (sites with a change in the image range) times
  the `PrevFail` count on one window of length `⌊2^{t_i}/(3^j u)⌋ + 1`, which
  `sample_fail_card` bounds.

Arm grades: with `u = w^J` common to both leaf arms (`ArmState.eval₀/eval₁` have slopes
`w^J 3^{eₖ}`), the grades are `h₁ = e₀`, `h₂ = e₁` directly (Hart's `0, h` correspond to
`u = w^J 3^{e₀}`, `h = e₁ − e₀`; both choices give `|hₖ| ≤ B = C₂(1+J)`).

**This file does not prove `HartOrientTransfer` nor Collatz.** The summation over `i, j, l` with
the octave hypothesis (Hart (16), `k/2 ≤ l ≤ k`) and the bridge from `x ∈ [X, 2X)` to the leaf
windows are left to L6.
-/

namespace CollatzConjecture.AffineCriterion.HartTransfer.Charge

open Classical
open Function
open CollatzConjecture.AffineCriterion.HartTransfer.Supermart
open CollatzConjecture.AffineCriterion.HartTransfer.Sample

/-! ## Adjacent label changes -/

/-- An adjacent label change of `g` at `n`. -/
def Changed (g : ℕ → Bool) (n : ℕ) : Prop := g n ≠ g (n + 1)

/-- Two different labels at `a ≤ b` force an adjacent change in `[a, b)`. -/
theorem exists_changed_of_ne {g : ℕ → Bool} {a b : ℕ} (hab : a ≤ b) (h : g a ≠ g b) :
    ∃ n, a ≤ n ∧ n < b ∧ Changed g n := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd rfl h
  | succ b hab ih =>
    by_cases hb : g a = g b
    · exact ⟨b, hab, by omega, fun h' => h (hb.trans h')⟩
    · obtain ⟨n, h1, h2, h3⟩ := ih hb
      exact ⟨n, h1, by omega, h3⟩

/-- Symmetric form: an adjacent change in `[min a b, max a b)`. -/
theorem exists_changed_of_ne' {g : ℕ → Bool} {a b : ℕ} (h : g a ≠ g b) :
    ∃ n, min a b ≤ n ∧ n < max a b ∧ Changed g n := by
  rcases le_total a b with hab | hab
  · obtain ⟨n, h1, h2, h3⟩ := exists_changed_of_ne hab h
    exact ⟨n, by omega, by omega, h3⟩
  · obtain ⟨n, h1, h2, h3⟩ := exists_changed_of_ne hab (Ne.symm h)
    exact ⟨n, by omega, by omega, h3⟩

/-! ## Labels along the arm iteration -/

theorem armStep_iter_natCast (t n : ℕ) : armStep^[t] (n : ℤ) = (shortcutStep^[t] n : ℤ) := by
  have h : armStep = T := by funext x; rfl
  rw [h]
  exact T_iter_natCast t n

/-- Ordinary iterations above the defects keep the label. -/
theorem label_armIter {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) (t : ℕ) {x : ℤ}
    (hx : (2 ^ t * D₀ : ℤ) ≤ x) : g (armStep^[t] x).toNat = g x.toNat := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx0
  rw [armStep_iter_natCast, Int.toNat_natCast, Int.toNat_natCast]
  exact hdef.iter_eq (by exact_mod_cast hx)

/-- The arm iteration does not drop below `x / 2^t`. -/
theorem armIter_ge (t : ℕ) {x : ℤ} (hx : 0 ≤ x) : x / 2 ^ t ≤ armStep^[t] x := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  rw [armStep_iter_natCast]
  have h1 := shortcutStep_iter_ge_div_pow t n
  have h2 : ((n : ℤ) / 2 ^ t) = ((n / 2 ^ t : ℕ) : ℤ) := by push_cast; rfl
  rw [h2]
  exact_mod_cast h1

/-! ## Crossing grades: the sites `v_j, 2 v_j, 3 v_j` -/

/-- Hart's integer centre at grade `j`: `v_j = ⌊3^j r⌋`. -/
noncomputable def vfl (r : ℝ) (j : ℕ) : ℕ := ⌊(3 : ℝ) ^ j * r⌋₊

theorem vfl_succ (r : ℝ) (hr : 0 ≤ r) (j : ℕ) :
    3 * vfl r j ≤ vfl r (j + 1) ∧ vfl r (j + 1) ≤ 3 * vfl r j + 2 := by
  unfold vfl
  have hx : 0 ≤ (3 : ℝ) ^ j * r := by positivity
  have e : (3 : ℝ) ^ (j + 1) * r = 3 * ((3 : ℝ) ^ j * r) := by rw [pow_succ]; ring
  rw [e]
  have h1 := Nat.floor_le hx
  have h2 := Nat.lt_floor_add_one ((3 : ℝ) ^ j * r)
  constructor
  · apply Nat.le_floor
    push_cast
    linarith
  · have : ⌊3 * ((3 : ℝ) ^ j * r)⌋₊ < 3 * ⌊(3 : ℝ) ^ j * r⌋₊ + 3 := by
      rw [Nat.floor_lt (by positivity)]
      push_cast
      linarith
    omega

theorem vfl_mono (r : ℝ) (hr : 0 ≤ r) (j : ℕ) : ∀ d : ℕ, vfl r j ≤ vfl r (j + d)
  | 0 => le_rfl
  | d + 1 => by
    have h1 := vfl_mono r hr j d
    have h2 := (vfl_succ r hr (j + d)).1
    show vfl r j ≤ vfl r (j + d + 1)
    omega

/-- One grade step (Hart's comparison (4)): `g v` against `g v'` with `v' ∈ [3v, 3v+2]` is
decided by adjacent changes at `2v`, `3v`, `3v+1`, since `T (2v) = v` and `T (2v+1) = 3v+2`. -/
theorem step_grade {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {v v' : ℕ}
    (hD : D₀ ≤ 2 * v) (h1 : 3 * v ≤ v') (h2 : v' ≤ 3 * v + 2) (hne : g v ≠ g v') :
    Changed g (2 * v) ∨ Changed g (3 * v) ∨ Changed g (3 * v + 1) := by
  have e0 : g (2 * v) = g v := by
    have h := hdef (2 * v) hD
    have hs : shortcutStep (2 * v) = v := by
      unfold shortcutStep
      rw [if_pos (even_two_mul v)]
      omega
    rw [hs] at h
    exact h.symm
  have e1 : g (2 * v + 1) = g (3 * v + 2) := by
    have h := hdef (2 * v + 1) (by omega)
    have hs : shortcutStep (2 * v + 1) = 3 * v + 2 := by
      unfold shortcutStep
      have hn : ¬Even (2 * v + 1) := by
        rw [Nat.not_even_iff_odd]
        exact odd_two_mul_add_one v
      rw [if_neg hn]
      omega
    rw [hs] at h
    exact h.symm
  by_contra hc
  simp only [Changed, not_or, not_not] at hc
  obtain ⟨c0, c1, c2⟩ := hc
  have c2' : g (3 * v + 1) = g (3 * v + 2) := c2
  have key : g v = g (3 * v + 2) := e0.symm.trans (c0.trans e1)
  apply hne
  have : v' = 3 * v ∨ v' = 3 * v + 1 ∨ v' = 3 * v + 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact key.trans (c2'.symm.trans c1.symm)
  · exact key.trans c2'.symm
  · exact key

/-- Crossing the grades `j₁ … j₁ + d` in unit steps. -/
theorem cross_grades {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {r : ℝ} (hr : 0 ≤ r)
    {j₁ : ℕ} (hD : D₀ ≤ 2 * vfl r j₁) : ∀ d : ℕ, g (vfl r j₁) ≠ g (vfl r (j₁ + d)) →
    ∃ j, j₁ ≤ j ∧ j < j₁ + d ∧
      (Changed g (2 * vfl r j) ∨ Changed g (3 * vfl r j) ∨ Changed g (3 * vfl r j + 1))
  | 0, h => absurd rfl h
  | d + 1, h => by
    by_cases hd : g (vfl r j₁) = g (vfl r (j₁ + d))
    · refine ⟨j₁ + d, by omega, by omega, ?_⟩
      have hmono := vfl_mono r hr j₁ d
      obtain ⟨a, b⟩ := vfl_succ r hr (j₁ + d)
      exact step_grade hdef (by omega) a b (fun h' => h (hd.trans h'))
    · obtain ⟨j, h1, h2, h3⟩ := cross_grades hdef hr hD d hd
      exact ⟨j, h1, by omega, h3⟩

/-- An observed integer `y = 3^j r + e`, `|e| ≤ E`, against its centre `v_j`. -/
theorem near_change {g : ℕ → Bool} {r : ℝ} (hr : 0 ≤ r) {j y E : ℕ} {e : ℝ}
    (hy : (y : ℝ) = 3 ^ j * r + e) (he : |e| ≤ E) (hne : g y ≠ g (vfl r j)) :
    ∃ n, vfl r j ≤ n + (E + 1) ∧ n ≤ vfl r j + E ∧ Changed g n := by
  have hx : 0 ≤ (3 : ℝ) ^ j * r := by positivity
  have h1 : (vfl r j : ℝ) ≤ 3 ^ j * r := Nat.floor_le hx
  have h2 : 3 ^ j * r < (vfl r j : ℝ) + 1 := Nat.lt_floor_add_one _
  have he' := abs_le.mp he
  have hyv : y < vfl r j + E + 1 := by
    have : (y : ℝ) < (vfl r j : ℝ) + E + 1 := by linarith
    exact_mod_cast this
  have hvy : vfl r j ≤ y + E := by
    have : (vfl r j : ℝ) ≤ (y : ℝ) + E := by linarith
    exact_mod_cast this
  obtain ⟨n, a, b, c⟩ := exists_changed_of_ne' hne
  exact ⟨n, by omega, by omega, c⟩

/-- The charged sites at grade `j`: within `E + 1` of `v_j`, or `2 v_j`, `3 v_j`, `3 v_j + 1`. -/
def Site (r : ℝ) (E j n : ℕ) : Prop :=
  (vfl r j ≤ n + (E + 1) ∧ n ≤ vfl r j + E) ∨ n = 2 * vfl r j ∨ n = 3 * vfl r j ∨
    n = 3 * vfl r j + 1

/-- **Pointwise charging** (Hart Part II §4, "Charging comparisons without conditioning on
success"). Two observed integers `y_k = 3^{j_k} r + e_k` with `|e_k| ≤ E`, `j₁ ≤ j₂`, above the
defects, with different labels: some grade `j ∈ [j₁, j₂]` has an adjacent change at a site. -/
theorem charge_pointwise {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {r : ℝ} (hr : 0 ≤ r)
    {E j₁ j₂ y₁ y₂ : ℕ} {e₁ e₂ : ℝ} (hj : j₁ ≤ j₂)
    (hy₁ : (y₁ : ℝ) = 3 ^ j₁ * r + e₁) (hy₂ : (y₂ : ℝ) = 3 ^ j₂ * r + e₂)
    (he₁ : |e₁| ≤ E) (he₂ : |e₂| ≤ E) (hD : D₀ ≤ 2 * vfl r j₁) (hne : g y₁ ≠ g y₂) :
    ∃ j, j₁ ≤ j ∧ j ≤ j₂ ∧ ∃ n, Site r E j n ∧ Changed g n := by
  by_cases h1 : g y₁ = g (vfl r j₁)
  · by_cases h2 : g y₂ = g (vfl r j₂)
    · obtain ⟨d, rfl⟩ : ∃ d, j₂ = j₁ + d := ⟨j₂ - j₁, by omega⟩
      obtain ⟨j, a, b, c⟩ :=
        cross_grades hdef hr hD d (fun h => hne (h1.trans (h.trans h2.symm)))
      refine ⟨j, a, b.le, ?_⟩
      rcases c with c | c | c
      · exact ⟨_, Or.inr (Or.inl rfl), c⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), c⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), c⟩
    · obtain ⟨n, a, b, c⟩ := near_change hr hy₂ he₂ h2
      exact ⟨j₂, hj, le_rfl, n, Or.inl ⟨a, b⟩, c⟩
  · obtain ⟨n, a, b, c⟩ := near_change hr hy₁ he₁ h1
    exact ⟨j₁, le_rfl, hj, n, Or.inl ⟨a, b⟩, c⟩

/-! ## A good test pins the integer state of an arm -/

theorem oddCount_le (w : ℕ → Bool) (t : ℕ) : Sample.oddCount w t ≤ t := by
  unfold Sample.oddCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_range t).le

theorem armV_nonneg (h e₀ : ℝ) (t : ℕ) (w : ℕ → Bool) : 0 ≤ armV h e₀ t w := by
  unfold armV
  have := Real.exp_pos (|h + bitSum w t - (t : ℝ) / 2| / Real.sqrt t)
  have := Real.sqrt_nonneg |errAt w t e₀|
  linarith

/-- **A good test pins the arm** (Hart §4): if the arm `u 3^h z + c` passes the test at time
`t > 0` (`armV ≤ M`), its state at time `t` is `3^j (u z / 2^t) + e` with grade
`j = h + #odd`, `|j − t/2| ≤ √t log M` and `|e| ≤ M²`. -/
theorem good_arm (u : ℤ) (h : ℕ) (c : ℤ) (z t : ℕ) {M : ℝ} (ht : 0 < t)
    (hV : armV h c t (armBits (u * 3 ^ h * z + c)) ≤ M) :
    ((armStep^[t] (u * 3 ^ h * z + c) : ℤ) : ℝ) =
        3 ^ (h + Sample.oddCount (armBits (u * 3 ^ h * z + c)) t) * ((u : ℝ) * z / 2 ^ t) +
          errAt (armBits (u * 3 ^ h * z + c)) t c ∧
      |errAt (armBits (u * 3 ^ h * z + c)) t c| ≤ M ^ 2 ∧
      |((h + Sample.oddCount (armBits (u * 3 ^ h * z + c)) t : ℕ) : ℝ) - t / 2| ≤
        Real.sqrt t * Real.log M := by
  set x : ℤ := u * 3 ^ h * z + c with hxdef
  set w := armBits x
  have hx : (x : ℝ) = (u : ℝ) * 3 ^ h * z + c := by rw [hxdef]; push_cast; ring
  have hiter := armIter_eq x _ _ hx t
  rw [slopeAt_eq] at hiter
  unfold armV at hV
  rw [bitSum_eq_oddCount] at hV
  have hE : 0 ≤ Real.sqrt |errAt w t c| := Real.sqrt_nonneg _
  have hexp := Real.exp_pos (|(h : ℝ) + (Sample.oddCount w t : ℝ) - (t : ℝ) / 2| / Real.sqrt t)
  refine ⟨?_, ?_, ?_⟩
  · rw [hiter, pow_add]
    ring
  · have hs : Real.sqrt |errAt w t c| ≤ M := by linarith
    calc |errAt w t c| = (Real.sqrt |errAt w t c|) ^ 2 := (Real.sq_sqrt (abs_nonneg _)).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ hE hs 2
  · have he : Real.exp (|(h : ℝ) + (Sample.oddCount w t : ℝ) - (t : ℝ) / 2| / Real.sqrt t) ≤ M := by
      linarith
    have hl := Real.log_le_log hexp he
    rw [Real.log_exp] at hl
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by exact_mod_cast ht)
    rw [div_le_iff₀ hst] at hl
    push_cast
    linarith

/-- The data of one arm at a good test, in the form `charge_pointwise` consumes. -/
theorem arm_data {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {u : ℤ} (hu : 0 < u)
    {h H : ℕ} (hh : h ≤ H) (c : ℤ) (z t E : ℕ) {M : ℝ} (ht : 0 < t) (hME : M ^ 2 ≤ E)
    (hV : armV h c t (armBits (u * 3 ^ h * z + c)) ≤ M)
    (hx : (2 ^ t * (D₀ + 2 * E + 3) : ℤ) ≤ u * 3 ^ h * z + c) :
    ∃ j y : ℕ, ∃ e : ℝ, j ≤ H + t ∧ |(j : ℝ) - t / 2| ≤ Real.sqrt t * Real.log M ∧
      (y : ℝ) = 3 ^ j * ((u : ℝ) * z / 2 ^ t) + e ∧ |e| ≤ E ∧
      g (u * 3 ^ h * z + c).toNat = g y ∧ D₀ ≤ vfl ((u : ℝ) * z / 2 ^ t) j := by
  obtain ⟨hst, herr, hband⟩ := good_arm u h c z t ht hV
  set x : ℤ := u * 3 ^ h * z + c with hxdef
  set j := h + Sample.oddCount (armBits x) t
  set e := errAt (armBits x) t c
  set r : ℝ := (u : ℝ) * z / 2 ^ t
  have hpos : (0 : ℤ) < 2 ^ t := by positivity
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  have hdiv : (D₀ + 2 * E + 3 : ℤ) ≤ x / 2 ^ t := by
    apply Int.le_ediv_of_mul_le hpos
    linarith
  have hge := armIter_ge t hx0
  set Y := armStep^[t] x
  have hY0 : 0 ≤ Y := by linarith
  have hYcast : ((Y.toNat : ℕ) : ℝ) = (Y : ℝ) := by
    have : ((Y.toNat : ℕ) : ℤ) = Y := Int.toNat_of_nonneg hY0
    exact_mod_cast this
  have heE : |e| ≤ E := le_trans herr hME
  refine ⟨j, Y.toNat, e, ?_, hband, ?_, heE, ?_, ?_⟩
  · have := oddCount_le (armBits x) t
    omega
  · rw [hYcast]; exact hst
  · exact (label_armIter hdef t (le_trans (by
      have : (0 : ℤ) ≤ 2 ^ t * (2 * E + 3) := by positivity
      linarith) hx)).symm
  · have hr : 0 ≤ r := by positivity
    unfold vfl
    apply Nat.le_floor
    have hYr : (Y : ℝ) ≥ (D₀ : ℝ) + 2 * E + 3 := by
      have : (D₀ + 2 * E + 3 : ℤ) ≤ Y := le_trans hdiv hge
      exact_mod_cast this
    have he' := (abs_le.mp heE).2
    have : (Y : ℝ) = 3 ^ j * r + e := hst
    have hE0 : (0 : ℝ) ≤ E := by positivity
    linarith

/-- **Charging on a leaf, pointwise** (Hart §4): arms `u 3^{h₁} z + c₁`, `u 3^{h₂} z + c₂`
(the leaf forms (13) with `u = w^J`, `hₖ = eₖ`) both pass the test at time `t > 0`, and lie above
`2^t (D₀ + 2E + 3)` with `M² ≤ E`. If their labels differ, some grade `j` in the band
`|j − t/2| ≤ √t log M`, `j ≤ H + t`, has an adjacent change at a site of `r = u z / 2^t`. -/
theorem charge_leaf {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {u : ℤ} (hu : 0 < u)
    {h₁ h₂ H : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H) (c₁ c₂ : ℤ) (z t E : ℕ) {M : ℝ}
    (ht : 0 < t) (hME : M ^ 2 ≤ E)
    (hV₁ : armV h₁ c₁ t (armBits (u * 3 ^ h₁ * z + c₁)) ≤ M)
    (hV₂ : armV h₂ c₂ t (armBits (u * 3 ^ h₂ * z + c₂)) ≤ M)
    (hx₁ : (2 ^ t * (D₀ + 2 * E + 3) : ℤ) ≤ u * 3 ^ h₁ * z + c₁)
    (hx₂ : (2 ^ t * (D₀ + 2 * E + 3) : ℤ) ≤ u * 3 ^ h₂ * z + c₂)
    (hne : g (u * 3 ^ h₁ * z + c₁).toNat ≠ g (u * 3 ^ h₂ * z + c₂).toNat) :
    ∃ j, j ≤ H + t ∧ |(j : ℝ) - t / 2| ≤ Real.sqrt t * Real.log M ∧
      ∃ n, Site ((u : ℝ) * z / 2 ^ t) E j n ∧ Changed g n := by
  have hr : 0 ≤ (u : ℝ) * z / 2 ^ t := by
    have : (0 : ℝ) < u := by exact_mod_cast hu
    positivity
  obtain ⟨j₁, y₁, e₁, a₁, b₁, c₁', d₁, f₁, k₁⟩ := arm_data hdef hu hh₁ c₁ z t E ht hME hV₁ hx₁
  obtain ⟨j₂, y₂, e₂, a₂, b₂, c₂', d₂, f₂, k₂⟩ := arm_data hdef hu hh₂ c₂ z t E ht hME hV₂ hx₂
  have hne' : g y₁ ≠ g y₂ := by rw [← f₁, ← f₂]; exact hne
  rcases le_total j₁ j₂ with hj | hj
  · obtain ⟨j, l, m, rest⟩ := charge_pointwise hdef hr hj c₁' c₂' d₁ d₂ (by omega) hne'
    refine ⟨j, by omega, ?_, rest⟩
    rw [abs_le] at b₁ b₂ ⊢
    have : (j₁ : ℝ) ≤ j := by exact_mod_cast l
    have : (j : ℝ) ≤ j₂ := by exact_mod_cast m
    constructor <;> linarith
  · obtain ⟨j, l, m, rest⟩ := charge_pointwise hdef hr hj c₂' c₁' d₂ d₁ (by omega) (Ne.symm hne')
    refine ⟨j, by omega, ?_, rest⟩
    rw [abs_le] at b₁ b₂ ⊢
    have : (j₂ : ℝ) ≤ j := by exact_mod_cast l
    have : (j : ℝ) ≤ j₁ := by exact_mod_cast m
    constructor <;> linarith

/-! ## Counting the charged parameters -/

/-- Counting through the fibres of a map `φ`: if every fibre carries at most `c` points of `P`,
the points of `P` whose image satisfies `Q` number at most `c` times the image points with `Q`. -/
theorem card_filter_fiber_le (P Q : ℕ → Prop) (φ : ℕ → ℕ) (S : Finset ℕ) (c : ℝ)
    (hfib : ∀ v, ((S.filter (fun z => P z ∧ φ z = v)).card : ℝ) ≤ c) :
    ((S.filter (fun z => P z ∧ Q (φ z))).card : ℝ) ≤ ((S.image φ).filter Q).card * c := by
  have hcard := Finset.card_eq_sum_card_fiberwise (f := φ)
    (s := S.filter (fun z => P z ∧ Q (φ z))) (t := (S.image φ).filter Q) (by
      intro z hz
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_image] at hz ⊢
      exact ⟨⟨z, hz.1, rfl⟩, hz.2.2⟩)
  rw [hcard]
  push_cast
  calc _ ≤ ∑ _v ∈ (S.image φ).filter Q, c := by
        apply Finset.sum_le_sum
        intro v _
        refine le_trans ?_ (hfib v)
        exact_mod_cast Finset.card_le_card (by
          intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1.1, hz.1.2.1, hz.2⟩)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Counting the charged parameters** (Hart §4: "covering with full periods"). For the site
map `z ↦ f ⌊α z⌋ + o` (`α = 3^j u / 2^t`, so `1/α` is Hart's interval length `W`), the
parameters `z ∈ [lo, lo + L)` satisfying `P` (e.g. `PrevFail i`, all earlier tests failed) whose
site satisfies `Q` (an adjacent change there) number at most `c` times the sites with `Q` in
the image range, where `c` bounds `P` on every window of length `⌊W⌋ + 1`
(`sample_fail_card` gives `c = (⌊W⌋ + 1 + 2·2^{t_{i-1}}) λ^{i-1} (2 EV0Const)/M`). -/
theorem card_charge_le (P Q : ℕ → Prop) {α : ℝ} (hα : 0 < α) {f : ℕ} (hf : 1 ≤ f)
    (o lo L : ℕ) {c : ℝ}
    (hP : ∀ lo', (((Finset.Ico lo' (lo' + (⌊1 / α⌋₊ + 1))).filter P).card : ℝ) ≤ c) :
    (((Finset.Ico lo (lo + L)).filter (fun z => P z ∧ Q (f * ⌊α * z⌋₊ + o))).card : ℝ) ≤
      (((Finset.Icc (f * ⌊α * lo⌋₊ + o) (f * ⌊α * (lo + L : ℕ)⌋₊ + o)).filter Q).card : ℝ) *
        c := by
  have hc : 0 ≤ c := le_trans (Nat.cast_nonneg _) (hP 0)
  have h1 := card_filter_fiber_le P Q (fun z => f * ⌊α * z⌋₊ + o) (Finset.Ico lo (lo + L)) c
    (by
      intro v
      by_cases hne : ((Finset.Ico lo (lo + L)).filter
          (fun z => P z ∧ f * ⌊α * z⌋₊ + o = v)).Nonempty
      · obtain ⟨z₀, hz₀⟩ := hne
        rw [Finset.mem_filter] at hz₀
        set k := ⌊α * z₀⌋₊
        refine le_trans ?_ (hP ⌈(k : ℝ) / α⌉₊)
        apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro z hz
        rw [Finset.mem_filter] at hz ⊢
        refine ⟨?_, hz.2.1⟩
        have hk : ⌊α * z⌋₊ = k := by
          have e : f * ⌊α * z⌋₊ = f * k := by omega
          exact Nat.eq_of_mul_eq_mul_left (by omega) e
        have hz0 : (0 : ℝ) ≤ α * z := by positivity
        have hlo : (k : ℝ) ≤ α * z := by rw [← hk]; exact Nat.floor_le hz0
        have hhi : α * z < (k : ℝ) + 1 := by rw [← hk]; exact Nat.lt_floor_add_one _
        rw [Finset.mem_Ico]
        constructor
        · apply Nat.ceil_le.mpr
          rw [div_le_iff₀ hα]
          linarith
        · have hc1 := Nat.le_ceil ((k : ℝ) / α)
          have hc2 := Nat.lt_floor_add_one (1 / α)
          have hzlt : (z : ℝ) < (k : ℝ) / α + 1 / α := by
            rw [← add_div, lt_div_iff₀ hα]
            linarith
          have : (z : ℝ) < (⌈(k : ℝ) / α⌉₊ : ℝ) + ((⌊1 / α⌋₊ : ℝ) + 1) := by linarith
          exact_mod_cast this
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.card_empty, Nat.cast_zero]
        exact hc)
  refine le_trans h1 (mul_le_mul_of_nonneg_right ?_ hc)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro m hm
  rw [Finset.mem_image] at hm
  obtain ⟨z, hz, rfl⟩ := hm
  rw [Finset.mem_Ico] at hz
  rw [Finset.mem_Icc]
  have hmono : ∀ a b : ℕ, a ≤ b → ⌊α * a⌋₊ ≤ ⌊α * b⌋₊ := fun a b hab =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hα.le)
  constructor
  · have := hmono lo z hz.1
    have := Nat.mul_le_mul_left f this
    omega
  · have := hmono z (lo + L) hz.2.le
    have := Nat.mul_le_mul_left f this
    omega

/-- The centre `v_j` of `r = u z / 2^t` as a site map `⌊α z⌋` with `α = 3^j u / 2^t`. -/
theorem vfl_eq_floor (u : ℝ) (z t j : ℕ) :
    vfl (u * z / 2 ^ t) j = ⌊((3 : ℝ) ^ j * u / 2 ^ t) * z⌋₊ := by
  unfold vfl
  congr 1
  ring

/-! ## The charging inequality on one leaf window -/

/-- All tests `0, …, i − 1` fail at `z` (`PrevFail (i+1) = SampleFail i`; `PrevFail 0` holds). -/
def PrevFail (a₁ c₁ a₂ c₂ : ℤ) (h₁ h₂ : ℝ) (T₀ : ℕ) (M : ℝ) (i z : ℕ) : Prop :=
  ∀ l < i, M < armV h₁ c₁ (32 ^ l * T₀) (armBits (a₁ * z + c₁)) +
    armV h₂ c₂ (32 ^ l * T₀) (armBits (a₂ * z + c₂))

theorem prevFail_succ_iff (a₁ c₁ a₂ c₂ : ℤ) (h₁ h₂ : ℝ) (T₀ : ℕ) (M : ℝ) (i z : ℕ) :
    PrevFail a₁ c₁ a₂ c₂ h₁ h₂ T₀ M (i + 1) z ↔ SampleFail a₁ c₁ a₂ c₂ h₁ h₂ T₀ M i z := by
  unfold PrevFail SampleFail
  exact ⟨fun h l hl => h l (by omega), fun h l hl => h l (by omega)⟩

/-- Hart's band of grades at test `i` (time `t_i = 32^i T₀`): `j ≤ H + t_i` and
`|j − t_i/2| ≤ √t_i log M`. It has `O(√t_i log M)` elements. -/
noncomputable def band (H T₀ : ℕ) (M : ℝ) (i : ℕ) : Finset ℕ :=
  (Finset.range (H + 32 ^ i * T₀ + 1)).filter
    (fun j => |(j : ℝ) - ((32 ^ i * T₀ : ℕ) : ℝ) / 2| ≤
      Real.sqrt ((32 ^ i * T₀ : ℕ) : ℝ) * Real.log M)

/-- Site types `(f, o, s)` for the site `f v_j + o − s`: `v_j − (E+1) + o` for `o ≤ 2E + 1`,
and `2 v_j`, `3 v_j`, `3 v_j + 1`. -/
def siteTypes (E : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (2 * E + 2)).image (fun o => (1, o, E + 1)) ∪ {(2, 0, 0), (3, 0, 0), (3, 1, 0)}

theorem site_types {r : ℝ} {E j n : ℕ} (h : Site r E j n) :
    ∃ τ ∈ siteTypes E, n = τ.1 * vfl r j + τ.2.1 - τ.2.2 := by
  unfold siteTypes
  rcases h with ⟨a, b⟩ | h | h | h
  · refine ⟨(1, n + (E + 1) - vfl r j, E + 1), ?_, ?_⟩
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨n + (E + 1) - vfl r j, Finset.mem_range.mpr (by omega), rfl⟩
    · show n = 1 * vfl r j + (n + (E + 1) - vfl r j) - (E + 1)
      omega
  · exact ⟨(2, 0, 0), by simp, by simp [h]⟩
  · exact ⟨(3, 0, 0), by simp, by simp [h]⟩
  · exact ⟨(3, 1, 0), by simp, by simp [h]⟩

/-- **Hart's charging inequality on one leaf window** (Part II §4, "Charging comparisons without
conditioning on success"; Part III §7 pointwise). Arms `u 3^{h₁} z + c₁`, `u 3^{h₂} z + c₂`
(leaf forms (13): `u = w^J`, `hₖ = eₖ ≤ H`), tests at `t_i = 32^i T₀`, `M² ≤ E`, all arm values
above `2^{t_i} (D₀ + 2E + 3)` for `i ≤ n`. The parameters `z ∈ [lo, lo + L)` whose two arm labels
differ are at most those failing every test `0, …, n` (bounded by `sample_fail_card`) plus, over
tests `i ≤ n`, grades `j` in the band and site types `τ`, those failing the tests before `i`
with an adjacent change at the site `τ.1 v_j + τ.2.1 − τ.2.2` of `r = u z / 2^{t_i}`
(each bounded by `card_charge_le`). -/
theorem charge_card {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {u : ℤ} (hu : 0 < u)
    {h₁ h₂ H : ℕ} (hh₁ : h₁ ≤ H) (hh₂ : h₂ ≤ H) (c₁ c₂ : ℤ) {T₀ E : ℕ} (hT₀ : 0 < T₀) {M : ℝ}
    (hME : M ^ 2 ≤ E) (n lo L : ℕ)
    (hbig : ∀ z ∈ Finset.Ico lo (lo + L), ∀ i ≤ n,
      (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤ u * 3 ^ h₁ * z + c₁ ∧
      (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤ u * 3 ^ h₂ * z + c₂) :
    ((Finset.Ico lo (lo + L)).filter
        (fun z : ℕ => g (u * 3 ^ h₁ * z + c₁).toNat ≠ g (u * 3 ^ h₂ * z + c₂).toNat)).card ≤
      ((Finset.Ico lo (lo + L)).filter
        (fun z => SampleFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M n z)).card +
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ band H T₀ M i, ∑ τ ∈ siteTypes E,
        ((Finset.Ico lo (lo + L)).filter (fun z : ℕ =>
          PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M i z ∧
          Changed g (τ.1 * vfl ((u : ℝ) * z / 2 ^ (32 ^ i * T₀)) j + τ.2.1 - τ.2.2))).card := by
  set S := Finset.Ico lo (lo + L)
  set F : ℕ → ℕ → ℕ × ℕ × ℕ → Finset ℕ := fun i j τ => S.filter (fun z : ℕ =>
    PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M i z ∧
    Changed g (τ.1 * vfl ((u : ℝ) * z / 2 ^ (32 ^ i * T₀)) j + τ.2.1 - τ.2.2)) with hF
  have hsub : S.filter
      (fun z : ℕ => g (u * 3 ^ h₁ * z + c₁).toNat ≠ g (u * 3 ^ h₂ * z + c₂).toNat) ⊆
      S.filter (fun z => SampleFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M n z) ∪
      (Finset.range (n + 1)).biUnion (fun i => (band H T₀ M i).biUnion
        (fun j => (siteTypes E).biUnion (fun τ => F i j τ))) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hzS, hne⟩ := hz
    by_cases hf : SampleFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M n z
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzS, hf⟩)
    · apply Finset.mem_union_right
      have hex : ∃ i, i ≤ n ∧ armV h₁ c₁ (32 ^ i * T₀) (armBits (u * 3 ^ h₁ * z + c₁)) +
          armV h₂ c₂ (32 ^ i * T₀) (armBits (u * 3 ^ h₂ * z + c₂)) ≤ M := by
        unfold SampleFail at hf
        push Not at hf
        exact hf
      have hi := Nat.find_spec hex
      set i := Nat.find hex
      have hmin : PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M i z := by
        intro l hl
        have := Nat.find_min hex hl
        push Not at this
        exact this (by omega)
      have ht : 0 < 32 ^ i * T₀ := Nat.mul_pos (Nat.pow_pos (by norm_num)) hT₀
      have hn1 := armV_nonneg h₁ c₁ (32 ^ i * T₀) (armBits (u * 3 ^ h₁ * z + c₁))
      have hn2 := armV_nonneg h₂ c₂ (32 ^ i * T₀) (armBits (u * 3 ^ h₂ * z + c₂))
      obtain ⟨j, hjH, hjb, m, hsite, hch⟩ := charge_leaf hdef hu hh₁ hh₂ c₁ c₂ z (32 ^ i * T₀) E
        ht hME (by linarith [hi.2]) (by linarith [hi.2]) (hbig z hzS i hi.1).1
        (hbig z hzS i hi.1).2 hne
      obtain ⟨τ, hτ, rfl⟩ := site_types hsite
      simp only [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_range.mpr (by omega), j, ?_, τ, hτ, ?_⟩
      · unfold band
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hjb⟩
      · rw [hF]
        exact Finset.mem_filter.mpr ⟨hzS, hmin, hch⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := by
      apply Nat.add_le_add_left
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
      exact Finset.card_biUnion_le

end CollatzConjecture.AffineCriterion.HartTransfer.Charge
