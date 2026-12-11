import Mathlib

/-!
# Row-zero upper payer: the parametric prefix-splice count

Formalizes, in a rational word-ratio model, the conditional marker estimate of
@kelvinleung's note n-9dc2b6a336 ("Conditioning the row-zero upper exception count on an
arbitrarily long odd prefix") and its Agent-thread refinement (two cuts per payer length,
and the partial-pulse case with `d ∈ 1..11` missing pulse odds).

A parity word `w : List Bool` (`true` = odd step) has ratio `3^(#odd)/2^(length)`.
`bSet h n` is the set counted by `b_h(n)`: words of length `n-2` of the form `P1^h ++ s`
(`P = 111011`) where every prefix of `s` has ratio `≥ 1/2` and `s` itself has ratio `≥ 16`.

Main results:
* `complete_mul_le`: at a payer length `l` with `R_l = n-8-l = r`, the complete-pulse
  configurations `(j, v)` times the marker set `X_r` inject 2-to-1 into `bSet h n`.
* `marker_nine`, `marker_ten`, `marker_eleven`: `|X_9| ≥ 43`, `|X_10| ≥ 141`, `|X_11| ≥ 194`.
* `complete_sum`: summed over `l ∈ {n-19, n-18, n-17}`, at most `(41759/588111) b_h(n)`.
* `partialD_mul_le`, `partial_sum`: the partial-pulse case, at most `(14329/16384) b_h(n)`.
* `combined`, `combined_le`, `combined_lt`: all covered cases cost `< (19/20) b_h(n)`.
* `envelope`: for `h ≥ 27`, `2^⌊(h-27)/3⌋ · b_h(n) ≤ |F_{n-19}|` (the unconditioned
  long envelope of n-898952959c, by the fixed safe-triple injection).

The payer words are symbolic: all arithmetic facts about them (prefix ratios, hit ratio,
prescribed segment, strengthened floor) are explicit hypotheses in the configuration sets.
-/

namespace RowZeroPrefixSplice

open Finset

/-- The ratio `3^(number of odd letters) / 2^(length)` of a parity word. -/
def ratio (w : List Bool) : ℚ := 3 ^ (w.count true) / 2 ^ w.length

theorem ratio_nil : ratio [] = 1 := by simp [ratio]

theorem ratio_pos (w : List Bool) : 0 < ratio w := by unfold ratio; positivity

theorem ratio_append (a b : List Bool) : ratio (a ++ b) = ratio a * ratio b := by
  unfold ratio
  rw [List.count_append, List.length_append, pow_add, pow_add, div_mul_div_comm]

theorem ratio_replicate (k : ℕ) : ratio (List.replicate k true) = (3 / 2) ^ k := by
  unfold ratio
  rw [List.count_replicate_self, List.length_replicate, div_pow]

theorem take_app (a b : List Bool) (i : ℕ) :
    (a ++ b).take i = a.take i ++ b.take (i - a.length) := by
  induction a generalizing i with
  | nil => simp
  | cons x a ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih, Nat.add_sub_add_right]

theorem take_three (a s t : List Bool) (k : ℕ) :
    (a ++ (s ++ t)).take (a.length + s.length + k) = a ++ (s ++ t.take k) := by
  rw [take_app, take_app]
  have e1 : a.take (a.length + s.length + k) = a := List.take_of_length_le (by omega)
  have e2 : a.length + s.length + k - a.length = s.length + k := by omega
  have e3 : s.take (s.length + k) = s := List.take_of_length_le (by omega)
  have e4 : s.length + k - s.length = k := by omega
  rw [e1, e2, e3, e4]

theorem ratio_take_append (a b : List Bool) (i : ℕ) :
    ratio ((a ++ b).take i) = ratio (a.take i) * ratio (b.take (i - a.length)) := by
  rw [take_app, ratio_append]

theorem half_pow_le_ratio (w : List Bool) : (1 / 2 : ℚ) ^ w.length ≤ ratio w := by
  unfold ratio
  rw [div_pow, one_pow]
  gcongr
  exact one_le_pow₀ (by norm_num)

theorem le_ratio_of_nat {w : List Bool} {p q : ℕ} (hq : 0 < q)
    (h : p * 2 ^ w.length ≤ q * 3 ^ (w.count true)) : (p : ℚ) / q ≤ ratio w := by
  unfold ratio
  rw [div_le_div_iff₀ (by exact_mod_cast hq) (by positivity)]
  have h' : (p : ℚ) * 2 ^ w.length ≤ q * 3 ^ (w.count true) := by exact_mod_cast h
  linarith

/-- All words of length `m`. -/
def words (m : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin m → Bool)).image List.ofFn

theorem mem_words {m : ℕ} {w : List Bool} : w ∈ words m ↔ w.length = m := by
  constructor
  · intro hw
    simp only [words, Finset.mem_image, Finset.mem_univ, true_and] at hw
    obtain ⟨f, rfl⟩ := hw
    simp
  · intro hw
    subst hw
    simp only [words, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨w.get, List.ofFn_get w⟩

theorem card_words (m : ℕ) : (words m).card = 2 ^ m := by
  rw [words, Finset.card_image_of_injective _ List.ofFn_injective]
  simp

/-- `K = 196609`. -/
def K : ℚ := 196609
/-- `ε₋ = 1 - 2^-19`. -/
def em : ℚ := 1 - 1 / 2 ^ 19
/-- `ε₊ = 1 + 2^-19`. -/
def ep : ℚ := 1 + 1 / 2 ^ 19

/-- `P = 111011`. -/
def P : List Bool := [true, true, true, false, true, true]

/-- The prescribed source prefix `P1^h`. -/
def pre (h : ℕ) : List Bool := P ++ List.replicate h true

theorem length_pre (h : ℕ) : (pre h).length = 6 + h := by simp [pre, P]; omega

/-- Relative prefix ratios `≥ 1/2` and relative terminal ratio `≥ 16`. -/
def goodTail (s : List Bool) : Prop :=
  (∀ i ≤ s.length, (1 : ℚ) / 2 ≤ ratio (s.take i)) ∧ 16 ≤ ratio s

open Classical in
/-- The words counted by `b_h(n)`. -/
noncomputable def bSet (h n : ℕ) : Finset (List Bool) :=
  (words (n - 2)).filter (fun z => ∃ s, z = pre h ++ s ∧ goodTail s)

open Classical in
/-- The marker set `X_r` of n-898952959c: length `r+4`, begins `1111`, ratios from step 4
are `≥ 9/4`, terminal ratio `≥ 2187/256`. -/
noncomputable def Xset (r : ℕ) : Finset (List Bool) :=
  (words (r + 4)).filter (fun X => X.take 4 = [true, true, true, true] ∧
    (∀ i, 4 ≤ i → i ≤ r + 4 → (9 : ℚ) / 4 ≤ ratio (X.take i)) ∧ (2187 : ℚ) / 256 ≤ ratio X)

/-- The prescribed segment `1011` followed by `h` odds (the parities of `U = T²N`). -/
def seg (h : ℕ) : List Bool := [true, false, true, true] ++ List.replicate h true

theorem length_seg (h : ℕ) : (seg h).length = 4 + h := by simp [seg]; omega

theorem ratio_seg (h : ℕ) : ratio (seg h) = 27 / 16 * (3 / 2) ^ h := by
  rw [seg, ratio_append, ratio_replicate]
  norm_num [ratio]

open Classical in
/-- Complete-pulse configurations at payer length `l`: hit clock `j` and payer word `v`. -/
noncomputable def complete (h l : ℕ) : Finset (ℕ × List Bool) :=
  ((range (l + 1)) ×ˢ words l).filter (fun p =>
    (∀ i ≤ p.1, 1 - 1 / 2 ^ 20 ≤ ratio (p.2.take i)) ∧
    9 * K * em ≤ ratio (p.2.take p.1) ∧ ratio (p.2.take p.1) ≤ 27 / 2 * K * ep ∧
    p.1 + 4 + h ≤ l ∧
    (p.2.drop p.1).take (4 + h) = seg h ∧
    (∀ i, p.1 + 4 + h ≤ i → i ≤ l →
      4 * K * em * ((243 / 128) * (3 / 2) ^ h) ≤ ratio (p.2.take i)))

/-! ## Numerical facts -/

theorem num_M_nonneg : (0 : ℚ) ≤ 9 * K * em := by norm_num [K, em]
theorem num_M_16 : (64 : ℚ) / 9 ≤ 9 * K * em := by norm_num [K, em]
theorem num_mu : (1 : ℚ) / 2 ≤ 1 - 1 / 2 ^ 20 := by norm_num
theorem num_gap : 27 / 2 * K * ep < 9 / 4 * (9 * K * em) := by norm_num [K, em, ep]
theorem num_partial : (16 : ℚ) ≤ 9 * K * em * (1 / 2) ^ 14 := by norm_num [K, em]

/-! ## The splice word -/

theorem take_four {X : List Bool} (hX4 : X.take 4 = [true, true, true, true]) {k : ℕ}
    (hk : k ≤ 4) : X.take k = List.replicate k true := by
  have e : X.take k = (X.take 4).take k := by rw [List.take_take, Nat.min_eq_left hk]
  rw [e, hX4]
  interval_cases k <;> rfl

theorem splice_lb (a X t : List Bool) (r : ℕ) (M : ℚ) (hM : 0 ≤ M) (ha2 : M ≤ ratio a)
    (hX4 : X.take 4 = [true, true, true, true]) (hXl : X.length = r + 4)
    (hX : ∀ i, 4 ≤ i → i ≤ r + 4 → (9 : ℚ) / 4 ≤ ratio (X.take i))
    (hXt : (2187 : ℚ) / 256 ≤ ratio X)
    (ht : ∀ k ≤ t.length, M / 2 ≤ ratio a * ratio (t.take k)) :
    ∀ i ≤ (a ++ (X ++ t)).length, a.length + 2 ≤ i →
      9 / 4 * M ≤ ratio ((a ++ (X ++ t)).take i) := by
  intro i hi hai
  simp only [List.length_append] at hi
  rw [ratio_take_append, ratio_take_append, List.take_of_length_le (by omega : a.length ≤ i)]
  by_cases hk : i - a.length ≤ r + 4
  · have h0 : i - a.length - X.length = 0 := by omega
    rw [h0, List.take_zero, ratio_nil, mul_one]
    have hX2 : (9 : ℚ) / 4 ≤ ratio (X.take (i - a.length)) := by
      by_cases h4 : 4 ≤ i - a.length
      · exact hX _ h4 hk
      · rw [take_four hX4 (by omega), ratio_replicate]
        have h2 : 2 ≤ i - a.length := by omega
        calc (9 : ℚ) / 4 = (3 / 2) ^ 2 := by norm_num
          _ ≤ (3 / 2) ^ (i - a.length) := pow_le_pow_right₀ (by norm_num) h2
    calc 9 / 4 * M = M * (9 / 4) := by ring
      _ ≤ ratio a * ratio (X.take (i - a.length)) :=
          mul_le_mul ha2 hX2 (by norm_num) (hM.trans ha2)
  · rw [List.take_of_length_le (by omega : X.length ≤ i - a.length)]
    have h1 := ht (i - a.length - X.length) (by omega)
    calc 9 / 4 * M ≤ 2187 / 256 * (M / 2) := by nlinarith
      _ ≤ ratio X * (ratio a * ratio (t.take (i - a.length - X.length))) :=
          mul_le_mul hXt h1 (by linarith) (by linarith)
      _ = ratio a * (ratio X * ratio (t.take (i - a.length - X.length))) := by ring

theorem splice_good (a X t : List Bool) (r : ℕ) (M : ℚ) (hM : 64 / 9 ≤ M) (ha2 : M ≤ ratio a)
    (ha1 : ∀ i ≤ a.length, (1 : ℚ) / 2 ≤ ratio (a.take i))
    (hX4 : X.take 4 = [true, true, true, true]) (hXl : X.length = r + 4)
    (hX : ∀ i, 4 ≤ i → i ≤ r + 4 → (9 : ℚ) / 4 ≤ ratio (X.take i))
    (hXt : (2187 : ℚ) / 256 ≤ ratio X)
    (ht : ∀ k ≤ t.length, M / 2 ≤ ratio a * ratio (t.take k)) :
    goodTail (a ++ (X ++ t)) := by
  have lb := splice_lb a X t r M (by linarith) ha2 hX4 hXl hX hXt ht
  unfold goodTail
  refine ⟨fun i hi => ?_, ?_⟩
  · by_cases h1 : i ≤ a.length
    · rw [ratio_take_append, ratio_take_append, (show i - a.length = 0 by omega),
        List.take_zero, Nat.zero_sub, List.take_zero, ratio_nil, mul_one, mul_one]
      exact ha1 i h1
    · by_cases h2 : i = a.length + 1
      · rw [ratio_take_append, ratio_take_append, List.take_of_length_le (by omega : a.length ≤ i),
          (show i - a.length = 1 by omega), take_four hX4 (by norm_num),
          (show 1 - X.length = 0 by omega), List.take_zero, ratio_nil, mul_one, ratio_replicate]
        nlinarith
      · have := lb i hi (by omega)
        linarith
  · have hl : (a ++ (X ++ t)).length ≥ a.length + 2 := by simp; omega
    have := lb _ le_rfl hl
    rw [List.take_of_length_le le_rfl] at this
    linarith

/-- The spliced relative word `v[1..j] · X · v[j+5+h..l]`. -/
def W (h j : ℕ) (v X : List Bool) : List Bool := v.take j ++ (X ++ v.drop (j + 4 + h))

theorem complete_facts {h l r j : ℕ} {v X : List Bool}
    (hp : (j, v) ∈ complete h l) (hX : X ∈ Xset r) :
    (v.take j).length = j ∧ X.length = r + 4 ∧
    v = v.take j ++ (seg h ++ v.drop (j + 4 + h)) ∧
    (W h j v X).length = l + r - h ∧ j + 4 + h ≤ l ∧
    goodTail (W h j v X) ∧ ratio ((W h j v X).take j) ≤ 27 / 2 * K * ep ∧
    (∀ i ≤ (W h j v X).length, j + 2 ≤ i →
      9 / 4 * (9 * K * em) ≤ ratio ((W h j v X).take i)) := by
  simp only [complete, Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_words]
    at hp
  obtain ⟨⟨hj, hvl⟩, hpre, hlo, hhi, hjl, hseg, hfl⟩ := hp
  simp only [Xset, Finset.mem_filter, mem_words] at hX
  obtain ⟨hXl, hX4, hX, hXt⟩ := hX
  have hal : (v.take j).length = j := by simp [List.length_take]; omega
  have hdec : v = v.take j ++ (seg h ++ v.drop (j + 4 + h)) := by
    have e1 : (v.drop j).drop (4 + h) = v.drop (j + 4 + h) := by
      rw [List.drop_drop]; congr 1; omega
    conv_lhs => rw [← List.take_append_drop j v, ← List.take_append_drop (4 + h) (v.drop j)]
    rw [hseg, e1]
  have htl : (v.drop (j + 4 + h)).length = l - (j + 4 + h) := by simp [List.length_drop]; omega
  have ha1 : ∀ i ≤ (v.take j).length, (1 : ℚ) / 2 ≤ ratio ((v.take j).take i) := by
    intro i hi
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact num_mu.trans (hpre i (by omega))
  have ht : ∀ k ≤ (v.drop (j + 4 + h)).length,
      9 * K * em / 2 ≤ ratio (v.take j) * ratio ((v.drop (j + 4 + h)).take k) := by
    intro k hk
    have h1 := hfl (j + 4 + h + k) (by omega) (by omega)
    have h3 := take_three (v.take j) (seg h) (v.drop (j + 4 + h)) k
    rw [← hdec, hal, length_seg, (show j + (4 + h) + k = j + 4 + h + k by omega)] at h3
    rw [h3, ratio_append, ratio_append, ratio_seg] at h1
    have hA : (0 : ℚ) < 27 / 16 * (3 / 2) ^ h := by positivity
    have key : (27 / 16 * (3 / 2) ^ h) * (9 * K * em / 2) ≤
        (27 / 16 * (3 / 2) ^ h) * (ratio (v.take j) * ratio ((v.drop (j + 4 + h)).take k)) := by
      calc (27 / 16 * (3 / 2) ^ h) * (9 * K * em / 2)
          = 4 * K * em * ((243 / 128) * (3 / 2) ^ h) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    exact le_of_mul_le_mul_left key hA
  have hWl : (W h j v X).length = l + r - h := by
    simp only [W, List.length_append, hal, hXl, htl]; omega
  have hgood := splice_good (v.take j) X (v.drop (j + 4 + h)) r (9 * K * em) num_M_16 hlo ha1
    hX4 hXl hX hXt ht
  have hlb := splice_lb (v.take j) X (v.drop (j + 4 + h)) r (9 * K * em) num_M_nonneg hlo
    hX4 hXl hX hXt ht
  refine ⟨hal, hXl, hdec, hWl, hjl, hgood, ?_, ?_⟩
  · rw [W, ratio_take_append, hal, Nat.sub_self, List.take_zero, ratio_nil, mul_one,
      List.take_of_length_le (by omega)]
    exact hhi
  · intro i hi hji
    exact hlb i hi (by omega)

