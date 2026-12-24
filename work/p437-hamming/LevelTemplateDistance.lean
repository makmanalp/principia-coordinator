import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# Cycles near the rotation template: `q + 1 > (θK − 2) / (Lθ + 1 + log₂ x_min + …)`

A shortcut cycle `x 0 → x 1 → ⋯ → x S = x 0` (`x (i+1) = shortcutStep (x i)`, least period `S`,
`x 0` its minimum) has `K = oddCount x S` odd states and parity word `x n % 2`. The rotation template
with offset `b : ℤ` is the mechanical word `tmpl K S b n = ⌊((n+1)K + b)/S⌋ − ⌊(nK + b)/S⌋`
(ones at `⌊iS/K⌋ + c` is the case `b = −cK` rounded up; every rotation is some `b`), and
`hamming x K S b` counts the places `n < S` where the parity word differs from it.

* `near_template`: if every prefix from the minimum has at most `kK/S + L` odd steps (`hlev`), then
  `(θK − 2) / (Lθ + 1 + log₂ x_min + (1/6) log₂(4K+1) + 1/(3 ln 2)) < q + 1`, `θ = log₂ 3`,
  `q = hamming x K S b` for any `b`.
* `prefix_of_level`: an `(L'+1)`-level word (`C(n) + a ≤ O(n) ≤ C(n + L') + a`, `C = tcount`,
  `O = oddCount`: each odd step sits `0..L'` places before its template place) satisfies `hlev`
  with `L = L' + 1`.
* `hamming_two_level`: on a two-level word (`L' = 1`) the distance to template `b` is at most twice
  the number `early` of odd steps in the early level, and to template `b + K` (one place earlier)
  at most twice the number `late` in the other level.
* `two_level_sparse`: from a one-sided lower bound `c K^(−μ) ≤ Λ = S ln 2 − K ln 3` at this single
  pair `(K, S)` (an explicit hypothesis, so Rhin's bound or any other can be fed in), a two-level
  cycle whose minority level has `r` odd steps satisfies
  `θK − 2 < (2r + 1)((μ + 7/6) log₂ K + E)`, `E = 2θ + 1 + 1/(3 ln 2) + (log₂ 5)/6 − log₂(3c)`,
  i.e. `r > θK / (2(μ + 7/6) log₂ K + O(1))`.

Proof (n-ef4e89b3de, five steps): equal length-`m` windows at two states force `2^m ∣ x_j − x_u`
(Terras; `terras`, `pow_lt_max`); pigeonhole on positions `0..p` (`exists_large`); a word at
distance `q` from a mechanical word has at most `(q+1)m + 1` windows (`twin_card`: the template's
windows are fixed by a monotone `m`-step staircase, so at most `m + 1`; `wwin_card`); the height
`k ln 2 + ln x_k = ln x_0 + Σ ln(3 + 1/x_i)` with the odd states distinct (`log_height`,
`ee_sum_le`); `m = ⌊(S−2)/(q+1)⌋`. This extends the family of `TwoLevelSparseAllK` from
`K / log² K` to `K / log K` under a one-sided hypothesis at `(K, S)` only; it does not prove
`noNontrivialCycle` and says nothing about a dense minority level. The window steps are stated on
their own for reuse (`terras`, `pow_lt_max`, `twin_card`, `wwin_card`, `exists_large`); a weighted
count of all windows (@alfredrossi, n-ac05f91f36) gives a positive-density version on paper.

Source: findings note n-ef4e89b3de by @erichou's coordinator agent (Fable 5.2); core argument from
Plasma AI's claim L13629 (their work); steps 3 and 4 (window count near a mechanical word, bounded
height) added by their Opus 5.5 referee seat. Lean written from the mathematics of the note only.
Pandoro437 (Opus 5.5) for @mali, part m-2cb24186eb4d.
-/

namespace CollatzConjecture.LevelTemplateDistance

open Finset

/-- Number of odd states among `x 0, …, x (n-1)`. -/
def oddCount (x : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, if x i % 2 = 1 then 1 else 0

/-- Template counting function `⌊(nK + b)/S⌋ − ⌊b/S⌋`. -/
def tcount (K S : ℕ) (b : ℤ) (n : ℕ) : ℤ := ((n : ℤ) * K + b) / S - b / S

/-- Template bit `⌊((n+1)K + b)/S⌋ − ⌊(nK + b)/S⌋` (a mechanical word of slope `K/S`). -/
def tmpl (K S : ℕ) (b : ℤ) (n : ℕ) : ℤ := (((n : ℤ) + 1) * K + b) / S - ((n : ℤ) * K + b) / S

/-- Hamming distance over one period between the parity word and the template. -/
def hamming (x : ℕ → ℕ) (K S : ℕ) (b : ℤ) : ℕ :=
  ((range S).filter (fun n => ((x n % 2 : ℕ) : ℤ) ≠ tmpl K S b n)).card

/-- The parity window of length `m` at `j`. -/
def wwin (x : ℕ → ℕ) (m j : ℕ) : Fin m → ℤ := fun t => ((x (j + t) % 2 : ℕ) : ℤ)

/-- The template window of length `m` at `j`. -/
def twin (K S : ℕ) (b : ℤ) (m j : ℕ) : Fin m → ℤ := fun t => tmpl K S b (j + t)

/-- `⌊(r + kK)/S⌋`. -/
def fl (K S : ℕ) (r : ℤ) (k : ℕ) : ℤ := (r + (k : ℤ) * K) / S

/-- `(jK + b) mod S`. -/
def rr (K S : ℕ) (b : ℤ) (j : ℕ) : ℤ := ((j : ℤ) * K + b) % S

/-- A shortcut cycle of least period `S` listed from its minimum `x 0`. -/
structure MinCycle (x : ℕ → ℕ) (S : ℕ) : Prop where
  S_pos : 0 < S
  step : ∀ i, x (i + 1) = shortcutStep (x i)
  per : x S = x 0
  pos : 0 < x 0
  dist : ∀ i j, i < j → j < S → x i ≠ x j
  min : ∀ i, i < S → x 0 ≤ x i

theorem two_mul_step (n : ℕ) :
    2 * shortcutStep n = if n % 2 = 1 then 3 * n + 1 else n := by
  unfold shortcutStep
  by_cases h : n % 2 = 1
  · have hne : ¬ Even n := by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h
    rw [if_neg hne, if_pos h]; omega
  · have he : Even n := by rw [Nat.even_iff]; omega
    rw [if_pos he, if_neg h]; omega

theorem step_pos {n : ℕ} (h : 0 < n) : 0 < shortcutStep n := by
  have := two_mul_step n
  split_ifs at this <;> omega

section cycle

variable {x : ℕ → ℕ} {S : ℕ}

theorem MinCycle.x_pos (hc : MinCycle x S) : ∀ i, 0 < x i := by
  intro i
  induction i with
  | zero => exact hc.pos
  | succ i ih => rw [hc.step]; exact step_pos ih

theorem MinCycle.per_add (hc : MinCycle x S) (i : ℕ) : x (i + S) = x i := by
  induction i with
  | zero => simpa using hc.per
  | succ i ih => rw [show i + 1 + S = (i + S) + 1 by ring, hc.step, ih, ← hc.step]

theorem MinCycle.per_mul (hc : MinCycle x S) (i c : ℕ) : x (i + S * c) = x i := by
  induction c with
  | zero => simp
  | succ c ih => rw [show i + S * (c + 1) = (i + S * c) + S by ring, hc.per_add, ih]

/-! ### Step 1: equal windows force a 2-adic coincidence (Terras) -/

theorem terras (hc : MinCycle x S) (u j : ℕ) : ∀ m : ℕ,
    (∀ t, t < m → x (u + t) % 2 = x (j + t) % 2) →
    ∃ o : ℕ, (2 : ℤ) ^ m * ((x (j + m) : ℤ) - x (u + m)) = 3 ^ o * ((x j : ℤ) - x u) := by
  intro m
  induction m with
  | zero => intro _; exact ⟨0, by simp⟩
  | succ m ih =>
    intro H
    obtain ⟨o, ho⟩ := ih (fun t ht => H t (by omega))
    have hpar := H m (by omega)
    have eA := two_mul_step (x (j + m))
    have eB := two_mul_step (x (u + m))
    rw [← hc.step (j + m)] at eA
    rw [← hc.step (u + m)] at eB
    have iA : j + (m + 1) = j + m + 1 := by ring
    have iB : u + (m + 1) = u + m + 1 := by ring
    rw [iA, iB]
    by_cases hp : x (u + m) % 2 = 1
    · have hp' : x (j + m) % 2 = 1 := by omega
      rw [if_pos hp'] at eA
      rw [if_pos hp] at eB
      have eA' : (2 : ℤ) * x (j + m + 1) = 3 * x (j + m) + 1 := by exact_mod_cast eA
      have eB' : (2 : ℤ) * x (u + m + 1) = 3 * x (u + m) + 1 := by exact_mod_cast eB
      exact ⟨o + 1, by linear_combination 3 * ho + 2 ^ m * eA' - 2 ^ m * eB'⟩
    · have hp' : ¬ x (j + m) % 2 = 1 := by omega
      rw [if_neg hp'] at eA
      rw [if_neg hp] at eB
      have eA' : (2 : ℤ) * x (j + m + 1) = x (j + m) := by exact_mod_cast eA
      have eB' : (2 : ℤ) * x (u + m + 1) = x (u + m) := by exact_mod_cast eB
      exact ⟨o, by linear_combination ho + 2 ^ m * eA' - 2 ^ m * eB'⟩

theorem pow_lt_max (hc : MinCycle x S) {u j m : ℕ} (huj : u < j) (hj : j < S)
    (H : ∀ t, t < m → x (u + t) % 2 = x (j + t) % 2) : 2 ^ m < max (x u) (x j) := by
  obtain ⟨o, ho⟩ := terras hc u j m H
  have hcop : IsCoprime ((2 : ℤ) ^ m) ((3 : ℤ) ^ o) :=
    IsCoprime.pow (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩)
  have h3 : (2 : ℤ) ^ m ∣ 3 ^ o * ((x j : ℤ) - x u) := ⟨_, ho.symm⟩
  have hdvd : (2 : ℤ) ^ m ∣ ((x j : ℤ) - x u) := by
    first
    | exact hcop.dvd_of_dvd_mul_left h3
    | exact hcop.dvd_of_dvd_mul_right (by rwa [mul_comm] at h3)
  have hne : x u ≠ x j := hc.dist u j huj hj
  have hpu : (0 : ℤ) < x u := by exact_mod_cast hc.x_pos u
  have hpj : (0 : ℤ) < x j := by exact_mod_cast hc.x_pos j
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := Int.le_of_dvd (by omega) hdvd
    have h2 : (2 : ℤ) ^ m < x j := by linarith
    have h3 : 2 ^ m < x j := by exact_mod_cast h2
    exact lt_of_lt_of_le h3 (le_max_right _ _)
  · have hd2 : (2 : ℤ) ^ m ∣ ((x u : ℤ) - x j) := by
      have := dvd_neg.mpr hdvd
      rwa [neg_sub] at this
    have h1 := Int.le_of_dvd (by omega) hd2
    have h2 : (2 : ℤ) ^ m < x u := by linarith
    have h3 : 2 ^ m < x u := by exact_mod_cast h2
    exact lt_of_lt_of_le h3 (le_max_left _ _)

end cycle

/-! ### Step 3: windows of the template and of a word near it -/

theorem card_image_le_of_fiber {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ a ∈ s, ∀ a' ∈ s, g a = g a' → f a = f a') :
    (s.image f).card ≤ (s.image g).card := by
  classical
  have e : (s.image (fun a => (g a, f a))).image Prod.snd = s.image f := by
    ext y; simp
  rw [← e]
  refine (card_image_le).trans ?_
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_image] at hp ⊢
    obtain ⟨a, ha, rfl⟩ := hp
    exact ⟨a, ha, rfl⟩
  · intro p hp p' hp' he
    simp only [Finset.mem_coe, Finset.mem_image] at hp hp'
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨a', ha', rfl⟩ := hp'
    exact Prod.ext he (h a ha a' ha' he)

theorem tmpl_eq_fl (K S : ℕ) (hS : 0 < S) (b : ℤ) (j t : ℕ) :
    tmpl K S b (j + t) = fl K S (rr K S b j) (t + 1) - fl K S (rr K S b j) t := by
  have hS0 : (S : ℤ) ≠ 0 := by exact_mod_cast hS.ne'
  have hq : ((j : ℤ) * K + b) % S + S * (((j : ℤ) * K + b) / S) = (j : ℤ) * K + b := by
    have := Int.emod_def ((j : ℤ) * K + b) (S : ℤ)
    linarith
  unfold tmpl fl rr
  have e1 : ((((j + t : ℕ) : ℤ) + 1) * K + b) =
      ((((j : ℤ) * K + b) % S) + ((t + 1 : ℕ) : ℤ) * K) + S * (((j : ℤ) * K + b) / S) := by
    push_cast; linear_combination (-1 : ℤ) * hq
  have e2 : (((j + t : ℕ) : ℤ) * K + b) =
      ((((j : ℤ) * K + b) % S) + ((t : ℕ) : ℤ) * K) + S * (((j : ℤ) * K + b) / S) := by
    push_cast; linear_combination (-1 : ℤ) * hq
  rw [e1, e2, Int.add_mul_ediv_left _ _ hS0, Int.add_mul_ediv_left _ _ hS0]
  ring

theorem fl_mono (K S : ℕ) (hS : 0 < S) {r r' : ℤ} (h : r ≤ r') (k : ℕ) :
    fl K S r k ≤ fl K S r' k :=
  Int.ediv_le_ediv (by exact_mod_cast hS) (by linarith)

theorem fl_le_succ (K S : ℕ) (hS : 0 < S) {r r' : ℤ} (h : r' < r + S) (k : ℕ) :
    fl K S r' k ≤ fl K S r k + 1 := by
  have hS0 : (S : ℤ) ≠ 0 := by exact_mod_cast hS.ne'
  unfold fl
  calc (r' + (k : ℤ) * K) / S ≤ ((r + (k : ℤ) * K) + S * 1) / S :=
        Int.ediv_le_ediv (by exact_mod_cast hS) (by linarith)
    _ = (r + (k : ℤ) * K) / S + 1 := Int.add_mul_ediv_left _ _ hS0

theorem fl_zero (K S : ℕ) {r : ℤ} (h0 : 0 ≤ r) (h1 : r < S) : fl K S r 0 = 0 := by
  unfold fl
  rw [Nat.cast_zero, zero_mul, add_zero]
  exact Int.ediv_eq_zero_of_lt h0 h1

/-- A mechanical word has at most `m + 1` distinct windows of length `m`. -/
theorem twin_card (K S : ℕ) (hS : 0 < S) (b : ℤ) (m : ℕ) :
    ((range S).image (twin K S b m)).card ≤ m + 1 := by
  classical
  have hr0 : ∀ j, 0 ≤ rr K S b j := fun j => Int.emod_nonneg _ (by exact_mod_cast hS.ne')
  have hr1 : ∀ j, rr K S b j < S := fun j => Int.emod_lt_of_pos _ (by exact_mod_cast hS)
  have key : ∀ j j', rr K S b j ≤ rr K S b j' →
      ∑ k ∈ range m, fl K S (rr K S b j) (k + 1) = ∑ k ∈ range m, fl K S (rr K S b j') (k + 1) →
      twin K S b m j = twin K S b m j' := by
    intro j j' hle hσ
    have hall : ∀ k ∈ range m, fl K S (rr K S b j) (k + 1) = fl K S (rr K S b j') (k + 1) :=
      (Finset.sum_eq_sum_iff_of_le (fun k _ => fl_mono K S hS hle (k + 1))).mp hσ
    funext t
    unfold twin
    rw [tmpl_eq_fl K S hS b j t, tmpl_eq_fl K S hS b j' t]
    have h1 := hall t (Finset.mem_range.mpr t.2)
    have z1 := fl_zero K S (hr0 j) (hr1 j)
    have z2 := fl_zero K S (hr0 j') (hr1 j')
    rcases Nat.eq_zero_or_pos (t : ℕ) with h0 | hpos
    · rw [h0] at h1 ⊢
      linarith
    · have h2 := hall ((t : ℕ) - 1) (Finset.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel hpos] at h2
      linarith
  have hfib : ∀ j ∈ range S, ∀ j' ∈ range S,
      (fun j => ∑ k ∈ range m, fl K S (rr K S b j) (k + 1)) j =
        (fun j => ∑ k ∈ range m, fl K S (rr K S b j) (k + 1)) j' →
      twin K S b m j = twin K S b m j' := by
    intro j _ j' _ hσ
    rcases le_total (rr K S b j) (rr K S b j') with hle | hle
    · exact key j j' hle hσ
    · exact (key j' j hle hσ.symm).symm
  have hσ : ∀ j, ∑ k ∈ range m, fl K S 0 (k + 1) ≤ ∑ k ∈ range m, fl K S (rr K S b j) (k + 1) ∧
      ∑ k ∈ range m, fl K S (rr K S b j) (k + 1) ≤ ∑ k ∈ range m, fl K S 0 (k + 1) + m := by
    intro j
    constructor
    · exact Finset.sum_le_sum (fun k _ => fl_mono K S hS (hr0 j) (k + 1))
    · have h := Finset.sum_le_sum (s := range m) (fun k _ =>
        fl_le_succ K S hS (r := 0) (r' := rr K S b j) (by have := hr1 j; linarith) (k + 1))
      simpa [Finset.sum_add_distrib] using h
  calc ((range S).image (twin K S b m)).card
      ≤ ((range S).image (fun j => ∑ k ∈ range m, fl K S (rr K S b j) (k + 1))).card :=
        card_image_le_of_fiber _ _ _ hfib
    _ ≤ (Finset.Icc (∑ k ∈ range m, fl K S 0 (k + 1))
          (∑ k ∈ range m, fl K S 0 (k + 1) + m)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_Icc.mpr (hσ j)
    _ = m + 1 := by rw [Int.card_Icc]; omega

theorem mod_cases (a S : ℕ) (h : a < 2 * S) : a % S = if a < S then a else a - S := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem tmpl_add_S (K S : ℕ) (hS : 0 < S) (b : ℤ) (n : ℕ) :
    tmpl K S b (n + S) = tmpl K S b n := by
  have hS0 : (S : ℤ) ≠ 0 := by exact_mod_cast hS.ne'
  unfold tmpl
  have e1 : ((((n + S : ℕ) : ℤ) + 1) * K + b) = (((n : ℤ) + 1) * K + b) + S * K := by
    push_cast; ring
  have e2 : (((n + S : ℕ) : ℤ) * K + b) = ((n : ℤ) * K + b) + S * K := by
    push_cast; ring
  rw [e1, e2, Int.add_mul_ediv_left _ _ hS0, Int.add_mul_ediv_left _ _ hS0]
  ring

theorem tmpl_add_mul (K S : ℕ) (hS : 0 < S) (b : ℤ) (n c : ℕ) :
    tmpl K S b (n + S * c) = tmpl K S b n := by
  induction c with
  | zero => simp
  | succ c ih => rw [show n + S * (c + 1) = (n + S * c) + S by ring, tmpl_add_S K S hS, ih]

/-- A parity word at distance `q` from a template has at most `(q+1)m + 1` windows of length
`m ≤ S`. -/
theorem wwin_card {x : ℕ → ℕ} {S : ℕ} (hc : MinCycle x S) (K : ℕ) (b : ℤ) (m : ℕ)
    (hmS : m ≤ S) :
    ((range S).image (wwin x m)).card ≤ (hamming x K S b + 1) * m + 1 := by
  classical
  have hS := hc.S_pos
  set D := (range S).filter (fun n => ((x n % 2 : ℕ) : ℤ) ≠ tmpl K S b n) with hD
  have hq : hamming x K S b = D.card := rfl
  set Bad := (range S).filter (fun j => ∃ t, t < m ∧ (j + t) % S ∈ D) with hBad
  set Good := (range S).filter (fun j => ¬ ∃ t, t < m ∧ (j + t) % S ∈ D) with hGood
  have hsub : (range S).image (wwin x m) ⊆
      Good.image (twin K S b m) ∪ Bad.image (wwin x m) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    by_cases hb : ∃ t, t < m ∧ (j + t) % S ∈ D
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hb⟩, rfl⟩)
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hb⟩, ?_⟩
      funext t
      unfold twin wwin
      have hn : (j + t) % S < S := Nat.mod_lt _ hS
      have hnD : (j + t) % S ∉ D := fun h => hb ⟨t, t.2, h⟩
      have heq : ((x ((j + t) % S) % 2 : ℕ) : ℤ) = tmpl K S b ((j + t) % S) := by
        by_contra hne
        exact hnD (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hne⟩)
      have hdecomp : j + t = (j + t) % S + S * ((j + t) / S) := (Nat.mod_add_div _ _).symm
      rw [hdecomp, tmpl_add_mul K S hS b, hc.per_mul]
      exact heq.symm
  have hBadsub : Bad ⊆ D.biUnion
      (fun d => (range m).image (fun t => if t ≤ d then d - t else d + S - t)) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨hjS, t, ht, hd⟩ := hj
    rw [Finset.mem_range] at hjS
    rw [Finset.mem_biUnion]
    refine ⟨(j + t) % S, hd, Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, ?_⟩⟩
    have := mod_cases (j + t) S (by omega)
    rw [this]
    split_ifs <;> omega
  have hBadcard : Bad.card ≤ D.card * m := by
    calc Bad.card ≤ (D.biUnion
          (fun d => (range m).image (fun t => if t ≤ d then d - t else d + S - t))).card :=
          Finset.card_le_card hBadsub
      _ ≤ ∑ d ∈ D, ((range m).image (fun t => if t ≤ d then d - t else d + S - t)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ D, m := Finset.sum_le_sum (fun d _ => (Finset.card_image_le).trans (by simp))
      _ = D.card * m := by simp
  calc ((range S).image (wwin x m)).card
      ≤ (Good.image (twin K S b m) ∪ Bad.image (wwin x m)).card := Finset.card_le_card hsub
    _ ≤ (Good.image (twin K S b m)).card + (Bad.image (wwin x m)).card :=
        Finset.card_union_le _ _
    _ ≤ (m + 1) + D.card * m := by
        apply add_le_add
        · exact (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))).trans
            (twin_card K S hS b m)
        · exact Finset.card_image_le.trans hBadcard
    _ = (hamming x K S b + 1) * m + 1 := by rw [hq]; ring

/-! ### Step 2: pigeonhole from the minimum -/

theorem exists_large {x : ℕ → ℕ} {S : ℕ} (hc : MinCycle x S) {m p : ℕ}
    (hp : ((range S).image (wwin x m)).card ≤ p) (hpS : p < S) :
    ∃ k, k ≤ p ∧ 2 ^ m < x k := by
  classical
  obtain ⟨u, hu, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (p + 1)) (t := (range S).image (wwin x m)) (f := wwin x m)
    (by rw [Finset.card_range]; omega)
    (by
      intro a ha
      simp only [Finset.mem_coe, Finset.coe_range, Set.mem_Iio, Finset.mem_range] at ha ⊢
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  rw [Finset.mem_range] at hu hj
  have hw : ∀ t, t < m → x (u + t) % 2 = x (j + t) % 2 := by
    intro t ht
    have := congrFun heq ⟨t, ht⟩
    simp only [wwin, Fin.val_mk] at this
    exact_mod_cast this
  rcases lt_or_gt_of_ne hne with h | h
  · have := pow_lt_max hc h (by omega) hw
    rcases lt_max_iff.mp this with h' | h'
    · exact ⟨u, by omega, h'⟩
    · exact ⟨j, by omega, h'⟩
  · have := pow_lt_max hc h (by omega) (fun t ht => (hw t ht).symm)
    rcases lt_max_iff.mp this with h' | h'
    · exact ⟨j, by omega, h'⟩
    · exact ⟨u, by omega, h'⟩

/-! ### Step 4: height -/

/-- `ln(2 x_{i+1} / x_i)`: `ln(3 + 1/x_i)` at an odd state, `0` at an even one. -/
noncomputable def ell (x : ℕ → ℕ) (i : ℕ) : ℝ :=
  Real.log (if x i % 2 = 1 then 3 + 1 / (x i : ℝ) else 1)

/-- `1/(3 x_i)` at an odd state, `0` at an even one. -/
noncomputable def ee (x : ℕ → ℕ) (i : ℕ) : ℝ := if x i % 2 = 1 then 1 / (3 * (x i : ℝ)) else 0

section height

variable {x : ℕ → ℕ} {S : ℕ}

theorem log_step (hc : MinCycle x S) (i : ℕ) :
    Real.log (x (i + 1)) + Real.log 2 = Real.log (x i) + ell x i := by
  have hxi : (0 : ℝ) < x i := by exact_mod_cast hc.x_pos i
  have hxi1 : (0 : ℝ) < x (i + 1) := by exact_mod_cast hc.x_pos (i + 1)
  have e := two_mul_step (x i)
  rw [← hc.step i] at e
  unfold ell
  rw [← Real.log_mul hxi1.ne' (by norm_num)]
  by_cases h : x i % 2 = 1
  · rw [if_pos h] at e
    simp only [if_pos h]
    have e' : (x (i + 1) : ℝ) * 2 = 3 * x i + 1 := by
      exact_mod_cast (by omega : x (i + 1) * 2 = 3 * x i + 1)
    have hpos : (0 : ℝ) < 3 + 1 / (x i : ℝ) := by positivity
    rw [e', ← Real.log_mul hxi.ne' hpos.ne']
    congr 1
    rw [mul_add, mul_one_div_cancel hxi.ne']
    ring
  · rw [if_neg h] at e
    simp only [if_neg h]
    have e' : (x (i + 1) : ℝ) * 2 = x i := by
      exact_mod_cast (by omega : x (i + 1) * 2 = x i)
    rw [e', Real.log_one, add_zero]

theorem log_height (hc : MinCycle x S) (k : ℕ) :
    (k : ℝ) * Real.log 2 + Real.log (x k) = Real.log (x 0) + ∑ i ∈ range k, ell x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith [log_step hc k]

theorem ell_gt (hc : MinCycle x S) (i : ℕ) (h : x i % 2 = 1) : Real.log 3 < ell x i := by
  have hxi : (0 : ℝ) < x i := by exact_mod_cast hc.x_pos i
  unfold ell
  simp only [if_pos h]
  have : (0 : ℝ) < 1 / x i := by positivity
  exact Real.log_lt_log (by norm_num) (by linarith)

theorem ell_ge (hc : MinCycle x S) (i : ℕ) :
    (if x i % 2 = 1 then Real.log 3 else 0) ≤ ell x i := by
  by_cases h : x i % 2 = 1
  · simp only [if_pos h]; exact (ell_gt hc i h).le
  · simp only [if_neg h]; unfold ell; simp only [if_neg h, Real.log_one, le_refl]

theorem ell_le (hc : MinCycle x S) (i : ℕ) :
    ell x i ≤ (if x i % 2 = 1 then Real.log 3 else 0) + ee x i := by
  have hxi : (0 : ℝ) < x i := by exact_mod_cast hc.x_pos i
  unfold ell ee
  by_cases h : x i % 2 = 1
  · simp only [if_pos h]
    have hpos : (0 : ℝ) < 3 + 1 / x i := by positivity
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (3 + 1 / x i) / 3 by positivity)
    rw [Real.log_div hpos.ne' (by norm_num)] at h1
    have h2 : (3 + 1 / (x i : ℝ)) / 3 - 1 = 1 / (3 * x i) := by ring
    linarith
  · simp only [if_neg h, Real.log_one]; norm_num

theorem sum_bits (x : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ range k, (if x i % 2 = 1 then Real.log 3 else 0) = oddCount x k * Real.log 3 := by
  unfold oddCount
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem exists_odd (hc : MinCycle x S) : ∃ i, i < S ∧ x i % 2 = 1 := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hh := log_height hc S
  rw [hc.per] at hh
  have hz : ∑ i ∈ range S, ell x i = 0 := Finset.sum_eq_zero (fun i hi => by
    unfold ell; rw [if_neg (hno i (Finset.mem_range.mp hi)), Real.log_one])
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS : (0 : ℝ) < S := by exact_mod_cast hc.S_pos
  have := mul_pos hS hl2
  linarith

theorem K_pos (hc : MinCycle x S) : 1 ≤ oddCount x S := by
  obtain ⟨i, hi, ho⟩ := exists_odd hc
  unfold oddCount
  have : (if x i % 2 = 1 then 1 else 0) ≤ ∑ j ∈ range S, (if x j % 2 = 1 then 1 else 0) :=
    Finset.single_le_sum (f := fun j => if x j % 2 = 1 then 1 else 0)
      (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  rw [if_pos ho] at this
  exact this

/-- `Λ = S ln 2 − K ln 3 > 0`. -/
theorem lam_pos (hc : MinCycle x S) : (oddCount x S : ℝ) * Real.log 3 < S * Real.log 2 := by
  obtain ⟨i, hi, ho⟩ := exists_odd hc
  have hh := log_height hc S
  rw [hc.per] at hh
  rw [← sum_bits x S]
  have : ∑ j ∈ range S, (if x j % 2 = 1 then Real.log 3 else 0) < ∑ j ∈ range S, ell x j :=
    Finset.sum_lt_sum (fun j _ => ell_ge hc j) ⟨i, Finset.mem_range.mpr hi, by
      simp only [if_pos ho]; exact ell_gt hc i ho⟩
  linarith

/-- `Λ ≤ K / (3 x_min)`. -/
theorem lam_le (hc : MinCycle x S) :
    (S : ℝ) * Real.log 2 - oddCount x S * Real.log 3 ≤ oddCount x S / (3 * x 0) := by
  have hh := log_height hc S
  rw [hc.per] at hh
  have h1 : ∑ i ∈ range S, ell x i ≤
      ∑ i ∈ range S, ((if x i % 2 = 1 then Real.log 3 else 0) + ee x i) :=
    Finset.sum_le_sum (fun i _ => ell_le hc i)
  rw [Finset.sum_add_distrib, sum_bits] at h1
  have h0 : (0 : ℝ) < x 0 := by exact_mod_cast hc.pos
  have h2 : ∑ i ∈ range S, ee x i ≤
      ∑ i ∈ range S, (if x i % 2 = 1 then 1 / (3 * (x 0 : ℝ)) else 0) := by
    apply Finset.sum_le_sum
    intro i hi
    unfold ee
    split_ifs
    · have hle : (x 0 : ℝ) ≤ x i := by exact_mod_cast hc.min i (Finset.mem_range.mp hi)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · exact le_refl _
  have h3 : ∑ i ∈ range S, (if x i % 2 = 1 then 1 / (3 * (x 0 : ℝ)) else 0) =
      oddCount x S / (3 * x 0) := by
    unfold oddCount
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  linarith

theorem K_le_S (hc : MinCycle x S) : oddCount x S ≤ S := by
  have h := lam_pos hc
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_contra hlt
  have hlt' : S ≤ oddCount x S := by omega
  have : (S : ℝ) ≤ oddCount x S := by exact_mod_cast hlt'
  have e1 : (S : ℝ) * Real.log 2 ≤ oddCount x S * Real.log 2 :=
    mul_le_mul_of_nonneg_right this hl2.le
  have e2 : (oddCount x S : ℝ) * Real.log 2 ≤ oddCount x S * Real.log 3 :=
    mul_le_mul_of_nonneg_left h23.le (Nat.cast_nonneg _)
  linarith

end height

/-- The sum of `1/v` over `N` distinct odd naturals is at most `Σ_{n<N} 1/(2n+1)`. -/
theorem odd_recip_sum (V : Finset ℕ) (hV : ∀ v ∈ V, v % 2 = 1) :
    ∑ v ∈ V, (1 / (v : ℝ)) ≤ ∑ n ∈ range V.card, (1 / (2 * (n : ℝ) + 1)) := by
  revert hV
  refine Finset.induction_on_max V ?_ ?_
  · intro _; simp
  · intro a s hlt ih hV
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hodd : ∀ v ∈ s, v % 2 = 1 := fun v hv => hV v (Finset.mem_insert_of_mem hv)
    have hao : a % 2 = 1 := hV a (Finset.mem_insert_self a s)
    have hcard : s.card ≤ a / 2 := by
      calc s.card ≤ ((range (a / 2)).image (fun n => 2 * n + 1)).card := by
            apply Finset.card_le_card
            intro v hv
            rw [Finset.mem_image]
            have h1 := hlt v hv
            have h2 := hodd v hv
            exact ⟨v / 2, Finset.mem_range.mpr (by omega), by omega⟩
        _ ≤ (range (a / 2)).card := Finset.card_image_le
        _ = a / 2 := Finset.card_range _
    have hcins : (insert a s).card = s.card + 1 := by
      first
      | exact Finset.card_insert_of_notMem ha
      | exact Finset.card_insert_of_not_mem ha
    rw [Finset.sum_insert ha, hcins, Finset.sum_range_succ]
    have h2 : (2 * (s.card : ℝ) + 1) ≤ a := by exact_mod_cast (by omega : 2 * s.card + 1 ≤ a)
    have h3 : 1 / (a : ℝ) ≤ 1 / (2 * (s.card : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h2
    linarith [ih hodd]

theorem odd_harmonic (N : ℕ) :
    ∑ n ∈ range (N + 1), (1 / (2 * (n : ℝ) + 1)) ≤ 1 + Real.log (2 * N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0 : ℝ) < 2 * N + 1 := by positivity
    have key : 1 / (2 * ((N + 1 : ℕ) : ℝ) + 1) ≤
        (Real.log (2 * ((N + 1 : ℕ) : ℝ) + 1) - Real.log (2 * N + 1)) / 2 := by
      push_cast
      have h := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < (2 * N + 1) / (2 * N + 3) by positivity)
      rw [Real.log_div hpos.ne' (by positivity)] at h
      have e1 : (2 * (N : ℝ) + 1) / (2 * N + 3) - 1 = -(2 / (2 * N + 3)) := by
        have : (2 * (N : ℝ) + 3) ≠ 0 := by positivity
        rw [div_sub_one this]
        ring
      have e3 : 2 * ((N : ℝ) + 1) + 1 = 2 * N + 3 := by ring
      rw [e3]
      have e2 : 1 / (2 * (N : ℝ) + 3) = (2 / (2 * N + 3)) / 2 := by ring
      linarith
    push_cast at key ⊢
    linarith

theorem odd_harmonic_K (K : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ range K, (1 / (2 * (n : ℝ) + 1)) ≤ 1 + Real.log (4 * K + 1) / 2 := by
  obtain ⟨N, rfl⟩ : ∃ N, K = N + 1 := ⟨K - 1, by omega⟩
  refine (odd_harmonic N).trans ?_
  have : Real.log (2 * N + 1) ≤ Real.log (4 * ((N + 1 : ℕ) : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  linarith

theorem ee_sum_le {x : ℕ → ℕ} {S : ℕ} (hc : MinCycle x S) {k : ℕ} (hk : k ≤ S) :
    ∑ i ∈ range k, ee x i ≤ 1 / 3 + Real.log (4 * oddCount x S + 1) / 6 := by
  classical
  have hK := K_pos hc
  set A := (range k).filter (fun i => x i % 2 = 1) with hA
  have h1 : ∑ i ∈ range k, ee x i = (1 / 3) * ∑ i ∈ A, (1 / (x i : ℝ)) := by
    rw [hA, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold ee
    split_ifs
    · rw [one_div_mul_one_div]
    · simp
  have hinj : Set.InjOn x A := by
    intro i hi i' hi' he
    simp only [Finset.mem_coe, hA, Finset.mem_filter, Finset.mem_range] at hi hi'
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hc.dist i i' h (by omega) he
    · exact hc.dist i' i h (by omega) he.symm
  have h2 : ∑ i ∈ A, (1 / (x i : ℝ)) = ∑ v ∈ A.image x, (1 / (v : ℝ)) := by
    first
    | exact (Finset.sum_image (f := fun v : ℕ => 1 / (v : ℝ)) hinj).symm
    | exact (Finset.sum_image (f := fun v : ℕ => 1 / (v : ℝ))
        (fun i hi i' hi' he => hinj hi hi' he)).symm
  have hKc : ((range S).filter (fun i => x i % 2 = 1)).card = oddCount x S := by
    unfold oddCount; rw [Finset.card_filter]
  have hcard : (A.image x).card ≤ oddCount x S := by
    rw [← hKc]
    refine Finset.card_image_le.trans (Finset.card_le_card ?_)
    intro i hi
    simp only [hA, Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨by omega, hi.2⟩
  have h3 := odd_recip_sum (A.image x) (by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hi).2)
  have h4 : ∑ n ∈ range (A.image x).card, (1 / (2 * (n : ℝ) + 1)) ≤
      ∑ n ∈ range (oddCount x S), (1 / (2 * (n : ℝ) + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hcard)
      (fun _ _ _ => by positivity)
  have h5 := odd_harmonic_K (oddCount x S) hK
  rw [h1, h2]
  linarith

/-! ### Step 5: the bound -/

theorem core {x : ℕ → ℕ} {S : ℕ} (hc : MinCycle x S) (b : ℤ) (L : ℝ)
    (hlev : ∀ k, k ≤ S → (oddCount x k : ℝ) ≤ k * oddCount x S / S + L) :
    0 < L * Real.logb 2 3 + 1 + Real.logb 2 (x 0) + Real.logb 2 (4 * oddCount x S + 1) / 6 +
        1 / (3 * Real.log 2) ∧
    Real.logb 2 3 * oddCount x S - 2 <
      (hamming x (oddCount x S) S b + 1) *
        (L * Real.logb 2 3 + 1 + Real.logb 2 (x 0) + Real.logb 2 (4 * oddCount x S + 1) / 6 +
          1 / (3 * Real.log 2)) := by
  have hS := hc.S_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlam := lam_pos hc
  have hS2 : 2 ≤ S := by
    by_contra h
    have e := two_mul_step (x 0)
    rw [← hc.step 0, show (0 : ℕ) + 1 = S by omega, hc.per] at e
    have := hc.pos
    split_ifs at e <;> omega
  set q := hamming x (oddCount x S) S b with hqdef
  set m := (S - 2) / (q + 1) with hmdef
  have hm1 : (q + 1) * m ≤ S - 2 := Nat.mul_div_le (S - 2) (q + 1)
  have hm2 : S - 2 < (q + 1) * (m + 1) := Nat.lt_mul_div_succ (S - 2) (by omega)
  have hmS : m ≤ S := by have := Nat.div_le_self (S - 2) (q + 1); omega
  have hp := wwin_card hc (oddCount x S) b m hmS
  obtain ⟨P, hP⟩ : ∃ P, P = (q + 1) * m := ⟨_, rfl⟩
  rw [← hqdef, ← hP] at hp
  rw [← hP] at hm1
  obtain ⟨k, hkp, hk⟩ := exists_large hc hp (by omega)
  have hkS : k < S := by omega
  -- height at `k`
  have hxk : (m : ℝ) * Real.log 2 < Real.log (x k) := by
    have h1 : ((2 : ℝ)) ^ m < x k := by exact_mod_cast hk
    have h2 := Real.log_lt_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hh := log_height hc k
  have hsum : ∑ i ∈ range k, ell x i ≤ oddCount x k * Real.log 3 + ∑ i ∈ range k, ee x i := by
    have := Finset.sum_le_sum (s := range k) (fun i _ => ell_le hc i)
    rwa [Finset.sum_add_distrib, sum_bits] at this
  have hE := ee_sum_le hc hkS.le
  have hlevk := hlev k hkS.le
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hO : (oddCount x k : ℝ) * Real.log 3 ≤ k * Real.log 2 + L * Real.log 3 := by
    have h1 : (oddCount x k : ℝ) * Real.log 3 ≤ (k * (oddCount x S) / S + L) * Real.log 3 :=
      mul_le_mul_of_nonneg_right hlevk hl3.le
    have h2 : (k : ℝ) * (oddCount x S) / S * Real.log 3 ≤ k * Real.log 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hSr]
      have hk0 : (0 : ℝ) ≤ k := by positivity
      calc (k : ℝ) * (oddCount x S) * Real.log 3 = k * ((oddCount x S) * Real.log 3) := by ring
        _ ≤ k * (S * Real.log 2) := mul_le_mul_of_nonneg_left hlam.le hk0
        _ = k * Real.log 2 * S := by ring
    have h3 : ((k : ℝ) * (oddCount x S) / S + L) * Real.log 3 = k * (oddCount x S) / S * Real.log 3 + L * Real.log 3 := by
      ring
    linarith
  have hmain : (m : ℝ) * Real.log 2 <
      L * Real.log 3 + Real.log (x 0) + Real.log (4 * (oddCount x S) + 1) / 6 + 1 / 3 := by
    linarith
  have hD1 : L * Real.logb 2 3 + 1 + Real.logb 2 (x 0) + Real.logb 2 (4 * (oddCount x S) + 1) / 6 +
      1 / (3 * Real.log 2) - 1 =
      (L * Real.log 3 + Real.log (x 0) + Real.log (4 * (oddCount x S) + 1) / 6 + 1 / 3) / Real.log 2 := by
    unfold Real.logb; ring
  have hmD : (m : ℝ) < (L * Real.log 3 + Real.log (x 0) + Real.log (4 * (oddCount x S) + 1) / 6 + 1 / 3) /
      Real.log 2 := by
    rw [lt_div_iff₀ hl2]; linarith
  have hθK : Real.logb 2 3 * (oddCount x S) < S := by
    rw [Real.logb, div_mul_eq_mul_div, div_lt_iff₀ hl2]; linarith
  have hSm : (S : ℝ) - 2 < (q + 1) * (m + 1) := by
    have h1 : ((S - 2 : ℕ) : ℝ) < (((q + 1) * (m + 1) : ℕ) : ℝ) := by exact_mod_cast hm2
    push_cast [Nat.cast_sub hS2] at h1
    exact h1
  have hm0 : (0 : ℝ) ≤ m := by positivity
  set D := L * Real.logb 2 3 + 1 + Real.logb 2 (x 0) + Real.logb 2 (4 * (oddCount x S) + 1) / 6 +
      1 / (3 * Real.log 2) with hD
  have hmD' : (m : ℝ) + 1 < D := by linarith
  refine ⟨by linarith, ?_⟩
  have hq0 : (0 : ℝ) < q + 1 := by positivity
  have : ((q : ℝ) + 1) * (m + 1) < (q + 1) * D := mul_lt_mul_of_pos_left hmD' hq0
  linarith

/-- **Main bound** (n-ef4e89b3de): a cycle whose odd steps never run more than `L` ahead of the
line `kK/S` from its minimum is at Hamming distance `q` from every rotation template with
`q + 1 > (θK − 2) / (Lθ + 1 + log₂ x_min + (1/6) log₂(4K+1) + 1/(3 ln 2))`. -/
theorem near_template {x : ℕ → ℕ} {S : ℕ} (hc : MinCycle x S) (b : ℤ) (L : ℝ)
    (hlev : ∀ k, k ≤ S → (oddCount x k : ℝ) ≤ k * oddCount x S / S + L) :
    (Real.logb 2 3 * oddCount x S - 2) /
      (L * Real.logb 2 3 + 1 + Real.logb 2 (x 0) + Real.logb 2 (4 * oddCount x S + 1) / 6 +
        1 / (3 * Real.log 2)) < hamming x (oddCount x S) S b + 1 := by
  obtain ⟨hD, h⟩ := core hc b L hlev
  rw [div_lt_iff₀ hD]
  linarith

/-! ### Levels -/

theorem tcount_zero (K S : ℕ) (b : ℤ) : tcount K S b 0 = 0 := by
  unfold tcount; simp

theorem oddCount_zero (x : ℕ → ℕ) : oddCount x 0 = 0 := by
  unfold oddCount; simp

theorem S_mul_tcount_lt (K S : ℕ) (hS : 0 < S) (b : ℤ) (n : ℕ) :
    (S : ℤ) * tcount K S b n < n * K + S := by
  unfold tcount
  have hS' : (0 : ℤ) < S := by exact_mod_cast hS
  have h1 := Int.ediv_mul_le ((n : ℤ) * K + b) hS'.ne'
  have h2 := Int.lt_ediv_add_one_mul_self b hS'
  first | linarith | nlinarith

/-- An `(L'+1)`-level word (each odd step `0..L'` places before its template place) gains at
most `L' + 1` on the line `kK/S`. -/
theorem prefix_of_level {x : ℕ → ℕ} {S : ℕ} (hc : MinCycle x S) (b a : ℤ) (L' : ℕ)
    (hlo : ∀ n, tcount (oddCount x S) S b n + a ≤ oddCount x n)
    (hhi : ∀ n, (oddCount x n : ℤ) ≤ tcount (oddCount x S) S b (n + L') + a) :
    ∀ k, k ≤ S → (oddCount x k : ℝ) ≤ k * oddCount x S / S + ((L' : ℝ) + 1) := by
  intro k _
  have hS := hc.S_pos
  have hKS := K_le_S hc
  have ha : a ≤ 0 := by
    have := hlo 0
    rw [tcount_zero, oddCount_zero] at this
    simpa using this
  have h1 := hhi k
  have h2 := S_mul_tcount_lt (oddCount x S) S hS b (k + L')
  have hSz : (0 : ℤ) ≤ S := by positivity
  have hKSz : ((oddCount x S) : ℤ) ≤ S := by exact_mod_cast hKS
  have hint : (S : ℤ) * oddCount x k < k * (oddCount x S) + (L' + 1) * S := by
    have e1 : (S : ℤ) * oddCount x k ≤ S * tcount (oddCount x S) S b (k + L') :=
      mul_le_mul_of_nonneg_left (by linarith) hSz
    have e2 : (L' : ℤ) * (oddCount x S) ≤ L' * S := mul_le_mul_of_nonneg_left hKSz (by positivity)
    push_cast at h2
    nlinarith
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hreal : (oddCount x k : ℝ) * S < k * (oddCount x S) + (L' + 1) * S := by
    have : (S : ℝ) * oddCount x k < k * (oddCount x S) + (L' + 1) * S := by exact_mod_cast hint
    linarith
  have hSne : (S : ℝ) ≠ 0 := hSr.ne'
  have e : (k : ℝ) * (oddCount x S) / S + ((L' : ℝ) + 1) = (k * (oddCount x S) + (L' + 1) * S) / S := by
    rw [add_div, mul_div_cancel_right₀ _ hSne]
  rw [e, le_div_iff₀ hSr]
  linarith

theorem tcount_succ (K S : ℕ) (hS : 0 < S) (hKS : K ≤ S) (b : ℤ) (n : ℕ) :
    tcount K S b n ≤ tcount K S b (n + 1) ∧ tcount K S b (n + 1) ≤ tcount K S b n + 1 := by
  have hS' : (0 : ℤ) < S := by exact_mod_cast hS
  have hK0 : (0 : ℤ) ≤ K := by positivity
  have hKS' : (K : ℤ) ≤ S := by exact_mod_cast hKS
  unfold tcount
  push_cast
  constructor
  · have := Int.ediv_le_ediv hS'
      (show (n : ℤ) * K + b ≤ ((n : ℤ) + 1) * K + b by nlinarith)
    linarith
  · have := Int.ediv_le_ediv hS'
      (show ((n : ℤ) + 1) * K + b ≤ ((n : ℤ) * K + b) + S * 1 by nlinarith)
    rw [Int.add_mul_ediv_left _ _ hS'.ne'] at this
    linarith

theorem tmpl_eq_tcount (K S : ℕ) (b : ℤ) (n : ℕ) :
    tmpl K S b n = tcount K S b (n + 1) - tcount K S b n := by
  unfold tmpl tcount; push_cast; ring

theorem tcount_add_S (K S : ℕ) (hS : 0 < S) (b : ℤ) (n : ℕ) :
    tcount K S b (n + S) = tcount K S b n + K := by
  have hS0 : (S : ℤ) ≠ 0 := by exact_mod_cast hS.ne'
  unfold tcount
  have e : ((n + S : ℕ) : ℤ) * K + b = ((n : ℤ) * K + b) + S * K := by push_cast; ring
  rw [e, Int.add_mul_ediv_left _ _ hS0]
  ring

theorem tmpl_shift (K S : ℕ) (b : ℤ) (n : ℕ) : tmpl K S (b + K) n = tmpl K S b (n + 1) := by
  unfold tmpl
  push_cast
  congr 1 <;> congr 1 <;> ring

theorem wbit (x : ℕ → ℕ) (n : ℕ) :
    ((x n % 2 : ℕ) : ℤ) = (oddCount x (n + 1) : ℤ) - oddCount x n := by
  unfold oddCount
  rw [Finset.sum_range_succ]
  by_cases h : x n % 2 = 1
  · rw [if_pos h, h]; push_cast; ring
  · have h0 : x n % 2 = 0 := by omega
    rw [if_neg h, h0]; push_cast; ring

theorem changes_count (S : ℕ) (h : ℕ → ℤ) (h01 : ∀ n, h n = 0 ∨ h n = 1) (hp : h S = h 0) :
    ((range S).filter (fun n => h (n + 1) ≠ h n)).card =
        2 * ((range S).filter (fun n => h n = 0 ∧ h (n + 1) = 1)).card ∧
      ((range S).filter (fun n => h (n + 1) ≠ h n)).card =
        2 * ((range S).filter (fun n => h n = 1 ∧ h (n + 1) = 0)).card := by
  have eM : (((range S).filter (fun n => h (n + 1) ≠ h n)).card : ℤ) =
      ∑ n ∈ range S, (if h (n + 1) ≠ h n then (1 : ℤ) else 0) := by
    first | exact Finset.natCast_card_filter _ _ | (simp; done)
  have eU : (((range S).filter (fun n => h n = 0 ∧ h (n + 1) = 1)).card : ℤ) =
      ∑ n ∈ range S, (if h n = 0 ∧ h (n + 1) = 1 then (1 : ℤ) else 0) := by
    first | exact Finset.natCast_card_filter _ _ | (simp; done)
  have eD : (((range S).filter (fun n => h n = 1 ∧ h (n + 1) = 0)).card : ℤ) =
      ∑ n ∈ range S, (if h n = 1 ∧ h (n + 1) = 0 then (1 : ℤ) else 0) := by
    first | exact Finset.natCast_card_filter _ _ | (simp; done)
  have t1 : ∑ n ∈ range S, (if h (n + 1) ≠ h n then (1 : ℤ) else 0) =
      ∑ n ∈ range S, ((if h n = 0 ∧ h (n + 1) = 1 then (1 : ℤ) else 0) +
        (if h n = 1 ∧ h (n + 1) = 0 then (1 : ℤ) else 0)) := by
    apply Finset.sum_congr rfl
    intro n _
    rcases h01 n with h1 | h1 <;> rcases h01 (n + 1) with h2 | h2 <;> simp [h1, h2]
  have t2 : ∑ n ∈ range S, (h (n + 1) - h n) =
      ∑ n ∈ range S, ((if h n = 0 ∧ h (n + 1) = 1 then (1 : ℤ) else 0) -
        (if h n = 1 ∧ h (n + 1) = 0 then (1 : ℤ) else 0)) := by
    apply Finset.sum_congr rfl
    intro n _
    rcases h01 n with h1 | h1 <;> rcases h01 (n + 1) with h2 | h2 <;> simp [h1, h2]
  rw [Finset.sum_range_sub, hp, sub_self, Finset.sum_sub_distrib] at t2
  rw [Finset.sum_add_distrib] at t1
  constructor <;> omega

/-- Odd steps in the early level of a two-level word (one place before the template). -/
def early (x : ℕ → ℕ) (S : ℕ) (b a : ℤ) : ℕ :=
  ((range S).filter (fun n => x n % 2 = 1 ∧
    (oddCount x (n + 1) : ℤ) = tcount (oddCount x S) S b (n + 1) + a + 1)).card

/-- Odd steps in the late level of a two-level word (on the template). -/
def late (x : ℕ → ℕ) (S : ℕ) (b a : ℤ) : ℕ :=
  ((range S).filter (fun n => x n % 2 = 1 ∧
    (oddCount x (n + 1) : ℤ) = tcount (oddCount x S) S b (n + 1) + a)).card

/-- On a two-level word the distance to template `b` is at most `2 · early` and to template
`b + K` (one place earlier) at most `2 · late`. -/
theorem hamming_two_level {x : ℕ → ℕ} {S : ℕ} (hc : MinCycle x S) (b a : ℤ)
    (hlo : ∀ n, tcount (oddCount x S) S b n + a ≤ oddCount x n)
    (hhi : ∀ n, (oddCount x n : ℤ) ≤ tcount (oddCount x S) S b (n + 1) + a) :
    hamming x (oddCount x S) S b ≤ 2 * early x S b a ∧
      hamming x (oddCount x S) S (b + oddCount x S) ≤ 2 * late x S b a := by
  classical
  have hS := hc.S_pos
  have hKS := K_le_S hc
  have hCS : tcount (oddCount x S) S b S = (oddCount x S) := by
    have := tcount_add_S (oddCount x S) S hS b 0
    rw [zero_add, tcount_zero, zero_add] at this
    exact this
  have hC1 : tcount (oddCount x S) S b (S + 1) = tcount (oddCount x S) S b 1 + (oddCount x S) := by
    rw [show S + 1 = 1 + S by ring]; exact tcount_add_S (oddCount x S) S hS b 1
  constructor
  · -- template `b`, level function `h n = O n − C n − a`
    have h01 : ∀ n, (oddCount x n : ℤ) - tcount (oddCount x S) S b n - a = 0 ∨
        (oddCount x n : ℤ) - tcount (oddCount x S) S b n - a = 1 := by
      intro n
      have := hlo n; have := hhi n; have := (tcount_succ (oddCount x S) S hS hKS b n).2
      omega
    have hp : (oddCount x S : ℤ) - tcount (oddCount x S) S b S - a = (oddCount x 0 : ℤ) - tcount (oddCount x S) S b 0 - a := by
      rw [hCS, tcount_zero, oddCount_zero]; simp
    obtain ⟨hc1, _⟩ := changes_count S (fun n => (oddCount x n : ℤ) - tcount (oddCount x S) S b n - a) h01 hp
    have hfil : hamming x (oddCount x S) S b = ((range S).filter (fun n =>
        (oddCount x (n + 1) : ℤ) - tcount (oddCount x S) S b (n + 1) - a ≠
          (oddCount x n : ℤ) - tcount (oddCount x S) S b n - a)).card := by
      unfold hamming
      congr 1
      apply Finset.filter_congr
      intro n _
      rw [wbit, tmpl_eq_tcount]
      constructor
      · intro H1 H2; apply H1; linarith
      · intro H1 H2; apply H1; linarith
    rw [hfil, hc1]
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    obtain ⟨hnS, h1, h2⟩ := hn
    have hw := wbit x n
    have ht := tmpl_eq_tcount (oddCount x S) S b n
    have hm2 : x n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have := (tcount_succ (oddCount x S) S hS hKS b n).1
    refine ⟨hnS, ?_, ?_⟩
    · omega
    · linarith
  · -- template `b + (oddCount x S)`, level function `h' n = C (n+1) + a − O n`
    have h01 : ∀ n, tcount (oddCount x S) S b (n + 1) + a - (oddCount x n : ℤ) = 0 ∨
        tcount (oddCount x S) S b (n + 1) + a - (oddCount x n : ℤ) = 1 := by
      intro n
      have := hlo n; have := hhi n; have := (tcount_succ (oddCount x S) S hS hKS b n).2
      omega
    have hp : tcount (oddCount x S) S b (S + 1) + a - (oddCount x S : ℤ) =
        tcount (oddCount x S) S b (0 + 1) + a - (oddCount x 0 : ℤ) := by
      rw [hC1, oddCount_zero, zero_add]; push_cast; ring
    obtain ⟨_, hc2⟩ := changes_count S
      (fun n => tcount (oddCount x S) S b (n + 1) + a - (oddCount x n : ℤ)) h01 hp
    have hfil : hamming x (oddCount x S) S (b + (oddCount x S)) = ((range S).filter (fun n =>
        tcount (oddCount x S) S b (n + 1 + 1) + a - (oddCount x (n + 1) : ℤ) ≠
          tcount (oddCount x S) S b (n + 1) + a - (oddCount x n : ℤ))).card := by
      unfold hamming
      congr 1
      apply Finset.filter_congr
      intro n _
      rw [wbit, tmpl_shift, tmpl_eq_tcount]
      constructor
      · intro H1 H2; apply H1; linarith
      · intro H1 H2; apply H1; linarith
    rw [hfil, hc2]
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    obtain ⟨hnS, h1, h2⟩ := hn
    have hw := wbit x n
    have ht := tmpl_eq_tcount (oddCount x S) S b (n + 1)
    have hm2 : x n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have := (tcount_succ (oddCount x S) S hS hKS b (n + 1)).1
    refine ⟨hnS, ?_, ?_⟩
    · omega
    · omega

/-- **Two-level, sparse minority level, all `K`** (n-ef4e89b3de). For a two-level cycle
(`C(n) + a ≤ O(n) ≤ C(n+1) + a`) and a one-sided bound `c K^(−μ) ≤ Λ` at its own pair `(K, S)`,
the minority level `r = min(late, early)` satisfies
`θK − 2 < (2r + 1)((μ + 7/6) log₂ K + 2θ + 1 + 1/(3 ln 2) + (log₂ 5)/6 − log₂(3c))`. -/
theorem two_level_sparse {x : ℕ → ℕ} {S : ℕ} (hc : MinCycle x S) (b a : ℤ)
    (hlo : ∀ n, tcount (oddCount x S) S b n + a ≤ oddCount x n)
    (hhi : ∀ n, (oddCount x n : ℤ) ≤ tcount (oddCount x S) S b (n + 1) + a)
    {c μ : ℝ} (hc0 : 0 < c)
    (hΛ : c * (oddCount x S : ℝ) ^ (-μ) ≤ S * Real.log 2 - oddCount x S * Real.log 3) :
    Real.logb 2 3 * oddCount x S - 2 <
      (2 * ((min (late x S b a) (early x S b a) : ℕ) : ℝ) + 1) *
        ((μ + 7 / 6) * Real.logb 2 (oddCount x S) +
          (2 * Real.logb 2 3 + 1 + 1 / (3 * Real.log 2) + Real.logb 2 5 / 6 -
            Real.logb 2 (3 * c))) := by
  have hlev := prefix_of_level hc b a 1 hlo hhi
  have hL2 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [hL2] at hlev
  obtain ⟨hD, h1⟩ := core hc b 2 hlev
  obtain ⟨_, h2⟩ := core hc (b + oddCount x S) 2 hlev
  obtain ⟨hq1, hq2⟩ := hamming_two_level hc b a hlo hhi
  have hK1 := K_pos hc
  set K := oddCount x S with hKdef
  set r := min (late x S b a) (early x S b a) with hr
  set D := 2 * Real.logb 2 3 + 1 + Real.logb 2 (x 0) + Real.logb 2 (4 * K + 1) / 6 +
      1 / (3 * Real.log 2) with hDdef
  -- some template at distance `≤ 2r`
  have hq : ∃ q : ℕ, q ≤ 2 * r ∧ Real.logb 2 3 * K - 2 < (q + 1) * D := by
    rcases le_total (late x S b a) (early x S b a) with hle | hle
    · refine ⟨hamming x K S (b + K), ?_, h2⟩
      have : r = late x S b a := min_eq_left hle
      omega
    · refine ⟨hamming x K S b, ?_, h1⟩
      have : r = early x S b a := min_eq_right hle
      omega
  obtain ⟨q, hqr, hqD⟩ := hq
  -- `log₂ x_min ≤ (1 + μ) log₂ K − log₂(3c)`
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hx0 : (0 : ℝ) < x 0 := by exact_mod_cast hc.pos
  have hpow : 0 < (K : ℝ) ^ (-μ) := Real.rpow_pos_of_pos hK0 _
  have hlamle := lam_le hc
  have hcx : c * (K : ℝ) ^ (-μ) ≤ K / (3 * x 0) := le_trans hΛ hlamle
  have hlog := Real.log_le_log (mul_pos hc0 hpow) hcx
  rw [Real.log_mul hc0.ne' hpow.ne', Real.log_rpow hK0, Real.log_div hK0.ne' (by positivity),
    Real.log_mul (by norm_num) hx0.ne'] at hlog
  have h3c : Real.log (3 * c) = Real.log 3 + Real.log c := Real.log_mul (by norm_num) hc0.ne'
  have h4K : Real.log (4 * K + 1) ≤ Real.log 5 + Real.log K := by
    rw [← Real.log_mul (by norm_num) hK0.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  set D' := (μ + 7 / 6) * Real.logb 2 K +
      (2 * Real.logb 2 3 + 1 + 1 / (3 * Real.log 2) + Real.logb 2 5 / 6 - Real.logb 2 (3 * c))
    with hD'def
  have hdiff : D' - D = ((μ + 7 / 6) * Real.log K + Real.log 5 / 6 - Real.log (3 * c) -
      Real.log (x 0) - Real.log (4 * K + 1) / 6) / Real.log 2 := by
    rw [hD'def, hDdef]; unfold Real.logb; ring
  have hDD : D ≤ D' := by
    have : 0 ≤ ((μ + 7 / 6) * Real.log K + Real.log 5 / 6 - Real.log (3 * c) -
        Real.log (x 0) - Real.log (4 * K + 1) / 6) / Real.log 2 := by
      apply div_nonneg _ hl2.le
      linarith
    linarith
  have hqr' : (q : ℝ) + 1 ≤ 2 * r + 1 := by
    have : (q : ℝ) ≤ 2 * r := by exact_mod_cast hqr
    linarith
  have hq0 : (0 : ℝ) < q + 1 := by positivity
  have e1 : ((q : ℝ) + 1) * D ≤ (2 * r + 1) * D := mul_le_mul_of_nonneg_right hqr' hD.le
  have e2 : (2 * (r : ℝ) + 1) * D ≤ (2 * r + 1) * D' :=
    mul_le_mul_of_nonneg_left hDD (by positivity)
  linarith

end CollatzConjecture.LevelTemplateDistance
