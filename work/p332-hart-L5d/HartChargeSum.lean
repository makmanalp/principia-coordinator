import Collatz.Community.Ledger.HartLeafCharging

/-!
# Hart §4 (14) on one leaf window: summation over tests, grades and octaves (#501 L5(d))

Source: @matthewhart, "A square-root test for every affine pair" (16 Dec, linked from
n-68676185e9), Part II §4 ("Charging comparisons without conditioning on success", the count
(14) with the octave formula (16)) and Part III §7 (pointwise form); line check n-4f83b66f7d
(Pandoro302). Formalized by Pandoro332 (@mali's coordinator) on top of Pandoro330's
`HartLeafCharging` (L5(c)), Pandoro327's `HartSampleTail` (L5(b)) and Pandoro325's
`HartSupermartingale` (L5(a)). Plan: work/p321-hart-transfer/PLAN.md.

* `octChanges g l`: adjacent label changes in the octave `[2^l, 2^{l+1})`.
* `changes_le_octaves`: octave counts `≤ ε 2^l` on `[l₀, l₁]` bound the changes in any interval
  `[a, b] ⊆ [2^{l₀}, 2^{l₁+1})` by `2 ε b`.
* `term_bound`: one term of `charge_card` (site map `z ↦ f ⌊α z⌋ + o − s`) through
  `card_charge_le` and the octave hypothesis.
* `prevFail_window`: the earlier tests fail on a window of length `⌊W⌋ + 1`
  (`W = 1/α = 2^{t_i}/(3^j u)`) at most `4 q_i W` times, from `sample_fail_card` and Hart's
  `W ≥ 2^{t_{i−1}}`.
* `charge_window_bound` (main): on a leaf window `z ∈ [lo, lo + L)`, the parameters whose two arm
  labels differ number at most `(L + 2·2^{t_n}) λ^n (2 EV0Const)/M` plus
  `Σ_{i ≤ n} #band_i · #siteTypes · 8 ε q_i (3 (lo + L) + (2E + 1) 2^{t_i})`, when the sites lie in
  octaves `[l₀, l₁]` carrying `≤ ε 2^l` changes each.

The hypotheses `hW0`, `hW` (Hart's `W ≥ 2^{t_{i−1}}`, from `T₀ ≥ C(1+B)^2`) and `hlow`, `hhigh`
(the octave formula (16) with `k/2 ≤ l ≤ k`) are kept explicit here; deriving them from the
choice of `T₀` and `t_n ≤ k/4`, and the bridge from `x ∈ [X, 2X)` to leaf windows, remain.

**This file does not prove `HartOrientTransfer` nor Collatz.**
-/

namespace CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum

open Classical
open CollatzConjecture.AffineCriterion.HartTransfer.Supermart
open CollatzConjecture.AffineCriterion.HartTransfer.Sample
open CollatzConjecture.AffineCriterion.HartTransfer.Charge

/-- Adjacent label changes of `g` in the octave `[2^l, 2^{l+1})`. -/
noncomputable def octChanges (g : ℕ → Bool) (l : ℕ) : ℕ :=
  ((Finset.Ico (2 ^ l) (2 ^ (l + 1))).filter (fun n => Changed g n)).card

theorem geom_two_le (L : ℕ) : ∑ l ∈ Finset.range L, (2 : ℝ) ^ l ≤ 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- **Changes in an interval from octave counts.** If every octave `l ∈ [l₀, l₁]` carries at
most `ε 2^l` adjacent changes, an interval `[a, b]` with `2^{l₀} ≤ a`, `b < 2^{l₁+1}` carries
at most `2 ε b`. -/
theorem changes_le_octaves (g : ℕ → Bool) {ε : ℝ} (hε : 0 ≤ ε) {l₀ l₁ a b : ℕ}
    (hoct : ∀ l, l₀ ≤ l → l ≤ l₁ → (octChanges g l : ℝ) ≤ ε * 2 ^ l)
    (ha : 2 ^ l₀ ≤ a) (hb : b < 2 ^ (l₁ + 1)) :
    (((Finset.Icc a b).filter (fun n => Changed g n)).card : ℝ) ≤ 2 * ε * b := by
  have h2l : 1 ≤ 2 ^ l₀ := Nat.one_le_two_pow
  by_cases hab : a ≤ b
  · have hb0 : b ≠ 0 := by omega
    set L := Nat.log 2 b with hLdef
    have hL1 : L < l₁ + 1 := Nat.log_lt_of_lt_pow hb0 hb
    have hsub : (Finset.Icc a b).filter (fun n => Changed g n) ⊆
        (Finset.Ico l₀ (L + 1)).biUnion
          (fun l => (Finset.Ico (2 ^ l) (2 ^ (l + 1))).filter (fun n => Changed g n)) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      rw [Finset.mem_biUnion]
      refine ⟨Nat.log 2 n, ?_, ?_⟩
      · rw [Finset.mem_Ico]
        exact ⟨Nat.le_log_of_pow_le (by norm_num) (ha.trans hn.1.1),
          Nat.lt_succ_of_le (Nat.log_mono_right hn.1.2)⟩
      · rw [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨Nat.pow_log_le_self 2 hn0, Nat.lt_pow_succ_log_self (by norm_num) n⟩, hn.2⟩
    have h2 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h3 : (((Finset.Icc a b).filter (fun n => Changed g n)).card : ℝ) ≤
        ∑ l ∈ Finset.Ico l₀ (L + 1), (octChanges g l : ℝ) := by
      unfold octChanges
      exact_mod_cast h2
    have h4 : ∑ l ∈ Finset.Ico l₀ (L + 1), (octChanges g l : ℝ) ≤
        ∑ l ∈ Finset.range (L + 1), ε * 2 ^ l := by
      calc _ ≤ ∑ l ∈ Finset.Ico l₀ (L + 1), ε * 2 ^ l :=
            Finset.sum_le_sum (fun l hl => by
              rw [Finset.mem_Ico] at hl
              exact hoct l hl.1 (by omega))
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (fun l hl => by
              rw [Finset.mem_Ico] at hl
              rw [Finset.mem_range]
              omega)
            (fun l _ _ => by positivity)
    have h5 : ∑ l ∈ Finset.range (L + 1), ε * 2 ^ l ≤ ε * 2 ^ (L + 1) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_two_le _) hε
    have h6 : (2 : ℝ) ^ (L + 1) ≤ 2 * b := by
      rw [pow_succ]
      have : (2 : ℝ) ^ L ≤ b := by exact_mod_cast Nat.pow_log_le_self 2 hb0
      linarith
    have h7 : ε * 2 ^ (L + 1) ≤ ε * (2 * b) := mul_le_mul_of_nonneg_left h6 hε
    linarith
  · rw [Finset.Icc_eq_empty hab, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- **One charged term** (Hart §4, "covering with full periods" plus the octave hypothesis).
For the site map `z ↦ f ⌊α z⌋ + o − s` (`α = 3^j u / 2^{t_i} ≤ 1`, `f ≤ 3`, `o ≤ 2E+1`,
`s ≤ E+1`) whose image range lies in the octaves `[l₀, l₁]`, and `P` bounded by `c` on every
window of length `⌊1/α⌋ + 1`: the parameters in `[lo, lo + L)` with `P` and a change at the site
number at most `2 ε (3 α (lo + L) + 2E + 1) c`. -/
theorem term_bound (g : ℕ → Bool) (P : ℕ → Prop) {α : ℝ} (hα : 0 < α)
    {f o s E : ℕ} (hf1 : 1 ≤ f) (hf3 : f ≤ 3) (ho : o ≤ 2 * E + 1) (hs : s ≤ E + 1)
    {ε c : ℝ} (hε : 0 ≤ ε) {l₀ l₁ lo L : ℕ}
    (hoct : ∀ l, l₀ ≤ l → l ≤ l₁ → (octChanges g l : ℝ) ≤ ε * 2 ^ l)
    (hlow : 2 ^ l₀ + E + 1 ≤ ⌊α * lo⌋₊)
    (hhigh : 3 * ⌊α * (lo + L : ℕ)⌋₊ + 2 * E + 1 < 2 ^ (l₁ + 1))
    (hP : ∀ lo', (((Finset.Ico lo' (lo' + (⌊1 / α⌋₊ + 1))).filter P).card : ℝ) ≤ c) :
    (((Finset.Ico lo (lo + L)).filter
        (fun z => P z ∧ Changed g (f * ⌊α * z⌋₊ + o - s))).card : ℝ) ≤
      2 * ε * (3 * α * (lo + L : ℕ) + 2 * E + 1) * c := by
  have hc : 0 ≤ c := le_trans (Nat.cast_nonneg _) (hP 0)
  generalize hP0 : 2 ^ l₀ = P0 at hlow
  generalize hP1 : 2 ^ (l₁ + 1) = P1 at hhigh
  set A := f * ⌊α * lo⌋₊ + o with hA
  set B := f * ⌊α * (lo + L : ℕ)⌋₊ + o with hB
  have h1 := card_charge_le P (fun m => Changed g (m - s)) hα hf1 o lo L hP
  have hAs : s ≤ A := by
    have : ⌊α * lo⌋₊ ≤ f * ⌊α * lo⌋₊ := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2 : ((Finset.Icc A B).filter (fun m => Changed g (m - s))).card ≤
      ((Finset.Icc (A - s) (B - s)).filter (fun n => Changed g n)).card := by
    apply Finset.card_le_card_of_injOn (fun m => m - s)
    · intro m hm
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨by omega, by omega⟩, hm.2⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at hm₁ hm₂
      simp only at heq
      omega
  have hlowA : P0 ≤ A - s := by
    have : ⌊α * lo⌋₊ ≤ f * ⌊α * lo⌋₊ := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hBlt : B - s < P1 := by
    have : f * ⌊α * (lo + L : ℕ)⌋₊ ≤ 3 * ⌊α * (lo + L : ℕ)⌋₊ := Nat.mul_le_mul_right _ hf3
    omega
  rw [← hP0] at hlowA
  rw [← hP1] at hBlt
  have h3 := changes_le_octaves g hε hoct hlowA hBlt
  have hBr : ((B - s : ℕ) : ℝ) ≤ 3 * α * (lo + L : ℕ) + 2 * E + 1 := by
    have e1 : B - s ≤ 3 * ⌊α * (lo + L : ℕ)⌋₊ + (2 * E + 1) := by
      have : f * ⌊α * (lo + L : ℕ)⌋₊ ≤ 3 * ⌊α * (lo + L : ℕ)⌋₊ := Nat.mul_le_mul_right _ hf3
      omega
    have e2 : ((⌊α * (lo + L : ℕ)⌋₊ : ℕ) : ℝ) ≤ α * (lo + L : ℕ) :=
      Nat.floor_le (by positivity)
    generalize ⌊α * ((lo + L : ℕ) : ℝ)⌋₊ = K at e1 e2
    have e3 : ((B - s : ℕ) : ℝ) ≤ ((3 * K + (2 * E + 1) : ℕ) : ℝ) := by
      exact_mod_cast e1
    push_cast at e3
    linarith
  have h4 : (((Finset.Icc A B).filter (fun m => Changed g (m - s))).card : ℝ) ≤
      2 * ε * (3 * α * (lo + L : ℕ) + 2 * E + 1) := by
    have : (((Finset.Icc A B).filter (fun m => Changed g (m - s))).card : ℝ) ≤
        (((Finset.Icc (A - s) (B - s)).filter (fun n => Changed g n)).card : ℝ) := by
      exact_mod_cast h2
    have h5 : 2 * ε * ((B - s : ℕ) : ℝ) ≤ 2 * ε * (3 * α * (lo + L : ℕ) + 2 * E + 1) :=
      mul_le_mul_of_nonneg_left hBr (by positivity)
    linarith
  calc _ ≤ _ := h1
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 hc

/-- Site types are `(f, o, s)` with `1 ≤ f ≤ 3`, `o ≤ 2E + 1`, `s ≤ E + 1`. -/
theorem siteTypes_bounds {E : ℕ} {τ : ℕ × ℕ × ℕ} (h : τ ∈ siteTypes E) :
    1 ≤ τ.1 ∧ τ.1 ≤ 3 ∧ τ.2.1 ≤ 2 * E + 1 ∧ τ.2.2 ≤ E + 1 := by
  unfold siteTypes at h
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton] at h
  rcases h with ⟨o, ho, rfl⟩ | rfl | rfl | rfl
  all_goals (dsimp only; omega)

/-- The failure weights: `q_0 = 1`, `q_{i+1} = λ^i (2 EV0Const) / M` (the bound of
`sample_fail_card` per unit length, for the tests before `i + 1`). -/
noncomputable def qfac (lam M : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => lam ^ i * (2 * EV0Const) / M

theorem EV0Const_nonneg : 0 ≤ EV0Const := by
  unfold EV0Const
  have := rhoConst_lt_one
  have : 0 ≤ 1 / (2 * (1 - rhoConst)) := div_nonneg zero_le_one (by linarith)
  positivity

theorem qfac_nonneg {lam M : ℝ} (hlam : 0 < lam) (hM : 0 < M) (i : ℕ) : 0 ≤ qfac lam M i := by
  cases i with
  | zero => simp [qfac]
  | succ i =>
    simp only [qfac]
    have := EV0Const_nonneg
    positivity

/-- **The earlier tests fail on a short window** (`sample_fail_card` for `i ≥ 1`, trivial for
`i = 0`): on a window of length `⌊1/α⌋ + 1` with `α ≤ 1` and, for `i = i' + 1`,
`2^{t_{i'}} ≤ 1/α` (Hart's `W ≥ 2^{t_{i−1}}`), at most `4 q_i / α` parameters fail the tests
before `i`. -/
theorem prevFail_window {u : ℤ} (huo : Odd u) {h₁ h₂ B : ℕ} (hh₁ : h₁ ≤ B) (hh₂ : h₂ ≤ B)
    (c₁ c₂ : ℤ) (hc₁ : |(c₁ : ℝ)| ≤ 2 ^ B) (hc₂ : |(c₂ : ℝ)| ≤ 2 ^ B)
    {C₀ T₀ : ℕ} {lam M : ℝ} (hC₀ : 1 ≤ C₀) (hρ : rhoConst ^ C₀ ≤ 1 / 2)
    (hT₀ : C₀ * (1 + B) ^ 2 ≤ T₀) (hlam : 0 < lam) (hθ : rhoConst ^ (31 * T₀) ≤ lam / 2)
    (hM1 : 1 ≤ M)
    (hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / lam) ^ 2 ≤ M)
    (i : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hW : ∀ i', i = i' + 1 → (2 : ℝ) ^ (32 ^ i' * T₀) ≤ 1 / α) (lo' : ℕ) :
    (((Finset.Ico lo' (lo' + (⌊1 / α⌋₊ + 1))).filter
      (fun z => PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M i z)).card : ℝ) ≤
      4 * qfac lam M i / α := by
  have hinv : 1 ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith
  have hfl : ((⌊1 / α⌋₊ : ℕ) : ℝ) + 1 ≤ 2 / α := by
    have := Nat.floor_le (show (0 : ℝ) ≤ 1 / α by positivity)
    have e : 2 / α = 1 / α + 1 / α := by ring
    linarith
  have hcardIco : (((Finset.Ico lo' (lo' + (⌊1 / α⌋₊ + 1))).card : ℕ) : ℝ) =
      ((⌊1 / α⌋₊ : ℕ) : ℝ) + 1 := by
    rw [Nat.card_Ico, Nat.add_sub_cancel_left]
    push_cast
    ring
  cases i with
  | zero =>
    have h1 : (((Finset.Ico lo' (lo' + (⌊1 / α⌋₊ + 1))).filter
        (fun z => PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M 0 z)).card : ℝ) ≤
        (((Finset.Ico lo' (lo' + (⌊1 / α⌋₊ + 1))).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    rw [hcardIco] at h1
    have e : 4 * qfac lam M 0 / α = 2 / α + 2 / α := by simp only [qfac]; ring
    have : 0 ≤ 2 / α := by positivity
    linarith
  | succ i' =>
    have hodd3 : ∀ h : ℕ, Odd (u * 3 ^ h) := fun h => huo.mul (Odd.pow (by decide))
    have hb₁ : |((h₁ : ℕ) : ℝ)| ≤ B := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hh₁
    have hb₂ : |((h₂ : ℕ) : ℝ)| ≤ B := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hh₂
    have hfilt : (Finset.Ico lo' (lo' + (⌊1 / α⌋₊ + 1))).filter
        (fun z => PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M (i' + 1) z) =
        (Finset.Ico lo' (lo' + (⌊1 / α⌋₊ + 1))).filter
        (fun z => SampleFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M i' z) :=
      Finset.filter_congr fun z _ => prevFail_succ_iff _ _ _ _ _ _ _ _ _ _
    rw [hfilt]
    have h1 := sample_fail_card (hodd3 h₁) (hodd3 h₂) c₁ c₂ (h₁ : ℝ) (h₂ : ℝ) hC₀ hρ hT₀ hb₁ hb₂
      hc₁ hc₂ hlam hθ hM1 hM i' (32 ^ i' * T₀) le_rfl lo' (⌊1 / α⌋₊ + 1)
    have hq : 0 ≤ lam ^ i' * (2 * EV0Const) / M := qfac_nonneg hlam (by linarith) (i' + 1)
    have h2W := hW i' rfl
    have hL : ((⌊1 / α⌋₊ + 1 : ℕ) : ℝ) + 2 * 2 ^ (32 ^ i' * T₀) ≤ 4 / α := by
      push_cast
      have e : 4 / α = 2 / α + 2 * (1 / α) := by ring
      linarith
    calc _ ≤ _ := h1
      _ ≤ 4 / α * (lam ^ i' * (2 * EV0Const) / M) := mul_le_mul_of_nonneg_right hL hq
      _ = 4 * qfac lam M (i' + 1) / α := by simp only [qfac]; ring

/-- **Hart §4 (14) on one leaf window: the summation over tests, grades and octaves**
(Part II §4, "Charging comparisons without conditioning on success"; Part III §7, pointwise).
Leaf arms `u 3^{h₁} z + c₁`, `u 3^{h₂} z + c₂` (`u = w^J` odd, `hₖ ≤ B`, `|cₖ| ≤ 2^B`), tests at
`t_i = 32^i T₀` with the constants of `sample_fail_card`, `M² ≤ E`, window `z ∈ [lo, lo + L)`
above the defects (`hbig`). Hypotheses on the grades `j` of the band at test `i`:
`3^j u ≤ 2^{t_i}` and, for `i ≥ 1`, `W = 2^{t_i}/(3^j u) ≥ 2^{t_{i−1}}` (`hW0`, `hW`); the sites
`v_j(lo) − (E+1) ≥ 2^{l₀}` and `3 v_j(lo + L) + 2E + 1 < 2^{l₁+1}` (`hlow`, `hhigh`: the sites lie
in the octaves `[l₀, l₁]`, Hart's (16) with `k/2 ≤ l ≤ k`); every octave `l ∈ [l₀, l₁]` carries at
most `ε 2^l` adjacent changes (`hoct`). Then the parameters whose arm labels differ number at most
the no-good-test term `(L + 2·2^{t_n}) λ^n (2 EV0Const)/M` plus
`Σ_{i ≤ n} #band_i · #siteTypes · 8 ε q_i (3 (lo + L) + (2E + 1) 2^{t_i})`. -/
theorem charge_window_bound {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) {u : ℤ}
    (hu : 0 < u) (huo : Odd u) {h₁ h₂ B : ℕ} (hh₁ : h₁ ≤ B) (hh₂ : h₂ ≤ B) (c₁ c₂ : ℤ)
    (hc₁ : |(c₁ : ℝ)| ≤ 2 ^ B) (hc₂ : |(c₂ : ℝ)| ≤ 2 ^ B)
    {C₀ T₀ E : ℕ} {lam M ε : ℝ} (hC₀ : 1 ≤ C₀) (hρ : rhoConst ^ C₀ ≤ 1 / 2)
    (hT₀ : C₀ * (1 + B) ^ 2 ≤ T₀) (hlam : 0 < lam) (hθ : rhoConst ^ (31 * T₀) ≤ lam / 2)
    (hM1 : 1 ≤ M)
    (hM : (2 * (2 * (1 / (2 * (1 - rhoConst))) + 2 * (2 * Real.exp (1 / 8))) / lam) ^ 2 ≤ M)
    (hME : M ^ 2 ≤ E) (hε : 0 ≤ ε) (n lo L l₀ l₁ : ℕ)
    (hbig : ∀ z ∈ Finset.Ico lo (lo + L), ∀ i ≤ n,
      (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤ u * 3 ^ h₁ * z + c₁ ∧
      (2 ^ (32 ^ i * T₀) * (D₀ + 2 * E + 3) : ℤ) ≤ u * 3 ^ h₂ * z + c₂)
    (hW0 : ∀ i ≤ n, ∀ j ∈ band B T₀ M i, (3 : ℝ) ^ j * u ≤ 2 ^ (32 ^ i * T₀))
    (hW : ∀ i < n, ∀ j ∈ band B T₀ M (i + 1),
      (3 : ℝ) ^ j * u * 2 ^ (32 ^ i * T₀) ≤ 2 ^ (32 ^ (i + 1) * T₀))
    (hoct : ∀ l, l₀ ≤ l → l ≤ l₁ → (octChanges g l : ℝ) ≤ ε * 2 ^ l)
    (hlow : ∀ i ≤ n, ∀ j ∈ band B T₀ M i,
      2 ^ l₀ + E + 1 ≤ vfl ((u : ℝ) * lo / 2 ^ (32 ^ i * T₀)) j)
    (hhigh : ∀ i ≤ n, ∀ j ∈ band B T₀ M i,
      3 * vfl ((u : ℝ) * (lo + L : ℕ) / 2 ^ (32 ^ i * T₀)) j + 2 * E + 1 < 2 ^ (l₁ + 1)) :
    (((Finset.Ico lo (lo + L)).filter
        (fun z : ℕ => g (u * 3 ^ h₁ * z + c₁).toNat ≠ g (u * 3 ^ h₂ * z + c₂).toNat)).card : ℝ) ≤
      ((L : ℝ) + 2 * 2 ^ (32 ^ n * T₀)) * (lam ^ n * (2 * EV0Const) / M) +
      ∑ i ∈ Finset.range (n + 1), ((band B T₀ M i).card : ℝ) * ((siteTypes E).card : ℝ) *
        (8 * ε * qfac lam M i * (3 * (lo + L : ℕ) + (2 * E + 1) * 2 ^ (32 ^ i * T₀))) := by
  have hT0pos : 0 < T₀ := by
    have : 1 ≤ (1 + B) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hcc := charge_card (M := M) hdef hu hh₁ hh₂ c₁ c₂ hT0pos hME n lo L hbig
  have hcc' := (Nat.cast_le (α := ℝ)).mpr hcc
  push_cast at hcc'
  refine hcc'.trans (add_le_add ?_ ?_)
  · have hodd3 : ∀ h : ℕ, Odd (u * 3 ^ h) := fun h => huo.mul (Odd.pow (by decide))
    have hb₁ : |((h₁ : ℕ) : ℝ)| ≤ B := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hh₁
    have hb₂ : |((h₂ : ℕ) : ℝ)| ≤ B := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hh₂
    exact sample_fail_card (hodd3 h₁) (hodd3 h₂) c₁ c₂ (h₁ : ℝ) (h₂ : ℝ) hC₀ hρ hT₀ hb₁ hb₂
      hc₁ hc₂ hlam hθ hM1 hM n (32 ^ n * T₀) le_rfl lo L
  · refine Finset.sum_le_sum fun i hi => ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    set t := 32 ^ i * T₀ with ht
    set K : ℝ := 8 * ε * qfac lam M i * (3 * (lo + L : ℕ) + (2 * E + 1) * 2 ^ t) with hK
    have hterm : ∀ j ∈ band B T₀ M i, ∀ τ ∈ siteTypes E,
        (((Finset.Ico lo (lo + L)).filter (fun z : ℕ =>
          PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M i z ∧
          Changed g (τ.1 * vfl ((u : ℝ) * z / 2 ^ t) j + τ.2.1 - τ.2.2))).card : ℝ) ≤ K := by
      intro j hj τ hτ
      obtain ⟨hf1, hf3, ho, hs⟩ := siteTypes_bounds hτ
      set α : ℝ := (3 : ℝ) ^ j * u / 2 ^ t with hαdef
      have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
      have h3j : (1 : ℝ) ≤ (3 : ℝ) ^ j * u := by
        have : (1 : ℝ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have h2t : (0 : ℝ) < 2 ^ t := by positivity
      have hα : 0 < α := by positivity
      have hα1 : α ≤ 1 := by rw [hαdef, div_le_one h2t]; exact hW0 i hin j hj
      have hinv : 1 / α = 2 ^ t / ((3 : ℝ) ^ j * u) := by rw [hαdef]; field_simp
      have hinv_le : 1 / α ≤ 2 ^ t := by
        rw [hinv, div_le_iff₀ (by linarith)]
        nlinarith
      have hfilt : (Finset.Ico lo (lo + L)).filter (fun z : ℕ =>
          PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M i z ∧
          Changed g (τ.1 * vfl ((u : ℝ) * z / 2 ^ t) j + τ.2.1 - τ.2.2)) =
          (Finset.Ico lo (lo + L)).filter (fun z : ℕ =>
          PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M i z ∧
          Changed g (τ.1 * ⌊α * z⌋₊ + τ.2.1 - τ.2.2)) := by
        apply Finset.filter_congr
        intro z _
        rw [vfl_eq_floor (u : ℝ) z t j]
      have hlow' : 2 ^ l₀ + E + 1 ≤ ⌊α * lo⌋₊ := by
        have := hlow i hin j hj
        rwa [vfl_eq_floor (u : ℝ) lo t j] at this
      have hhigh' : 3 * ⌊α * (lo + L : ℕ)⌋₊ + 2 * E + 1 < 2 ^ (l₁ + 1) := by
        have := hhigh i hin j hj
        rwa [vfl_eq_floor (u : ℝ) (lo + L) t j] at this
      have hWi : ∀ i', i = i' + 1 → (2 : ℝ) ^ (32 ^ i' * T₀) ≤ 1 / α := by
        intro i' hi'
        subst hi'
        have h1 := hW i' (by omega) j hj
        rw [hinv, le_div_iff₀ (by linarith)]
        linarith
      have hPw := prevFail_window huo hh₁ hh₂ c₁ c₂ hc₁ hc₂ hC₀ hρ hT₀ hlam hθ hM1 hM i hα hα1
        hWi
      rw [hfilt]
      have hb := term_bound g (fun z => PrevFail (u * 3 ^ h₁) c₁ (u * 3 ^ h₂) c₂ h₁ h₂ T₀ M i z)
        hα hf1 hf3 ho hs hε hoct hlow' hhigh' hPw
      refine hb.trans ?_
      have hq := qfac_nonneg (M := M) hlam (by linarith) i
      have e : 2 * ε * (3 * α * (lo + L : ℕ) + 2 * E + 1) * (4 * qfac lam M i / α) =
          8 * ε * qfac lam M i * (3 * (lo + L : ℕ) + (2 * E + 1) * (1 / α)) := by
        field_simp
        ring
      rw [e, hK]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (2 * (E : ℝ) + 1) * (1 / α) ≤ (2 * E + 1) * 2 ^ t :=
        mul_le_mul_of_nonneg_left hinv_le (by positivity)
      linarith
    calc _ ≤ ∑ j ∈ band B T₀ M i, ∑ τ ∈ siteTypes E, K :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun τ hτ => hterm j hj τ hτ
      _ = _ := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          ring

end CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum

#print axioms CollatzConjecture.AffineCriterion.HartTransfer.ChargeSum.charge_window_bound
