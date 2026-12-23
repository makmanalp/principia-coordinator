import Mathlib
import Collatz.Community.Ledger.TaoLemma710
import Collatz.Community.Ledger.TaoExitCount
import Collatz.Community.Ledger.TaoBlockEpisodes
import Collatz.Community.Ledger.TaoThetaBlocks
import Collatz.Community.Ledger.TaoFourierLink

/-! # Case 3 of Tao, Prop 7.8: few white visits and few block exits are rare

* `PE_ae`: path expectations only see histories of the right length with all steps `≥ 2`.
* `few_counts_big` (deterministic): after the crossing of the top edge of `Δ`, if at each renewal
  time `Tn J i` the walk is not in a block of size `≤ 2^{-2J(Tn J i)}`, it makes `≥ Rn` good visits
  or block exits (`count_windows`, `bb_depth`).
* `case3_counts`: hence `P(Ep < m ∧ Gc < g0) ≤ Σ_{i<Rn} b710(…)` for `m + g0 ≤ Rn`, by
  `lemma_7_10_core` at each renewal time. -/

namespace CollatzConjecture.TaoWalk
open Real Classical CollatzConjecture.TaoGeom

/-- `PE` only sees histories of the right length whose steps are all `≥ 2`. -/
lemma PE_ae : ∀ (k : ℕ) (F : List ℕ → ℝ) (h : List ℕ), (∀ b ∈ h, 2 ≤ b) →
    PE k F h = PE k (fun h' => if h'.length = k + h.length ∧ ∀ b ∈ h', 2 ≤ b then F h' else 0) h := by
  intro k
  induction k with
  | zero => intro F h hh; rw [PE_zero, PE_zero]; rw [if_pos ⟨by simp, hh⟩]
  | succ k ih =>
    intro F h hh
    rw [PE_succ, PE_succ]
    refine Ex_two (fun b hb => ?_)
    have hb' : ∀ c ∈ b :: h, 2 ≤ c := by
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc; exacts [hb, hh c hc]
    rw [ih F (b :: h) hb']
    congr 1; funext h'
    simp only [List.length_cons, show k + (h.length + 1) = k + 1 + h.length by omega]

lemma pS_succ_ge (h : List ℕ) (hh : ∀ b ∈ h, 2 ≤ b) {s : ℕ} (hs : s < h.length) :
    pS s h + 2 ≤ pS (s + 1) h := by
  unfold pS
  have e : h.drop (h.length - (s + 1)) = h[h.length - (s + 1)] :: h.drop (h.length - s) := by
    rw [List.drop_eq_getElem_cons (by omega)]; congr 2; omega
  rw [e, List.sum_cons]
  have := hh _ (List.getElem_mem (l := h) (n := h.length - (s + 1)) (by omega))
  omega

/-- White points from bad points (shifted coordinates of the walk weight). -/
def WB (Bad : ℤ → ℤ → Prop) (X Y : ℤ) : Prop := ¬ Bad (X - 1) (Y - 3)

lemma WB_shift (Bad : ℤ → ℤ → Prop) : (fun a c => WB Bad (a + 1) (c + 3)) = fun a c => ¬ Bad a c := by
  funext a c; simp [WB]

/-- Big blocks of size `≤ 2^{-S}` at a point. -/
def BigAt (Bad : ℤ → ℤ → Prop) (R S : ℕ) (x y : ℤ) : Prop :=
  ∃ j1 l1 : ℤ, ∃ u1 : ℝ, Blk Bad R j1 l1 u1 ∧ u1 ≤ (1 / 2) ^ S ∧ Tri j1 l1 u1 x y

/-- **Deterministic core of Case 3.** If, after the crossing in the window, the walk avoids the big
blocks at all renewal times, it makes at least `Rn` good visits or block exits. -/
theorem few_counts_big {Bad : ℤ → ℤ → Prop} {R : ℕ} {X1 : ℤ}
    (hall : ∀ a c, a ≤ X1 → Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
    (hR : 1 ≤ R) (x y lD : ℤ) (a W k : ℕ) (J : ℕ → ℕ) (hJ : ∀ p, 1 ≤ J p) (Rn : ℕ)
    (hk : a + W + 2 + Tn J Rn ≤ k) (hX : x + k ≤ X1) (h : List ℕ) (hlen : h.length = k)
    (hh : ∀ b ∈ h, 2 ≤ b)
    (hcnt : Ep (fun a c => ¬ Bad a c) (BB Bad R) x y h + Gc (WB Bad) x y h < Rn) :
    ∃ i < Rn, ¬ ∃ t, a ≤ t ∧ t ≤ a + W ∧ Cross lD y (t + 2) h ∧
      ¬ BigAt Bad R (2 * J (Tn J i)) (x + (t + 2 + Tn J i : ℕ)) (y + pS (t + 2 + Tn J i) h) := by
  by_contra hno
  push_neg at hno
  obtain ⟨t, ht1, ht2, hc, -⟩ := hno 0 (by omega)
  have hw : ∀ i < Rn, ¬ BigAt Bad R (2 * J (Tn J i)) (x + (t + 2 + Tn J i : ℕ))
      (y + pS (t + 2 + Tn J i) h) := by
    intro i hi
    obtain ⟨t', -, -, hc', hb'⟩ := hno i hi
    have := cross_unique hc' hc
    rwa [show t' = t by omega] at hb'
  set Y : ℕ → ℤ := fun s => if s ≤ k then y + pS s h else y + pS k h + 2 * ((s : ℤ) - k)
  have hYeq : ∀ s ≤ k, Y s = y + pS s h := fun s hs => by simp only [Y]; rw [if_pos hs]
  have hY : ∀ s, Y s + 2 ≤ Y (s + 1) := by
    intro s
    by_cases hs : s < k
    · rw [hYeq s hs.le, hYeq (s + 1) hs]
      have := pS_succ_ge h hh (show s < h.length by omega)
      push_cast; omega
    · simp only [Y]
      by_cases hs' : s = k
      · subst hs'; rw [if_pos le_rfl, if_neg (by omega)]; push_cast; omega
      · rw [if_neg (by omega), if_neg (by omega)]; push_cast; omega
  have hcw := count_windows (good := fun a c => ¬ Bad a c) (B := BB Bad R) (L := BL Bad R)
    (bb_in hall) (bb_cons hall hR) (bb_top hall hR) x Y hY (t + 2) J hJ Rn (by omega)
    (fun i hi hng => by
      have hle : t + 2 + Tn J i ≤ k := le_trans (by have := Tn_mono J (show i ≤ Rn by omega); omega) hk
      rw [hYeq _ hle] at hng ⊢
      have := bb_depth hall (S := 2 * J (Tn J i)) _ _ (by omega) (not_not.mp hng) (hw i hi) hR
      push_cast at this ⊢; exact this)
  -- the counted steps are good visits or block exits
  have hsub : ((Finset.range (t + 2 + Tn J Rn)).filter (fun s : ℕ => ¬ Bad (x + s) (Y s) ∨
      (¬ ¬ Bad (x + s) (Y s) ∧ ¬ BB Bad R (x + s) (Y s) (x + (s + 1 : ℕ)) (Y (s + 1))))) ⊆
      ((Finset.range h.length).filter (fun s : ℕ => WB Bad (x + s + 1) (y + pS s h + 3))) ∪
      ((Finset.range h.length).filter (fun s : ℕ => ¬ ¬ Bad (x + s) (y + pS s h) ∧
        ¬ BB Bad R (x + s) (y + pS s h) (x + (s + 1 : ℕ)) (y + pS (s + 1) h))) := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    have hsk : s + 1 ≤ k := by omega
    rw [hYeq s (by omega), hYeq (s + 1) hsk] at hs
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    rcases hs.2 with h1 | h1
    · left; exact ⟨by omega, by simpa [WB] using h1⟩
    · right; exact ⟨by omega, h1⟩
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le
    ((Finset.range h.length).filter (fun s : ℕ => WB Bad (x + s + 1) (y + pS s h + 3)))
    ((Finset.range h.length).filter (fun s : ℕ => ¬ ¬ Bad (x + s) (y + pS s h) ∧
        ¬ BB Bad R (x + s) (y + pS s h) (x + (s + 1 : ℕ)) (y + pS (s + 1) h)))
  have hE := Ep_eq_sum (fun a c => ¬ Bad a c) (BB Bad R) x y h
  rw [← Gc_eq_sum] at hc2
  have hE2 : ((Finset.range h.length).filter (fun s : ℕ => ¬ ¬ Bad (x + s) (y + pS s h) ∧
        ¬ BB Bad R (x + s) (y + pS s h) (x + (s + 1 : ℕ)) (y + pS (s + 1) h))).card =
      Ep (fun a c => ¬ Bad a c) (BB Bad R) x y h := by rw [hE]; congr 1; ext s; simp
  have hcw' : Rn ≤ ((Finset.range (t + 2 + Tn J Rn)).filter (fun s : ℕ => ¬ Bad (x + s) (Y s) ∨
      (¬ ¬ Bad (x + s) (Y s) ∧ ¬ BB Bad R (x + s) (Y s) (x + (s + 1 : ℕ)) (Y (s + 1))))).card :=
    hcw.trans (le_of_eq (by congr 1; ext s; simp))
  have := (hcw'.trans hc1).trans hc2
  rw [hE2] at this
  omega

/-- The failure bound of `lemma_7_10_core`. -/
noncomputable def b710 (s : ℤ) (a W p d H' q : ℕ) (δ z : ℝ) : ℝ :=
  ((1 + δ) ^ (-(s + 1 - ((4 * (a + 1) : ℕ) : ℤ))) * ((1 - δ ^ 2) ^ 2)⁻¹ ^ (a + 1) +
    (1 - δ) ^ (((4 * (a + W + 2) : ℕ) : ℤ) - s) * ((1 - δ ^ 2) ^ 2)⁻¹ ^ (a + W + 2)) +
  ((2 * d + 4) * (1 / 2) ^ d + z ^ (-(((H' + 1 : ℕ) : ℤ))) * (z ^ 2 / (2 - z) ^ 2) ^ p) +
  ((d + H') * ((W + (d + H')) / (q + 1) + 1) : ℕ) * (8 / sqrt (2 * a + 2))

/-- **Case 3, probabilistic core.** Started below the top edge of a block `Δ`, the walk rarely
makes few good visits and few block exits: by Lemma 7.10 at the renewal times `Tn J i`
(with depth threshold `2 J(Tn J i)`) and the deterministic `few_counts_big`. -/
theorem case3_counts {Bad : ℤ → ℤ → Prop} {R : ℕ} {X1 : ℤ}
    (hall : ∀ a c, a ≤ X1 → Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
    (hR : 1 ≤ R) {jD lD : ℤ} {uD : ℝ} (BD : Blk Bad R jD lD uD)
    (x y : ℤ) (hy : y ≤ lD) (a W k : ℕ) (J : ℕ → ℕ) (hJ : ∀ p, 1 ≤ J p) (Rn : ℕ)
    (hk : a + W + 2 + Tn J Rn ≤ k) (hX : x + k ≤ X1) (m g0 : ℕ) (hmg : m + g0 ≤ Rn)
    (d H' q : ℕ → ℕ) (hq : ∀ i < Rn, d i + H' i + 4 * q i ≤ 2 * J (Tn J i))
    (hc1 : ∀ i < Rn, jD + (d i + H' i : ℕ) ≤ x + a + 2 + Tn J i)
    (hc2 : ∀ i < Rn, (9 : ℝ) ^ (x + (a + W + 2 + Tn J i) - jD).toNat * uD ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2) :
    PE k (fun h => if Ep (fun a c => ¬ Bad a c) (BB Bad R) x y h < m ∧ Gc (WB Bad) x y h < g0
      then 1 else 0) [] ≤
      ∑ i ∈ Finset.range Rn, b710 (lD - y) a W (Tn J i) (d i) (H' i) (q i) δ z := by
  set E : ℕ → List ℕ → ℝ := fun i h => if ∃ t : ℕ, a ≤ t ∧ t ≤ a + W ∧ Cross lD y (t + 2) h ∧
      ¬ ∃ j1 l1 u1, Blk Bad R j1 l1 u1 ∧ u1 ≤ (1 / 2) ^ (2 * J (Tn J i)) ∧
        Tri j1 l1 u1 (x + (t + 2 + Tn J i : ℕ)) (y + pS (t + 2 + Tn J i) h) then 0 else 1
  have hE0 : ∀ i h, 0 ≤ E i h := fun i h => by simp only [E]; split_ifs <;> norm_num
  have hE1 : ∀ i h, |E i h| ≤ 1 := fun i h => by simp only [E]; split_ifs <;> simp
  have hSb : ∀ h, |∑ i ∈ Finset.range Rn, E i h| ≤ Rn := fun h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hE1 i h)).trans (by simp))
  rw [PE_ae k _ [] (by simp)]
  calc _ ≤ PE k (fun h => ∑ i ∈ Finset.range Rn, E i h) [] := by
        refine PE_mono (C := Rn + 1) (fun h => ?_) (fun h => (hSb h).trans (by linarith))
          (fun h => ?_) []
        · split_ifs <;> simp <;> positivity
        · have hs0 : 0 ≤ ∑ i ∈ Finset.range Rn, E i h := Finset.sum_nonneg (fun i _ => hE0 i h)
          split_ifs with hc hc'
          · obtain ⟨i, hi, hni⟩ := few_counts_big hall hR x y lD a W k J hJ Rn hk hX h
              (by simpa using hc.1) hc.2 (by omega)
            have hEi : E i h = 1 := by simp only [E]; rw [if_neg (fun hh => hni (by
              obtain ⟨t, h1, h2, h3, h4⟩ := hh; exact ⟨t, h1, h2, h3, h4⟩))]
            have := Finset.single_le_sum (fun j _ => hE0 j h) (Finset.mem_range.mpr hi)
            linarith
          · exact hs0
          · exact hs0
    _ = ∑ i ∈ Finset.range Rn, PE k (E i) [] := PE_sum _ hE1 k []
    _ ≤ _ := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hi := Finset.mem_range.mp hi
        exact lemma_7_10_core BD hR (hq i hi) x y hy (Tn J i) a W k
          (le_trans (by have := Tn_mono J (show i ≤ Rn by omega); omega) hk) (hc1 i hi) (hc2 i hi)
          hδ0 hδ1 hz1 hz2

end CollatzConjecture.TaoWalk


/-! # Case 3 of Tao, Prop 7.8, for the damped walk

For the walk damped (by `e^{-λ}` per white landing, `wt`) with white points
`WB Bad X Y = ¬ Bad (X-1) (Y-3)`, started at `(x, y)` below the top edge `l_Δ` of a block `Δ`:
`Q ≤ ρ^{g₀} + α^{-m} β^{g₀+1} + Σ_{i<Rn} b710(…)`, with `ρ = 1 - (1-e^{-λ})/4`
(`case3_damping`). This combines the episode/good-count bridge (`Qrec_episode_bound`, Tao's
Lemma 7.9) with the Lemma 7.10 bound at the renewal times (`case3_counts`). -/

namespace CollatzConjecture.TaoWalk
open Real Classical CollatzConjecture.TaoGeom

theorem case3_damping {Bad : ℤ → ℤ → Prop} {R : ℕ} {X1 : ℤ}
    (hall : ∀ a c, a ≤ X1 → Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
    (hR : 1 ≤ R) {jD lD : ℤ} {uD : ℝ} (BD : Blk Bad R jD lD uD)
    (x y : ℤ) (hy : y ≤ lD) (a W k : ℕ) (J : ℕ → ℕ) (hJ : ∀ p, 1 ≤ J p) (Rn : ℕ)
    (hk : a + W + 2 + Tn J Rn ≤ k) (hX : x + k ≤ X1) (m g0 : ℕ) (hmg : m + g0 ≤ Rn)
    (d H' q : ℕ → ℕ) (hq : ∀ i < Rn, d i + H' i + 4 * q i ≤ 2 * J (Tn J i))
    (hc1 : ∀ i < Rn, jD + (d i + H' i : ℕ) ≤ x + a + 2 + Tn J i)
    (hc2 : ∀ i < Rn, (9 : ℝ) ^ (x + (a + W + 2 + Tn J i) - jD).toNat * uD ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2)
    {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hαβ : α / β + α * ((R + 1) * (1 / 2) ^ R) ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Qrec (wt (WB Bad) lam) (fun _ _ => 1) k x y ≤ (1 - (1 - exp (-lam)) / 4) ^ g0 +
      (α⁻¹) ^ m * β ^ (g0 + 1) +
      ∑ i ∈ Finset.range Rn, b710 (lD - y) a W (Tn J i) (d i) (H' i) (q i) δ z := by
  have hw : ∀ a c : ℤ, WB Bad (a + 1) (c + 3) ↔ ¬ Bad a c := fun a c => by simp [WB]
  have h1 := Qrec_episode_bound (W := WB Bad) (B := BB Bad R) (L := BL Bad R) (R := R) (X1 := X1)
    x y
    (fun a c ha hb => bb_in hall a c ha (by rwa [hw] at hb))
    (fun a c a' c' ha hb hB => by
      obtain ⟨h1, h2, h3⟩ := bb_cons hall hR a c a' c' ha (by rwa [hw] at hb) hB
      exact ⟨by rwa [hw], h2, h3⟩)
    (fun a c a' c' ha hb hB => bb_top hall hR a c a' c' ha (by rwa [hw] at hb) hB)
    (fun a c b ha hb hB htop => by
      rw [hw]; exact bb_exit hall hR a c b ha (by rwa [hw] at hb) hB htop)
    hα hβ hαβ hlam m g0 k (by omega)
  have h2 := case3_counts hall hR BD x y hy a W k J hJ Rn hk hX m g0 hmg d H' q hq hc1 hc2
    hδ0 hδ1 hz1 hz2
  rw [WB_shift] at h1
  linarith

end CollatzConjecture.TaoWalk


/-! # Case 3 of Tao's Prop 7.8: the induction step

`Q_K = Qrec (wt W λ) 1 K` is split at a deterministic time `k` (the Markov property
`Qrec_horizon`): `Q_K(x,y) = Qrec_k[Q_{K-k}](x,y) ≤ sup Q_{K-k} · Q_k(x,y)`. Under the induction
hypothesis `j^A Q_j ≤ B_m` for `j < K`, this gives `K^A Q_K(x,y) ≤ B_m` as soon as
`(K/(K-k))^A · Q_k(x,y) ≤ 1` (Tao (7.53)–(7.54)); `tao_case3` feeds in the Case 3 bound
`case3_damping`. -/

namespace CollatzConjecture.TaoWalk
open Real Classical CollatzConjecture.TaoGeom

/-- **Markov property for `Qrec`** at a deterministic time. -/
theorem Qrec_horizon (w : ℤ → ℤ → ℕ → ℝ) (g : ℤ → ℤ → ℝ) (k2 : ℕ) :
    ∀ k1 x y, Qrec w g (k1 + k2) x y = Qrec w (Qrec w g k2) k1 x y := by
  intro k1
  induction k1 with
  | zero => intro x y; simp [Qrec]
  | succ k ih =>
    intro x y
    rw [show k + 1 + k2 = (k + k2) + 1 by omega]
    simp only [Qrec]
    congr 1; funext b; rw [ih]

/-- `Qrec` is linear in a constant terminal value. -/
theorem Qrec_const (w : ℤ → ℤ → ℕ → ℝ) (c : ℝ) :
    ∀ k x y, Qrec w (fun _ _ => c) k x y = c * Qrec w (fun _ _ => 1) k x y := by
  intro k
  induction k with
  | zero => intro x y; simp [Qrec]
  | succ k ih =>
    intro x y
    simp only [Qrec, Ex]
    rw [← tsum_mul_left]
    congr 1; funext b; rw [ih]; ring

/-- **The induction step from a deterministic-time bound.** -/
theorem induction_step_of_bound (W : ℤ → ℤ → Prop) {lam : ℝ} (hlam : 0 ≤ lam) {A : ℝ}
    (hA : 0 ≤ A) {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k < K) {Bm : ℝ} (hBm : 0 ≤ Bm)
    (hind : ∀ j < K, ∀ x y,
      ((max j 1 : ℕ) : ℝ) ^ A * Qrec (wt W lam) (fun _ _ => 1) j x y ≤ Bm)
    {x y : ℤ} {B3 : ℝ}
    (hB3 : Qrec (wt W lam) (fun _ _ => 1) k x y ≤ B3)
    (hfac : ((K : ℝ) / (K - k : ℕ)) ^ A * B3 ≤ 1) :
    (K : ℝ) ^ A * Qrec (wt W lam) (fun _ _ => 1) K x y ≤ Bm := by
  set w := wt W lam
  have hw0 := wt_nonneg W lam
  have hw1 := wt_le_one W hlam
  set m : ℕ := K - k with hm
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hmA : 0 < (m : ℝ) ^ A := rpow_pos_of_pos hm0 A
  set c : ℝ := Bm / (m : ℝ) ^ A
  have hc0 : 0 ≤ c := div_nonneg hBm hmA.le
  -- the terminal value is below `c`
  have hterm : ∀ x y, Qrec w (fun _ _ => 1) m x y ≤ c := fun x y => by
    have := hind m (by omega) x y
    rw [show max m 1 = m by omega] at this
    rw [le_div_iff₀ hmA]; linarith
  have hb := fun j x y => Qrec_bounds hw0 hw1 (fun _ _ => zero_le_one) (fun _ _ => le_rfl) j x y
  have hsplit : Qrec w (fun _ _ => 1) K x y ≤ c * Qrec w (fun _ _ => 1) k x y := by
    rw [show K = k + m by omega, Qrec_horizon, ← Qrec_const]
    exact Qrec_le hw0 hw1 (fun x y => (hb m x y).1) (fun x y => (hb m x y).2)
      (fun j x y => Qrec w (fun _ _ => c) j x y)
      (fun j x y => by rw [Qrec_const]; exact mul_nonneg hc0 (hb j x y).1)
      (fun j => ⟨c, fun x y => by rw [Qrec_const]; nlinarith [(hb j x y).1, (hb j x y).2]⟩)
      hterm (fun j x y => le_of_eq (by simp only [Qrec]; rfl)) k x y
  have hQ0 := (hb k x y).1
  have hB30 : 0 ≤ B3 := hQ0.trans hB3
  have hdiv : ((K : ℝ) / (m : ℝ)) ^ A = (K : ℝ) ^ A / (m : ℝ) ^ A :=
    div_rpow hK0.le hm0.le A
  have hKA : 0 ≤ (K : ℝ) ^ A := (rpow_pos_of_pos hK0 A).le
  calc (K : ℝ) ^ A * Qrec w (fun _ _ => 1) K x y
      ≤ (K : ℝ) ^ A * (c * B3) :=
        mul_le_mul_of_nonneg_left (hsplit.trans (mul_le_mul_of_nonneg_left hB3 hc0)) hKA
    _ = Bm * (((K : ℝ) / (m : ℝ)) ^ A * B3) := by rw [hdiv]; simp only [c]; ring
    _ ≤ Bm * 1 := mul_le_mul_of_nonneg_left hfac hBm
    _ = Bm := mul_one Bm

/-- **Tao's Prop 7.8, Case 3 (induction step).** Started at `(x, y)` below the top edge of a
block `Δ` (inside the strip where every bad point lies in a block), with the Lemma 7.10
parameters at the renewal times `Tn J i`: if the Case 3 bound
`B3 = ρ^{g₀} + α^{-m}β^{g₀+1} + Σ_{i<Rn} b710(…)` satisfies `(K/(K-k))^A · B3 ≤ 1`, the
induction hypothesis `j^A Q_j ≤ B_m` (`j < K`) propagates to `K^A Q_K(x, y) ≤ B_m`. -/
theorem tao_case3 {Bad : ℤ → ℤ → Prop} {R : ℕ} {X1 : ℤ}
    (hall : ∀ a c, a ≤ X1 → Bad a c → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad R j l u ∧ Tri j l u a c)
    (hR : 1 ≤ R) {jD lD : ℤ} {uD : ℝ} (BD : Blk Bad R jD lD uD)
    (x y : ℤ) (hy : y ≤ lD) (a W k : ℕ) (J : ℕ → ℕ) (hJ : ∀ p, 1 ≤ J p) (Rn : ℕ)
    (hk : a + W + 2 + Tn J Rn ≤ k) (hX : x + k ≤ X1) (m g0 : ℕ) (hmg : m + g0 ≤ Rn)
    (d H' q : ℕ → ℕ) (hq : ∀ i < Rn, d i + H' i + 4 * q i ≤ 2 * J (Tn J i))
    (hc1 : ∀ i < Rn, jD + (d i + H' i : ℕ) ≤ x + a + 2 + Tn J i)
    (hc2 : ∀ i < Rn, (9 : ℝ) ^ (x + (a + W + 2 + Tn J i) - jD).toNat * uD ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2)
    {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hαβ : α / β + α * ((R + 1) * (1 / 2) ^ R) ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) {A : ℝ} (hA : 0 ≤ A) {K : ℕ} (hkK : k < K)
    {Bm : ℝ} (hBm : 0 ≤ Bm)
    (hind : ∀ j < K, ∀ x y,
      ((max j 1 : ℕ) : ℝ) ^ A * Qrec (wt (WB Bad) lam) (fun _ _ => 1) j x y ≤ Bm)
    (hfac : ((K : ℝ) / (K - k : ℕ)) ^ A * ((1 - (1 - exp (-lam)) / 4) ^ g0 +
      (α⁻¹) ^ m * β ^ (g0 + 1) +
      ∑ i ∈ Finset.range Rn, b710 (lD - y) a W (Tn J i) (d i) (H' i) (q i) δ z) ≤ 1) :
    (K : ℝ) ^ A * Qrec (wt (WB Bad) lam) (fun _ _ => 1) K x y ≤ Bm :=
  induction_step_of_bound (WB Bad) hlam hA (by omega) hkK hBm hind
    (case3_damping hall hR BD x y hy a W k J hJ Rn hk hX m g0 hmg d H' q hq hc1 hc2 hδ0 hδ1
      hz1 hz2 hα hβ hαβ hlam) hfac

end CollatzConjecture.TaoWalk


/-! # Gaussian bound for Tao's crossing window (`b710`, first summand)

With `δ ≈ 2M/√s`, the moderate-deviation window bound of `cross_window` is `≤ 2 e^{1-4M²}`.
`window_gauss` is the general form: for `0 ≤ δ ≤ 1/2` and both margins `≥ N ≥ 0`,
the window term is `≤ 2 exp(-(δ - 2δ²) N + δ² (s+1))`. -/

namespace CollatzConjecture.TaoWalk
open Real

lemma inv_one_sub_le_exp {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : (1 - u)⁻¹ ≤ exp (2 * u) := by
  have hp : 0 < 1 - u := by linarith
  calc (1 - u)⁻¹ ≤ 1 + 2 * u := by
        rw [inv_le_iff_one_le_mul₀ hp]; nlinarith
    _ ≤ _ := by linarith [add_one_le_exp (2 * u)]

lemma inv_one_add_le_exp {δ : ℝ} (h0 : 0 ≤ δ) : (1 + δ)⁻¹ ≤ exp (-(δ - δ ^ 2)) := by
  have hp : 0 < 1 + δ := by linarith
  have e : (1 + δ)⁻¹ = 1 - δ / (1 + δ) := by field_simp; ring
  rw [e]
  refine (one_sub_le_exp_neg _).trans (exp_le_exp.mpr ?_)
  have : δ - δ ^ 2 ≤ δ / (1 + δ) := by
    rw [le_div_iff₀ hp]; nlinarith [pow_nonneg h0 3]
  linarith

lemma sq_inv_le_exp {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    ((1 - δ ^ 2) ^ 2)⁻¹ ≤ exp (4 * δ ^ 2) := by
  have h := inv_one_sub_le_exp (sq_nonneg δ) (by nlinarith)
  have hp : 0 ≤ (1 - δ ^ 2)⁻¹ := inv_nonneg.mpr (by nlinarith)
  rw [← inv_pow, show 4 * δ ^ 2 = 2 * δ ^ 2 + 2 * δ ^ 2 by ring, exp_add, sq]
  exact mul_le_mul h h hp (exp_pos _).le

lemma zpow_toNat {x : ℝ} {n : ℤ} (hn : 0 ≤ n) : x ^ n = x ^ n.toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg hn]

lemma pow_le_exp_mul {x c : ℝ} (hx : 0 ≤ x) (h : x ≤ exp c) (n : ℕ) :
    x ^ n ≤ exp (c * n) := by
  rw [mul_comm, exp_nat_mul]
  exact pow_le_pow_left₀ hx h n

theorem window_gauss (s : ℤ) (a W : ℕ) {δ N : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (hN : 0 ≤ N)
    (hn1 : N ≤ ((s + 1 - ((4 * (a + 1) : ℕ) : ℤ) : ℤ) : ℝ))
    (hn2 : N ≤ ((((4 * (a + W + 2) : ℕ) : ℤ) - s : ℤ) : ℝ)) :
    (1 + δ) ^ (-(s + 1 - ((4 * (a + 1) : ℕ) : ℤ))) * ((1 - δ ^ 2) ^ 2)⁻¹ ^ (a + 1) +
      (1 - δ) ^ (((4 * (a + W + 2) : ℕ) : ℤ) - s) * ((1 - δ ^ 2) ^ 2)⁻¹ ^ (a + W + 2) ≤
      2 * exp (-(δ - 2 * δ ^ 2) * N + δ ^ 2 * (s + 1)) := by
  set n1 : ℤ := s + 1 - ((4 * (a + 1) : ℕ) : ℤ) with hn1d
  set n2 : ℤ := ((4 * (a + W + 2) : ℕ) : ℤ) - s with hn2d
  have hn10 : 0 ≤ n1 := by exact_mod_cast hN.trans hn1
  have hn20 : 0 ≤ n2 := by exact_mod_cast hN.trans hn2
  have hc : 0 ≤ δ - 2 * δ ^ 2 := by nlinarith
  have hq0 : 0 ≤ ((1 - δ ^ 2) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hQ := sq_inv_le_exp h0 h1
  have e1 : ((n1.toNat : ℕ) : ℝ) = (n1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn10
  have e2 : ((n2.toNat : ℕ) : ℝ) = (n2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn20
  have ha1 : ((a + 1 : ℕ) : ℝ) * 4 = (s : ℝ) + 1 - n1 := by
    rw [hn1d]; push_cast; ring
  have ha2 : ((a + W + 2 : ℕ) : ℝ) * 4 = (s : ℝ) + n2 := by
    rw [hn2d]; push_cast; ring
  have t1 : (1 + δ) ^ (-n1) * ((1 - δ ^ 2) ^ 2)⁻¹ ^ (a + 1) ≤
      exp (-(δ - 2 * δ ^ 2) * N + δ ^ 2 * (s + 1)) := by
    rw [zpow_neg, ← inv_zpow, zpow_toNat hn10]
    have p1 := pow_le_exp_mul (inv_nonneg.mpr (by linarith)) (inv_one_add_le_exp h0) n1.toNat
    have p2 := pow_le_exp_mul hq0 hQ (a + 1)
    refine (mul_le_mul p1 p2 (pow_nonneg hq0 _) (exp_pos _).le).trans ?_
    rw [← exp_add, e1]
    apply exp_le_exp.mpr
    have : (4 * δ ^ 2) * ((a + 1 : ℕ) : ℝ) = δ ^ 2 * ((s : ℝ) + 1 - n1) := by
      rw [← ha1]; ring
    rw [this]; nlinarith [mul_le_mul_of_nonneg_left hn1 hc]
  have t2 : (1 - δ) ^ n2 * ((1 - δ ^ 2) ^ 2)⁻¹ ^ (a + W + 2) ≤
      exp (-(δ - 2 * δ ^ 2) * N + δ ^ 2 * (s + 1)) := by
    rw [zpow_toNat hn20]
    have p1 := pow_le_exp_mul (by linarith) (one_sub_le_exp_neg δ) n2.toNat
    have p2 := pow_le_exp_mul hq0 hQ (a + W + 2)
    refine (mul_le_mul p1 p2 (pow_nonneg hq0 _) (exp_pos _).le).trans ?_
    rw [← exp_add, e2]
    apply exp_le_exp.mpr
    have : (4 * δ ^ 2) * ((a + W + 2 : ℕ) : ℝ) = δ ^ 2 * ((s : ℝ) + n2) := by
      rw [← ha2]; ring
    rw [this]
    have hn2' : N ≤ (n2 : ℝ) := hn2
    nlinarith [mul_le_mul_of_nonneg_left hn2' hc, sq_nonneg δ]
  linarith

/-- The vertical tail at `z = 3/2`: `z^{-(H'+1)} (z²/(2-z)²)^p ≤ (2/3)^c` once `H'+1 ≥ 6p + c`. -/
theorem ztail_le (p c H' : ℕ) (hH : 6 * p + c ≤ H' + 1) :
    ((3 : ℝ) / 2) ^ (-(((H' + 1 : ℕ) : ℤ))) * (((3 : ℝ) / 2) ^ 2 / (2 - 3 / 2) ^ 2) ^ p ≤
      (2 / 3 : ℝ) ^ c := by
  rw [zpow_neg, zpow_natCast, show ((3 : ℝ) / 2) ^ 2 / (2 - 3 / 2) ^ 2 = 9 by norm_num]
  obtain ⟨e, he⟩ : ∃ e, H' + 1 = 6 * p + c + e := ⟨H' + 1 - (6 * p + c), by omega⟩
  rw [he, pow_add, pow_add, pow_mul]
  have h9 : (9 : ℝ) ≤ (3 / 2) ^ 6 := by norm_num
  have hpos : ∀ n : ℕ, (0 : ℝ) < (3 / 2) ^ n := fun n => by positivity
  have hpos6 : (0 : ℝ) < ((3 / 2) ^ 6) ^ p := by positivity
  have h1 : (1 : ℝ) ≤ (3 / 2) ^ e := one_le_pow₀ (by norm_num)
  have h9p : (9 : ℝ) ^ p ≤ ((3 / 2) ^ 6) ^ p := pow_le_pow_left₀ (by norm_num) h9 p
  rw [show (2 / 3 : ℝ) ^ c = ((3 / 2) ^ c)⁻¹ by rw [← inv_pow]; norm_num]
  rw [inv_mul_le_iff₀ (by positivity)]
  rw [show ((3 / 2 : ℝ) ^ c)⁻¹ = ((3 / 2 : ℝ) ^ c)⁻¹ * 1 by ring]
  calc (9 : ℝ) ^ p ≤ ((3 / 2) ^ 6) ^ p := h9p
    _ = ((3 / 2) ^ 6) ^ p * (3 / 2) ^ c * (3 / 2) ^ e * ((3 / 2 : ℝ) ^ c)⁻¹ * ((3 / 2) ^ e)⁻¹ := by
        field_simp
    _ ≤ ((3 / 2) ^ 6) ^ p * (3 / 2) ^ c * (3 / 2) ^ e * (((3 / 2 : ℝ) ^ c)⁻¹ * 1) := by
        rw [mul_assoc (((3 / 2) ^ 6) ^ p * (3 / 2) ^ c * (3 / 2) ^ e)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_one]
        exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h1)

/-- The overshoot term is eventually small. -/
theorem overshoot_small {η : ℝ} (hη : 0 < η) : ∃ d0 : ℕ, ∀ d ≥ d0, (2 * d + 4) * (1 / 2 : ℝ) ^ d ≤ η := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (by norm_num)
  have h2 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 : Filter.Tendsto (fun n : ℕ => (2 * n + 4) * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have := (h1.const_mul 2).add (h2.const_mul 4)
    simp only [mul_zero, add_zero, pow_one] at this
    refine this.congr (fun n => by ring)
  obtain ⟨d0, hd0⟩ := Filter.eventually_atTop.mp (h3.eventually (ge_mem_nhds hη))
  exact ⟨d0, hd0⟩

/-- **Each Lemma 7.10 term is explicitly small.** With `δ = 2M/r`, `z = 3/2`, a crossing window
of width `≈ 2Mr` around `s/4` (`r ≈ √s`), vertical slack `H' + 1 ≥ 6p + c` and separation
`q ≥ K₀ (d + H')`:
`b710 ≤ 2e^{1-4M²} + (2d+4)2^{-d} + (2/3)^c + 64M/K₀ + 64(d+H'+1)/r`. -/
theorem b710_le (s : ℤ) (a W p d H' q c K0 : ℕ) {M r : ℝ} (hM : 1 ≤ M) (hr : 32 * M ^ 3 ≤ r)
    (hs0 : 0 ≤ s) (hs : (s : ℝ) + 1 ≤ r ^ 2)
    (hn1 : 4 * M * r ≤ ((s + 1 - ((4 * (a + 1) : ℕ) : ℤ) : ℤ) : ℝ))
    (hn2 : 4 * M * r ≤ ((((4 * (a + W + 2) : ℕ) : ℤ) - s : ℤ) : ℝ))
    (hW : (W : ℝ) ≤ 2 * M * r + 1) (ha : r ^ 2 / 16 ≤ 2 * (a : ℝ) + 2)
    (hH : 6 * p + c ≤ H' + 1) (hK0 : 1 ≤ K0) (hq : K0 * (d + H') ≤ q) :
    b710 s a W p d H' q (2 * M / r) (3 / 2) ≤
      2 * exp (1 - 4 * M ^ 2) + (2 * d + 4) * (1 / 2) ^ d + (2 / 3) ^ c + 64 * M / K0 +
        64 * ((d + H' : ℕ) + 1) / r := by
  unfold b710
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hM3 : M ≤ M ^ 3 := by nlinarith
  have hr0 : 0 < r := by nlinarith
  have hrM : 32 * M ≤ r := by nlinarith
  set δ := 2 * M / r with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by rw [hδ, div_le_iff₀ hr0]; nlinarith
  -- window
  have hwin := window_gauss s a W hδ0 hδ1 (by positivity : (0 : ℝ) ≤ 4 * M * r) hn1 hn2
  have hexp : -(δ - 2 * δ ^ 2) * (4 * M * r) + δ ^ 2 * (s + 1) ≤ 1 - 4 * M ^ 2 := by
    have e1 : δ * (4 * M * r) = 8 * M ^ 2 := by rw [hδ]; field_simp; ring
    have e2 : δ ^ 2 * (4 * M * r) = 16 * M ^ 3 / r := by rw [hδ]; field_simp; ring
    have e3 : 16 * M ^ 3 / r ≤ 1 / 2 := by rw [div_le_iff₀ hr0]; linarith
    have e4 : δ ^ 2 * (s + 1) ≤ 4 * M ^ 2 := by
      rw [hδ, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg M]
    nlinarith
  have hwin' := hwin.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) zero_le_two)
  -- vertical tail
  have hz := ztail_le p c H' hH
  -- crossing
  set Dn : ℕ := d + H'
  have hsq : r / 4 ≤ sqrt (2 * (a : ℝ) + 2) := by
    rw [show r / 4 = sqrt ((r / 4) ^ 2) by rw [sqrt_sq (by positivity)]]
    exact sqrt_le_sqrt (by nlinarith)
  have hsqp : 0 < sqrt (2 * (a : ℝ) + 2) := sqrt_pos.mpr (by positivity)
  have h8 : 8 / sqrt (2 * (a : ℝ) + 2) ≤ 32 / r := by
    rw [div_le_div_iff₀ hsqp hr0]; nlinarith
  have hdiv : ((((W + Dn) / (q + 1) : ℕ)) : ℝ) ≤ ((W : ℝ) + Dn) / (q + 1) := by
    have := Nat.cast_div_le (m := W + Dn) (n := q + 1) (α := ℝ); push_cast at this; exact this
  have hq1 : (0 : ℝ) < q + 1 := by positivity
  have hDq : (Dn : ℝ) * K0 ≤ q := by exact_mod_cast (by nlinarith : Dn * K0 ≤ q)
  have hK0r : (1 : ℝ) ≤ K0 := by exact_mod_cast hK0
  have hDq1 : (Dn : ℝ) / (q + 1) ≤ 1 / K0 := by
    rw [div_le_div_iff₀ hq1 (by linarith)]; linarith
  have hDq2 : (Dn : ℝ) / (q + 1) ≤ 1 := hDq1.trans (by rw [div_le_one (by linarith)]; exact hK0r)
  have hcross : (((Dn * ((W + Dn) / (q + 1) + 1) : ℕ)) : ℝ) * (8 / sqrt (2 * a + 2)) ≤
      64 * M / K0 + 64 * ((Dn : ℝ) + 1) / r := by
    have hD0 : (0 : ℝ) ≤ Dn := Nat.cast_nonneg _
    have hA : (((Dn * ((W + Dn) / (q + 1) + 1) : ℕ)) : ℝ) ≤ (W : ℝ) / K0 + 2 * Dn := by
      push_cast
      calc (Dn : ℝ) * ((((W + Dn) / (q + 1) : ℕ) : ℝ) + 1)
          ≤ Dn * (((W : ℝ) + Dn) / (q + 1) + 1) := by gcongr
        _ = (W + Dn) * (Dn / (q + 1)) + Dn := by field_simp
        _ ≤ (W + Dn) * (1 / K0) + Dn := by gcongr
        _ ≤ (W : ℝ) / K0 + 2 * Dn := by
            have : (Dn : ℝ) * (1 / K0) ≤ Dn := by
              rw [mul_one_div]; exact div_le_self hD0 hK0r
            rw [add_mul]; rw [mul_one_div]; linarith
    have hB0 : (0 : ℝ) ≤ 8 / sqrt (2 * a + 2) := by positivity
    calc _ ≤ ((W : ℝ) / K0 + 2 * Dn) * (32 / r) :=
          mul_le_mul hA h8 hB0 (by positivity)
      _ ≤ ((2 * M * r + 1) / K0 + 2 * Dn) * (32 / r) := by gcongr
      _ = 64 * M / K0 + (32 / (K0 * r) + 64 * Dn / r) := by field_simp; ring
      _ ≤ 64 * M / K0 + 64 * ((Dn : ℝ) + 1) / r := by
          have : 32 / (K0 * r) ≤ 64 / r := by
            rw [div_le_div_iff₀ (by positivity) hr0]
            have := mul_le_mul_of_nonneg_right hK0r hr0.le
            linarith
          have e : 64 * ((Dn : ℝ) + 1) / r = 64 * Dn / r + 64 / r := by ring
          linarith
  linarith

/-- The Case 3 renewal parameters: depth threshold `J p = d + H(p) + 4 q(p)` with
`H(p) = 6p + c` and `q(p) = K₀ (d + H(p))`. -/
def Jc (d c K0 : ℕ) (p : ℕ) : ℕ := d + (6 * p + c) + 4 * (K0 * (d + (6 * p + c)))

/-- **The Lemma 7.10 sum is explicitly small.** With the renewal parameters `Jc`, the sum
over the `Rn` renewal times is at most
`Rn · (2e^{1-4M²} + (2d+4)2^{-d} + (2/3)^c + 64M/K₀ + 64(d + 6P + c + 1)/r)`,
`P = Tn (Jc d c K₀) Rn` the last renewal time. Every summand is small for `M, d, c, K₀` large and
then `r ≈ √s` large. -/
theorem case3_sum_le (s : ℤ) (a W d c K0 Rn : ℕ) {M r : ℝ} (hM : 1 ≤ M)
    (hr : 32 * M ^ 3 ≤ r) (hs0 : 0 ≤ s) (hs : (s : ℝ) + 1 ≤ r ^ 2)
    (hn1 : 4 * M * r ≤ ((s + 1 - ((4 * (a + 1) : ℕ) : ℤ) : ℤ) : ℝ))
    (hn2 : 4 * M * r ≤ ((((4 * (a + W + 2) : ℕ) : ℤ) - s : ℤ) : ℝ))
    (hW : (W : ℝ) ≤ 2 * M * r + 1) (ha : r ^ 2 / 16 ≤ 2 * (a : ℝ) + 2) (hK0 : 1 ≤ K0) :
    ∑ i ∈ Finset.range Rn, b710 s a W (Tn (Jc d c K0) i) d (6 * Tn (Jc d c K0) i + c)
        (K0 * (d + (6 * Tn (Jc d c K0) i + c))) (2 * M / r) (3 / 2) ≤
      Rn * (2 * exp (1 - 4 * M ^ 2) + (2 * d + 4) * (1 / 2) ^ d + (2 / 3) ^ c + 64 * M / K0 +
        64 * ((d + (6 * Tn (Jc d c K0) Rn + c) : ℕ) + 1) / r) := by
  have hr0 : 0 < r := by nlinarith [one_le_pow₀ (n := 3) hM]
  rw [show (Rn : ℝ) * _ = ∑ i ∈ Finset.range Rn, (2 * exp (1 - 4 * M ^ 2) +
      (2 * d + 4) * (1 / 2) ^ d + (2 / 3) ^ c + 64 * M / K0 +
        64 * ((d + (6 * Tn (Jc d c K0) Rn + c) : ℕ) + 1) / r) by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
  refine Finset.sum_le_sum (fun i hi => ?_)
  refine (b710_le s a W _ d _ _ c K0 hM hr hs0 hs hn1 hn2 hW ha (by omega) hK0 le_rfl).trans ?_
  have hT := Tn_mono (Jc d c K0) (show i ≤ Rn by have := Finset.mem_range.mp hi; omega)
  have : (((d + (6 * Tn (Jc d c K0) i + c) : ℕ) : ℝ)) ≤ ((d + (6 * Tn (Jc d c K0) Rn + c) : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  gcongr

/-- **The crossing window exists**: for `r²/8 + 4Mr + 4 ≤ s + 1` there are `a, W` meeting the
hypotheses of `case3_sum_le` (window start `≈ (s+1-4Mr)/4`, width `≈ 2Mr`). -/
theorem window_choice (s : ℤ) {M r : ℝ} (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hs : r ^ 2 / 8 + 4 * M * r + 4 ≤ (s : ℝ) + 1) :
    ∃ a W : ℕ, 4 * M * r ≤ ((s + 1 - ((4 * (a + 1) : ℕ) : ℤ) : ℤ) : ℝ) ∧
      4 * M * r ≤ ((((4 * (a + W + 2) : ℕ) : ℤ) - s : ℤ) : ℝ) ∧
      (W : ℝ) ≤ 2 * M * r + 1 ∧ r ^ 2 / 16 ≤ 2 * (a : ℝ) + 2 ∧
      (s : ℝ) + 1 - 4 * M * r < 4 * ((a : ℝ) + 2) ∧
      4 * ((a : ℝ) + W + 2) ≤ (s : ℝ) + 4 * M * r + 8 := by
  set u : ℝ := ((s : ℝ) + 1 - 4 * M * r) / 4
  have hu1 : 1 ≤ u := by simp only [u]; nlinarith
  set a1 := ⌊u⌋₊
  have ha1 : 1 ≤ a1 := Nat.le_floor (by simpa using hu1)
  have hfl : (a1 : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hfl2 : u < a1 + 1 := Nat.lt_floor_add_one u
  set v : ℝ := 2 * M * r + 3 / 4
  set w1 := ⌈v⌉₊
  have hw1 : v ≤ w1 := Nat.le_ceil v
  have hw2 : (w1 : ℝ) < v + 1 := Nat.ceil_lt_add_one (by positivity)
  have hw0 : 1 ≤ w1 := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [h] at hw1; simp at hw1; linarith [show 0 < v by positivity])
  have ca : ((a1 - 1 : ℕ) : ℝ) = a1 - 1 := by rw [Nat.cast_sub ha1]; simp
  have cw : ((w1 - 1 : ℕ) : ℝ) = w1 - 1 := by rw [Nat.cast_sub hw0]; simp
  refine ⟨a1 - 1, w1 - 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (((4 * (a1 - 1 + 1) : ℕ) : ℤ) : ℝ) = 4 * a1 := by
      rw [Nat.sub_add_cancel ha1]; push_cast; ring
    push_cast [this] at *; simp only [u] at hfl; linarith
  · have : (((4 * (a1 - 1 + (w1 - 1) + 2) : ℕ) : ℤ) : ℝ) = 4 * a1 + 4 * w1 := by
      rw [show a1 - 1 + (w1 - 1) + 2 = a1 + w1 by omega]; push_cast; ring
    rw [Int.cast_sub, this]; simp only [u] at hfl2; simp only [v] at hw1; linarith
  · have : ((w1 - 1 : ℕ) : ℝ) = w1 - 1 := by rw [Nat.cast_sub hw0]; simp
    rw [this]; simp only [v] at hw2; linarith
  · have : ((a1 - 1 : ℕ) : ℝ) = a1 - 1 := by rw [Nat.cast_sub ha1]; simp
    rw [this]; simp only [u] at hfl2; nlinarith
  · rw [ca]; simp only [u] at hfl2; linarith
  · rw [ca, cw]; simp only [u] at hfl; simp only [v] at hw2; linarith

end CollatzConjecture.TaoWalk


/-! # Tao's Proposition 7.8 for the paired walk

`tao_prop78`: for every `A ≥ 1`, `λ > 0` there is one constant `C` such that for every set `Bad`
in a strip `x < e` covered by collared triangles (`Blk Bad 5`), the walk damped by `e^{-λ}` at good
points satisfies `K^A Q_K(x,y) ≤ C`, `K = e - x`. For the Collatz phase the hypotheses are
`theta_blk`. This is the key estimate in Tao's "Almost all orbits of the Collatz map attain almost
bounded values", §7.

Differences from Tao: Case 3 is run at every depth `s ≥ s₀(A, λ)` (not `s > m/log² m`) and Case 2
at bounded depth; the walk is split at a deterministic column instead of the first passage time. -/

namespace CollatzConjecture.TaoWalk
open Real Classical CollatzConjecture.TaoGeom

/-- Cases 1 and 2 (`tao_case12`) for a general terminal value `0 ≤ g ≤ 1`. -/
theorem tao_case12_g {g : ℤ → ℤ → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) (hg1 : ∀ x y, g x y ≤ 1)
    (W : ℤ → ℤ → Prop) {lam : ℝ} (hlam : 0 ≤ lam) {A : ℝ} (hA : 1 ≤ A)
    {K : ℕ} (hK : 3 ≤ K) {Bm : ℝ} (hBm : 1 ≤ Bm)
    (hind : ∀ k < K, ∀ x y,
      ((max k 1 : ℕ) : ℝ) ^ A * Qrec (wt W lam) g k x y ≤ Bm)
    (hca : (1 - (1 - exp (-lam)) / 4) * exp (2 * A * log K / K) ≤ 1)
    {x y : ℤ}
    (hcase : W (x + 1) (y + 3) ∨ ∃ (T : ℤ → ℤ → Prop) (L : ℤ) (R : ℕ) (z : ℝ), T x y ∧
      (∀ x' y', T x' y' → y' ≤ L) ∧
      (∀ x' y' (b : ℕ), T x' y' → ¬ T (x' + 1) (y' + b) → y' + b ≤ L + R →
        W (x' + 1 + 1) (y' + b + 3)) ∧
      0 < z ∧ z ≤ 1 ∧ exp (2 * A * log K / K) * (z ^ 2 / (2 - z) ^ 2) ≤ 1 ∧
      exp (2 * A * log K / K) * Hpot z (L - y) ≤
        1 + (1 - exp (-lam)) / 4 * (1 - (R + 1) * (1 / 2) ^ R)) :
    (K : ℝ) ^ A * Qrec (wt W lam) g K x y ≤ Bm := by
  classical
  set a := exp (2 * A * log K / K) with ha_def
  set γ := (1 - exp (-lam)) / 4 with hγ_def
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hKA : 0 < (K : ℝ) ^ A := rpow_pos_of_pos hK0 A
  have hA0 : 0 ≤ A := by linarith
  have ha1 : 1 ≤ a := one_le_exp (by
    have : 0 ≤ log (K : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ K)); positivity)
  have ha0 : 0 < a := by linarith
  have hel : exp (-lam) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hγ0 : 0 ≤ γ := by rw [hγ_def]; linarith [exp_pos (-lam)]
  have hγ1 : γ ≤ 1 := by rw [hγ_def]; linarith [exp_pos (-lam)]
  have hc : 1 - (1 - exp (-lam)) / 4 = 1 - γ := by rw [hγ_def]
  rw [hc] at hca
  set Q := Qrec (wt W lam) g with hQ
  have hb := Qrec_bounds (wt_nonneg W lam) (wt_le_one W hlam) hg0
    hg1
  have hm1 : ∀ k : ℕ, 1 ≤ ((max k 1 : ℕ) : ℝ) ^ A := fun k =>
    one_le_rpow (by exact_mod_cast (by omega : 1 ≤ max k 1)) hA0
  set Bf : ℕ → ℝ := fun k => Bm / ((max k 1 : ℕ) : ℝ) ^ A with hBf
  have hBf0 : ∀ k, 0 ≤ Bf k := fun k => div_nonneg (by linarith) (by linarith [hm1 k])
  have hBfm : ∀ k, Bf k ≤ Bm := fun k => div_le_self (by linarith) (hm1 k)
  have hQB : ∀ k < K, ∀ x y, Q k x y ≤ Bf k := fun k hk x y => by
    rw [hBf]; dsimp only
    rw [le_div_iff₀ (by linarith [hm1 k]), mul_comm]; exact hind k hk x y
  -- ratio bounds: K^A Bf (K - j) ≤ Bm a^j, phrased for `m = max (K-j) 1`
  have rb := fun j => ratio_bound hA0 hK j
  -- key estimate: `K^A Bf k ≤ Bm a^(K-k)` and `K^A Bf (k-1) ≤ Bm a^(K+1-k)`
  have kB : ∀ k j : ℕ, max (K - j) 1 = max k 1 → (K : ℝ) ^ A * Bf k ≤ Bm * a ^ j := by
    intro k j hkj
    have := rb j; rw [hkj] at this
    rw [hBf]; dsimp only
    rw [mul_div_assoc', div_le_iff₀ (by linarith [hm1 k])]
    nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ Bm)]
  rcases hcase with hW | ⟨T, L, R, z, hT, hTL, hTex, hz0, hz1, haz, hdepth⟩
  · -- Case 1
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have h1 := case_white W hlam (g := g) hg0
      hg1 hW (B := Bf K') (fun x' y' => hQB K' (by omega) x' y')
    rw [hc] at h1
    have h2 := kB K' 1 (by omega)
    rw [pow_one] at h2
    calc _ ≤ ((K' + 1 : ℕ) : ℝ) ^ A * ((1 - γ) * Bf K') :=
          mul_le_mul_of_nonneg_left h1 hKA.le
      _ = (1 - γ) * (((K' + 1 : ℕ) : ℝ) ^ A * Bf K') := by ring
      _ ≤ (1 - γ) * (Bm * a) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Bm * ((1 - γ) * a) := by ring
      _ ≤ Bm * 1 := mul_le_mul_of_nonneg_left hca (by linarith)
      _ = Bm := mul_one _
  · -- Case 2
    let stop : ℤ → ℤ → Prop := fun x y => ¬ T x y
    have hL : ∀ x y, ¬ stop x y → y ≤ L := fun x y h => hTL x y (not_not.mp h)
    let F : ℕ → ℤ → ℤ → ℝ := fun k x' y' =>
      if k < K then (if W (x' + 1) (y' + 3) ∧ 1 ≤ k then (1 - γ) * Bf (k - 1) else Bf k) else 1
    have hF0' : ∀ k x' y', 0 ≤ F k x' y' := fun k x' y' => by
      dsimp only [F]; split_ifs
      · exact mul_nonneg (by linarith) (hBf0 _)
      · exact hBf0 _
      · exact zero_le_one
    have hF1 : ∀ k x' y', F k x' y' ≤ Bm := fun k x' y' => by
      dsimp only [F]; split_ifs
      · nlinarith [hBfm (k - 1), hBf0 (k - 1)]
      · exact hBfm _
      · exact hBm
    have hFQ : ∀ k x' y', Q k x' y' ≤ F k x' y' := fun k x' y' => by
      dsimp only [F]; split_ifs with hk hw
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have := case_white W hlam (g := g) hg0
          hg1 hw.1 (B := Bf k') (fun x'' y'' => hQB k' (by omega) x'' y'')
        rw [hc] at this; simpa using this
      · exact hQB k hk x' y'
      · exact (hb k x' y').2
    have step1 : Q K x y ≤ Srec stop F K x y :=
      Qrec_le_Srec stop (wt_nonneg W lam) (wt_le_one W hlam) hg0
        hg1 hF1 hFQ K x y
    set β := Bm / (K : ℝ) ^ A with hβ
    have hβ0 : 0 ≤ β := div_nonneg (by linarith) hKA.le
    have hKβ : (K : ℝ) ^ A * β = Bm := by rw [hβ]; field_simp
    -- bounds on F in units of β
    have apow : ∀ k ≤ K + 1, a ^ (K + 1) * (a ^ k)⁻¹ = a ^ (K + 1 - k) := fun k hk => by
      rw [pow_sub₀ _ ha0.ne' hk]
    have big : Bm ≤ β * (a ^ (K + 1) - γ) := by
      have := pow_big hA hK hγ1
      rw [hβ, div_mul_eq_mul_div, le_div_iff₀ hKA]; nlinarith
    have Fgen : ∀ k < K, ∀ x' y', F k x' y' ≤ β * a ^ (K + 1 - k) := fun k hk x' y' => by
      have e : β * a ^ (K + 1 - k) = Bm * a ^ (K + 1 - k) / (K : ℝ) ^ A := by
        rw [hβ]; ring
      rw [e, le_div_iff₀ hKA]
      dsimp only [F]; rw [if_pos hk]; split_ifs with hw
      · have := kB (k - 1) (K + 1 - k) (by omega)
        nlinarith [mul_le_mul_of_nonneg_left (hBf0 (k - 1)) hKA.le]
      · have := kB k (K - k) (by omega)
        have : a ^ (K - k) ≤ a ^ (K + 1 - k) := pow_le_pow_right₀ ha1 (by omega)
        nlinarith [hBf0 k]
    have Fwhite : ∀ k < K, ∀ x' y', W (x' + 1) (y' + 3) →
        F k x' y' ≤ β * (a ^ (K + 1 - k) - γ) := fun k hk x' y' hw => by
      dsimp only [F]; rw [if_pos hk]
      by_cases hk1 : 1 ≤ k
      · rw [if_pos ⟨hw, hk1⟩]
        have e : β * (a ^ (K + 1 - k) - γ) = (Bm * a ^ (K + 1 - k) - Bm * γ) / (K : ℝ) ^ A := by
          rw [hβ]; ring
        rw [e, le_div_iff₀ hKA]
        have := kB (k - 1) (K + 1 - k) (by omega)
        have hap : 1 ≤ a ^ (K + 1 - k) := one_le_pow₀ ha1
        nlinarith [mul_le_mul_of_nonneg_left hap (mul_nonneg (by linarith : (0:ℝ) ≤ Bm) hγ0)]
      · rw [if_neg (fun h => hk1 h.2)]
        have : k = 0 := by omega
        subst this
        simp only [Nat.sub_zero]
        have e : Bf 0 = Bm := by rw [hBf]; simp
        rw [e]; exact big
    have hFC : ∀ k x' y', |F k x' y'| ≤ Bm := fun k x' y' => by
      rw [abs_of_nonneg (hF0' k x' y')]; exact hF1 k x' y'
    have main := stopped_gain stop hL R hz0 hz1 ha1 haz K hβ0 hγ0 hFC
      (fun x' y' _ => by
        have : F 0 x' y' = Bf 0 := by
          dsimp only [F]; rw [if_pos (by omega), if_neg (by omega)]
        have e : Bf 0 = Bm := by rw [hBf]; simp
        rw [this, e]
        have : 0 ≤ γ * (if L + (R : ℤ) < y' then (1:ℝ) else 0) := by
          split_ifs <;> simp [hγ0]
        nlinarith)
      (fun k hk x' y' b hun hst => by
        rw [apow k (by omega)]
        by_cases hy : L + (R : ℤ) < y' + b
        · rw [if_pos hy, mul_one, sub_add_cancel]; exact Fgen k hk _ _
        · rw [if_neg hy, mul_zero, add_zero]
          exact Fwhite k hk _ _ (hTex x' y' b (not_not.mp hun) hst (by omega)))
      x y (not_not.mpr hT)
    have fin : Q K x y ≤ β := by
      refine step1.trans (main.trans ?_)
      have : γ * ((R + 1) * (1 / 2) ^ R) = γ - γ * (1 - (R + 1) * (1 / 2) ^ R) := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hdepth hβ0]
    calc _ ≤ (K : ℝ) ^ A * β := mul_le_mul_of_nonneg_left fin hKA.le
      _ = Bm := hKβ

/-- `induction_step_of_bound` for a general terminal value `0 ≤ g ≤ 1`. -/
theorem induction_step_g {g : ℤ → ℤ → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) (hg1 : ∀ x y, g x y ≤ 1)
    (W : ℤ → ℤ → Prop) {lam : ℝ} (hlam : 0 ≤ lam) {A : ℝ}
    (hA : 0 ≤ A) {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k < K) {Bm : ℝ} (hBm : 0 ≤ Bm)
    (hind : ∀ j < K, ∀ x y,
      ((max j 1 : ℕ) : ℝ) ^ A * Qrec (wt W lam) g j x y ≤ Bm)
    {x y : ℤ} {B3 : ℝ}
    (hB3 : Qrec (wt W lam) (fun _ _ => 1) k x y ≤ B3)
    (hfac : ((K : ℝ) / (K - k : ℕ)) ^ A * B3 ≤ 1) :
    (K : ℝ) ^ A * Qrec (wt W lam) g K x y ≤ Bm := by
  set w := wt W lam
  have hw0 := wt_nonneg W lam
  have hw1 := wt_le_one W hlam
  set m : ℕ := K - k with hm
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hmA : 0 < (m : ℝ) ^ A := rpow_pos_of_pos hm0 A
  set c : ℝ := Bm / (m : ℝ) ^ A
  have hc0 : 0 ≤ c := div_nonneg hBm hmA.le
  -- the terminal value is below `c`
  have hterm : ∀ x y, Qrec w g m x y ≤ c := fun x y => by
    have := hind m (by omega) x y
    rw [show max m 1 = m by omega] at this
    rw [le_div_iff₀ hmA]; linarith
  have hb := fun j x y => Qrec_bounds hw0 hw1 (fun _ _ => zero_le_one) (fun _ _ => le_rfl) j x y
  have hbg := fun j x y => Qrec_bounds hw0 hw1 hg0 hg1 j x y
  have hsplit : Qrec w g K x y ≤ c * Qrec w (fun _ _ => 1) k x y := by
    rw [show K = k + m by omega, Qrec_horizon, ← Qrec_const]
    exact Qrec_le hw0 hw1 (fun x y => (hbg m x y).1) (fun x y => (hbg m x y).2)
      (fun j x y => Qrec w (fun _ _ => c) j x y)
      (fun j x y => by rw [Qrec_const]; exact mul_nonneg hc0 (hb j x y).1)
      (fun j => ⟨c, fun x y => by rw [Qrec_const]; nlinarith [(hb j x y).1, (hb j x y).2]⟩)
      hterm (fun j x y => le_of_eq (by simp only [Qrec]; rfl)) k x y
  have hQ0 := (hb k x y).1
  have hB30 : 0 ≤ B3 := hQ0.trans hB3
  have hdiv : ((K : ℝ) / (m : ℝ)) ^ A = (K : ℝ) ^ A / (m : ℝ) ^ A :=
    div_rpow hK0.le hm0.le A
  have hKA : 0 ≤ (K : ℝ) ^ A := (rpow_pos_of_pos hK0 A).le
  calc (K : ℝ) ^ A * Qrec w g K x y
      ≤ (K : ℝ) ^ A * (c * B3) :=
        mul_le_mul_of_nonneg_left (hsplit.trans (mul_le_mul_of_nonneg_left hB3 hc0)) hKA
    _ = Bm * (((K : ℝ) / (m : ℝ)) ^ A * B3) := by rw [hdiv]; simp only [c]; ring
    _ ≤ Bm * 1 := mul_le_mul_of_nonneg_left hfac hBm
    _ = Bm := mul_one Bm


/-- Arithmetic of the window at scale `r`. -/
lemma window_arith {M r P D s : ℝ} (hM : 1 ≤ M) (hP : 0 ≤ P) (hD : 0 ≤ D) (hr2 : r ^ 2 = s + 1)
    (hr : 1000 * M + 100 * P + 100 * D ≤ r) :
    r ^ 2 / 8 + 4 * M * r + 4 ≤ s + 1 ∧ 15 * (s + 4 * M * r + 8 + 4 * P) ≤ 16 * s ∧
      4 * D ≤ s + 1 - 4 * M * r := by
  have h1 : 1000 ≤ r := by linarith
  have h2 : (1000 * M + 100 * P + 100 * D) * r ≤ r ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hr (by linarith)
  have h3 : r ≤ M * r := le_mul_of_one_le_left (by linarith) hM
  have h4 : P ≤ P * r := le_mul_of_one_le_right hP (by linarith)
  have h5 : D ≤ D * r := le_mul_of_one_le_right hD (by linarith)
  have e : (1000 * M + 100 * P + 100 * D) * r = 1000 * (M * r) + 100 * (P * r) + 100 * (D * r) := by
    ring
  have e2 : 4 * M * r = 4 * (M * r) := by ring
  rw [e] at h2; rw [e2]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 1000000 in
/-- **Case 3 parameters exist.** For every `A ≥ 0`, `λ > 0` there are constants such that at every
depth `s ≥ s₀` the Case 3 bound is at most `8^{-A}`, with a horizon `k ≤ 4s/15`. -/
theorem case3_params {A lam : ℝ} (hA : 0 ≤ A) (hlam : 0 < lam) :
    ∃ g0 m d c K0 s0 : ℕ, 1 ≤ d ∧ ∀ s : ℤ, (s0 : ℤ) ≤ s → ∃ (a W : ℕ) (δ : ℝ),
      15 * ((a + W + 2 + Tn (Jc d c K0) (m + g0) : ℕ) : ℤ) ≤ 4 * s ∧
      d + 6 * Tn (Jc d c K0) (m + g0) + c ≤ a + 2 ∧ 0 ≤ δ ∧ δ < 1 ∧
      (8 : ℝ) ^ A * ((1 - (1 - exp (-lam)) / 4) ^ g0 + ((2 : ℝ)⁻¹) ^ m * 4 ^ (g0 + 1) +
        ∑ i ∈ Finset.range (m + g0), b710 s a W (Tn (Jc d c K0) i) d
          (6 * Tn (Jc d c K0) i + c) (K0 * (d + (6 * Tn (Jc d c K0) i + c))) δ (3 / 2)) ≤ 1 := by
  have h8 : (0 : ℝ) < 8 ^ A := rpow_pos_of_pos (by norm_num) A
  set η : ℝ := ((8 : ℝ) ^ A)⁻¹ / 3 with hη
  have hη0 : 0 < η := by positivity
  have he1 : exp (-lam) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by linarith)
  have he0 := exp_pos (-lam)
  obtain ⟨g0, hg0⟩ := exists_pow_lt_of_lt_one hη0
    (show 1 - (1 - exp (-lam)) / 4 < 1 by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < η / 4 ^ (g0 + 1) by positivity)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have hm' : ((2 : ℝ)⁻¹) ^ m * 4 ^ (g0 + 1) ≤ η := by
    rw [lt_div_iff₀ (by positivity)] at hm; exact hm.le
  set Rn := m + g0
  set θ : ℝ := η / (5 * (Rn + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  -- M
  obtain ⟨M0, hM0⟩ := exists_nat_gt (2 / θ)
  set M : ℝ := M0 + 1 with hMd
  have hM : 1 ≤ M := by rw [hMd]; have := Nat.cast_nonneg (α := ℝ) M0; linarith
  have hMexp : 2 * exp (1 - 4 * M ^ 2) ≤ θ := by
    have h1 : exp (1 - 4 * M ^ 2) ≤ exp (-M) := exp_le_exp.mpr (by nlinarith)
    have h2 : exp (-M) ≤ M⁻¹ := by
      rw [exp_neg]; exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp M])
    have h3 : 2 * M⁻¹ ≤ θ := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      rw [div_lt_iff₀ hθ0] at hM0; rw [hMd]; nlinarith
    linarith
  obtain ⟨d0, hd0⟩ := overshoot_small hθ0
  set d := d0 + 1
  have hd := hd0 d (by omega)
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one hθ0 (show (2 / 3 : ℝ) < 1 by norm_num)
  obtain ⟨K1, hK1⟩ := exists_nat_gt (64 * M / θ)
  set K0 := K1 + 1
  have hK0 : 64 * M / K0 ≤ θ := by
    have : (0 : ℝ) < K0 := by positivity
    rw [div_le_iff₀ this]; rw [div_lt_iff₀ hθ0] at hK1
    have e : (K0 : ℝ) = K1 + 1 := by simp [K0]
    rw [e]; nlinarith
  set P := Tn (Jc d c K0) Rn with hP
  set Dd : ℕ := d + (6 * P + c) with hDd
  set r0 : ℝ := 32 * M ^ 3 + 64 * (Dd + 1) / θ + 1000 * M + 100 * P + 100 * Dd with hr0
  have hM3 : 0 < M ^ 3 := by positivity
  have hx1 : 0 ≤ 64 * ((Dd : ℝ) + 1) / θ := by positivity
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ Dd := Nat.cast_nonneg _
  refine ⟨g0, m, d, c, K0, ⌈r0 ^ 2⌉₊, by omega, fun s hs => ?_⟩
  have hsr : r0 ^ 2 ≤ (s : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hs)
  have hr00 : 0 ≤ r0 := by rw [hr0]; positivity
  have hs0R : (0 : ℝ) ≤ s := (sq_nonneg r0).trans hsr
  have hs0 : 0 ≤ s := by exact_mod_cast hs0R
  obtain ⟨r, hrr, hr2⟩ : ∃ r : ℝ, r0 ≤ r ∧ r ^ 2 = s + 1 :=
    ⟨sqrt ((s : ℝ) + 1), le_sqrt_of_sq_le (by linarith), sq_sqrt (by linarith)⟩
  have hrpos : 0 < r := by rw [hr0] at hrr; linarith
  have hr1 : 32 * M ^ 3 ≤ r := by rw [hr0] at hrr; linarith
  have hr1' : 64 * ((Dd : ℝ) + 1) / θ ≤ r := by rw [hr0] at hrr; linarith
  have hr3 : 1000 * M + 100 * P + 100 * Dd ≤ r := by rw [hr0] at hrr; linarith
  obtain ⟨w1, w2, w3⟩ := window_arith hM hP0 hD0 hr2 hr3
  obtain ⟨a, W, h1, h2, h3, h4, h5, h6⟩ := window_choice s (M := M) (r := r) (by linarith)
    hrpos.le w1
  have hsum := case3_sum_le s a W d c K0 Rn hM hr1 hs0 hr2.ge h1 h2 h3 h4 (by omega)
  have hδ1 : 2 * M / r < 1 := by rw [div_lt_one hrpos]; linarith [hr3]
  refine ⟨a, W, 2 * M / r, ?_, ?_, by positivity, hδ1, ?_⟩
  · have : (15 : ℝ) * ((a + W + 2 + P : ℕ) : ℝ) ≤ 4 * s := by push_cast; linarith
    exact_mod_cast this
  · have : ((d + 6 * P + c : ℕ) : ℝ) ≤ ((a + 2 : ℕ) : ℝ) := by
      have e : ((d + 6 * P + c : ℕ) : ℝ) = Dd := by rw [hDd, add_assoc]
      rw [e]; push_cast; linarith
    exact_mod_cast this
  · have hlast : 64 * ((Dd : ℝ) + 1) / r ≤ θ := by
      rw [div_le_iff₀ hrpos]; rw [div_le_iff₀ hθ0] at hr1'; linarith
    have hS : (Rn : ℝ) * (2 * exp (1 - 4 * M ^ 2) + (2 * d + 4) * (1 / 2) ^ d + (2 / 3) ^ c +
        64 * M / K0 + 64 * ((Dd : ℝ) + 1) / r) ≤ η := by
      calc _ ≤ (Rn : ℝ) * (5 * θ) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _); linarith [hc.le]
        _ ≤ ((Rn : ℝ) + 1) * (5 * θ) := by nlinarith
        _ = η := by rw [hθ]; field_simp
    have h3η : (8 : ℝ) ^ A * (3 * η) = 1 := by rw [hη]; field_simp
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h8.le) h3η.le
    have := hsum.trans hS
    linarith [hg0.le]

/-- **Case 2 parameters exist.** For depths `≤ s₀` a tilt `z < 1` and `K₁` such that the
hypotheses of Cases 1 and 2 hold for all `K ≥ K₁`. -/
theorem case12_params {A lam : ℝ} (hlam : 0 < lam) (s0 : ℕ) :
    ∃ (z : ℝ) (K1 : ℕ), 3 ≤ K1 ∧ 0 < z ∧ z ≤ 1 ∧ ∀ K : ℕ, K1 ≤ K →
      (1 - (1 - exp (-lam)) / 4) * exp (2 * A * log K / K) ≤ 1 ∧
      exp (2 * A * log K / K) * (z ^ 2 / (2 - z) ^ 2) ≤ 1 ∧
      ∀ s : ℤ, 0 ≤ s → s ≤ s0 → exp (2 * A * log K / K) * Hpot z s ≤
        1 + (1 - exp (-lam)) / 4 * (1 - ((5 : ℕ) + 1) * (1 / 2) ^ 5) := by
  have he1 : exp (-lam) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by linarith)
  have he0 := exp_pos (-lam)
  set γ := (1 - exp (-lam)) / 4 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hγ1 : γ < 1 := by rw [hγ]; linarith
  -- the tilt
  set f : ℝ → ℝ := fun z => (z ^ 2 / (2 - z) ^ 2)⁻¹ * (z ^ s0)⁻¹ with hf
  have hfc : ContinuousAt f 1 := by
    have p1 : ContinuousAt (fun z : ℝ => z ^ 2) 1 := (continuous_pow 2).continuousAt
    have p2 : ContinuousAt (fun z : ℝ => (2 - z) ^ 2) 1 :=
      ((continuous_const.sub continuous_id).pow 2).continuousAt
    have p3 : ContinuousAt (fun z : ℝ => z ^ s0) 1 := (continuous_pow s0).continuousAt
    exact ((p1.div p2 (by norm_num)).inv₀ (by norm_num)).mul (p3.inv₀ (by simp))
  have hf1 : f 1 = 1 := by simp only [hf]; norm_num
  have hev : ∀ᶠ z in nhds (1 : ℝ), f z < 1 + γ / 4 :=
    hfc.eventually_lt continuousAt_const (by rw [hf1]; linarith)
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set z : ℝ := 1 - min (e / 2) (1 / 2) with hz
  have hmin0 : 0 < min (e / 2) (1 / 2) := by positivity
  have hmin1 : min (e / 2) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
  have hmin2 : min (e / 2) (1 / 2 : ℝ) ≤ e / 2 := min_le_left _ _
  have hz0 : 0 < z := by rw [hz]; linarith
  have hz1 : z < 1 := by rw [hz]; linarith
  have hfz : f z < 1 + γ / 4 := hball (by
    rw [Real.dist_eq, abs_lt]; constructor <;> rw [hz] <;> linarith)
  set ρz := z ^ 2 / (2 - z) ^ 2 with hρz
  have hρ0 : 0 < ρz := by rw [hρz]; have : 0 < 2 - z := by linarith
                          positivity
  have hρ1 : ρz < 1 := by
    rw [hρz, div_lt_one (by nlinarith)]; nlinarith
  -- the drift factor tends to 1
  have hlim : Filter.Tendsto (fun K : ℕ => exp (2 * A * log K / K)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun x : ℝ => log x / x) Filter.atTop (nhds 0) := by
      simpa using (isLittleO_log_id_atTop).tendsto_div_nhds_zero
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul (2 * A)
    have h3 := (continuous_exp.tendsto _).comp h2
    simp only [mul_zero, exp_zero] at h3
    exact h3.congr (fun K => by simp only [Function.comp]; rw [mul_div_assoc])
  set u : ℝ := min (min (1 / (1 - γ)) (1 / ρz)) (1 + γ / 4)
  have hu : 1 < u := by
    refine lt_min (lt_min ?_ ?_) (by linarith)
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [lt_div_iff₀ hρ0]; linarith
  obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hu))
  refine ⟨z, max K2 3, le_max_right _ _, hz0, hz1.le, fun K hK => ?_⟩
  have hKu := hK2 K (le_trans (le_max_left _ _) hK)
  set a := exp (2 * A * log K / K)
  have ha0 : 0 < a := exp_pos _
  have c1 : a < 1 / (1 - γ) := hKu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have c2 : a < 1 / ρz := hKu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have c3 : a < 1 + γ / 4 := hKu.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by linarith)] at c1
  rw [lt_div_iff₀ hρ0] at c2
  refine ⟨by linarith, c2.le, fun s hs hss => ?_⟩
  have hH : Hpot z s ≤ f z := by
    have hz2 : 0 < 2 - z := by linarith
    unfold Hpot
    rw [if_pos hs, zpow_neg, zpow_toNat hs]
    simp only [hf]
    rw [inv_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact inv_anti₀ (by positivity) (pow_le_pow_of_le_one hz0.le hz1.le (by omega))
  have hH0 : 0 ≤ Hpot z s := zero_le_one.trans (one_le_Hpot hz0 hz1.le s)
  calc a * Hpot z s ≤ (1 + γ / 4) * (1 + γ / 4) :=
        mul_le_mul c3.le (hH.trans hfz.le) hH0 (by linarith)
    _ ≤ _ := by norm_num; nlinarith


/-- In a strip `x < e`, a block point at depth `s` with `K = e - x` columns left has
`2^s < 9^K` (Tao (7.52)). -/
lemma depth_lt {Bad : ℤ → ℤ → Prop} {R : ℕ} {e : ℤ} (hstrip : ∀ x y, Bad x y → x < e)
    {jD lD : ℤ} {uD : ℝ} (BD : Blk Bad R jD lD uD) {x y : ℤ} (hT : Tri jD lD uD x y)
    {K : ℕ} (hK : x + K = e) : 5 * (lD - y) < 16 * K := by
  rw [tri_iff] at hT
  obtain ⟨h1, h2, h3⟩ := hT
  have hu := BD.pos
  have h29 : (2 : ℝ) ^ (lD - y).toNat < 9 ^ K := by
    by_contra hc; push_neg at hc
    have hin : Tri jD lD uD (x + K) lD := by
      rw [tri_iff]
      refine ⟨by omega, le_rfl, ?_⟩
      rw [show (x + K - jD).toNat = (x - jD).toNat + K by omega, sub_self, Int.toNat_zero,
        pow_zero, mul_one, pow_add]
      refine le_trans ?_ h3
      gcongr
    have := hstrip _ _ (BD.sub _ _ hin)
    omega
  have h5 : (2 : ℝ) ^ (5 * (lD - y).toNat) < 2 ^ (16 * K) := by
    calc (2 : ℝ) ^ (5 * (lD - y).toNat) = (2 ^ (lD - y).toNat) ^ 5 := by rw [← pow_mul]; ring_nf
      _ < (9 ^ K) ^ 5 := pow_lt_pow_left₀ h29 (by positivity) (by norm_num)
      _ = (9 ^ 5) ^ K := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 ^ 16) ^ K := pow_le_pow_left₀ (by norm_num) (by norm_num) K
      _ = 2 ^ (16 * K) := by rw [← pow_mul]
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h5
  omega

/-- After `k ≤ 4s/15` columns the walk is still to the left of the hypotenuse at the top row. -/
lemma nine_pow_le {jD lD : ℤ} {uD : ℝ} (hu : 0 < uD) {x y : ℤ} (hT : Tri jD lD uD x y) {k n : ℕ}
    (hk : 15 * (k : ℤ) ≤ 4 * (lD - y)) (hn : (n : ℤ) ≤ x + k - jD) : (9 : ℝ) ^ n * uD ≤ 1 := by
  rw [tri_iff] at hT
  obtain ⟨h1, h2, h3⟩ := hT
  refine le_trans ?_ h3
  have h9 : (9 : ℝ) ^ k ≤ 2 ^ (lD - y).toNat := by
    have h4 : ((9 : ℝ) ^ k) ^ 4 ≤ (2 ^ (lD - y).toNat) ^ 4 := by
      calc ((9 : ℝ) ^ k) ^ 4 = (9 ^ 4) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (2 ^ 15) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        _ = 2 ^ (15 * k) := by rw [← pow_mul]
        _ ≤ 2 ^ ((lD - y).toNat * 4) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = _ := by rw [pow_mul]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h4
  calc (9 : ℝ) ^ n * uD ≤ 9 ^ ((x - jD).toNat + k) * uD := by
        gcongr
        · norm_num
        · omega
    _ = 9 ^ (x - jD).toNat * 9 ^ k * uD := by rw [pow_add]
    _ ≤ _ := by gcongr

/-- Exits of a collared block through the top (or side) land on good points. -/
lemma exit_white {Bad : ℤ → ℤ → Prop} {R : ℕ} (hR : 1 ≤ R) {jD lD : ℤ} {uD : ℝ}
    (BD : Blk Bad R jD lD uD) {x y : ℤ} {b : ℕ} (hT : Tri jD lD uD x y)
    (hn : ¬ Tri jD lD uD (x + 1) (y + b)) (hb : y + b ≤ lD + R) : ¬ Bad (x + 1) (y + b) := by
  intro hB
  apply hn
  have hT' := tri_iff.mp hT
  refine BD.collar _ _ x (min (y + b) lD)
    (tri_mono BD.pos.le hT hT'.1 le_rfl (le_min (by omega) hT'.2.1) (min_le_right _ _)) ?_ ?_ hB
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega

/-- Terminal value `1` on the column `x = e`, else `0`: selects the walks that run exactly to
the end of the strip. -/
noncomputable def gE (e x _y : ℤ) : ℝ := if x = e then 1 else 0

lemma gE_nonneg (e x y : ℤ) : 0 ≤ gE e x y := by unfold gE; split_ifs <;> norm_num
lemma gE_le_one (e x y : ℤ) : gE e x y ≤ 1 := by unfold gE; split_ifs <;> norm_num

lemma Qrec_gE_off (w : ℤ → ℤ → ℕ → ℝ) (e : ℤ) :
    ∀ (k : ℕ) (x y : ℤ), x + k ≠ e → Qrec w (gE e) k x y = 0 := by
  intro k
  induction k with
  | zero => intro x y h; simp only [Qrec, gE]; rw [if_neg (by simpa using h)]
  | succ k ih =>
    intro x y h
    simp only [Qrec]
    have : (fun b : ℕ => w x y b * Qrec w (gE e) k (x + 1) (y + b)) = fun _ => 0 := by
      funext b; rw [ih _ _ (by push_cast at h; omega), mul_zero]
    rw [this, Ex_const]

lemma Qrec_gE_on (w : ℤ → ℤ → ℕ → ℝ) (e : ℤ) :
    ∀ (k : ℕ) (x y : ℤ), x + k = e → Qrec w (gE e) k x y = Qrec w (fun _ _ => 1) k x y := by
  intro k
  induction k with
  | zero => intro x y h; simp only [Qrec, gE]; rw [if_pos (by simpa using h)]
  | succ k ih =>
    intro x y h
    simp only [Qrec]
    congr 1; funext b; rw [ih _ _ (by push_cast at h; omega)]

/-- **Tao's Proposition 7.8 for the paired walk (uniform polynomial decay).** For every `A ≥ 1`
and `λ > 0` there is one constant `C` such that, for every set `Bad` of points inside a strip
`x < e` which is covered by blocks (triangles with a collar of radius `5`), the walk started at
`(x, y)` and run for the `K = e - x ≥ 1` remaining columns satisfies
`K^A · E ∏ (damping e^{-λ} at the good points visited) ≤ C`. -/
theorem tao_prop78 {A lam : ℝ} (hA : 1 ≤ A) (hlam : 0 < lam) :
    ∃ C : ℝ, ∀ (Bad : ℤ → ℤ → Prop) (e : ℤ), (∀ x y, Bad x y → x < e) →
      (∀ x y, Bad x y → ∃ j l : ℤ, ∃ u : ℝ, Blk Bad 5 j l u ∧ Tri j l u x y) →
      ∀ (K : ℕ) (x y : ℤ), 1 ≤ K → x + K = e →
        (K : ℝ) ^ A * Qrec (wt (WB Bad) lam) (fun _ _ => 1) K x y ≤ C := by
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨g0, m, d, c, K0, s0, hd1, hp3⟩ := case3_params hA0 hlam
  obtain ⟨z, K1, hK13, hz0, hz1, hp2⟩ := case12_params (A := A) hlam s0
  refine ⟨(K1 : ℝ) ^ A + 1, fun Bad e hstrip hblk => ?_⟩
  set C : ℝ := (K1 : ℝ) ^ A + 1 with hC
  have hK1A : 0 ≤ (K1 : ℝ) ^ A := rpow_nonneg (Nat.cast_nonneg _) A
  have hC1 : 1 ≤ C := by linarith
  have hb := Qrec_bounds (wt_nonneg (WB Bad) lam) (wt_le_one (WB Bad) hlam.le) (gE_nonneg e)
    (gE_le_one e)
  have hW : ∀ a c : ℤ, WB Bad (a + 1) (c + 3) ↔ ¬ Bad a c := fun a c => by simp [WB]
  have key : ∀ (K : ℕ) (x y : ℤ),
      ((max K 1 : ℕ) : ℝ) ^ A * Qrec (wt (WB Bad) lam) (gE e) K x y ≤ C := by
    intro K
    induction K using Nat.strong_induction_on with
    | _ K ih =>
      intro x y
      by_cases hK : K ≤ K1
      · have h1 : ((max K 1 : ℕ) : ℝ) ^ A ≤ (K1 : ℝ) ^ A :=
          rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : max K 1 ≤ K1)) hA0
        have h2 := hb K x y
        calc _ ≤ (K1 : ℝ) ^ A * 1 := mul_le_mul h1 h2.2 h2.1 hK1A
          _ ≤ C := by linarith
      push_neg at hK
      rw [show max K 1 = K by omega]
      by_cases hxe : x + K = e
      swap
      · rw [Qrec_gE_off _ _ _ _ _ hxe, mul_zero]; linarith
      obtain ⟨q1, q2, q3⟩ := hp2 K hK.le
      by_cases hB : Bad x y
      swap
      · exact tao_case12_g (gE_nonneg e) (gE_le_one e) (WB Bad) hlam.le hA (by omega) hC1 ih q1
          (Or.inl ((hW x y).mpr hB))
      obtain ⟨jD, lD, uD, BD, hT⟩ := hblk x y hB
      have hT' := tri_iff.mp hT
      by_cases hs : lD - y ≤ s0
      · refine tao_case12_g (gE_nonneg e) (gE_le_one e) (WB Bad) hlam.le hA (by omega) hC1 ih q1
          (Or.inr ⟨Tri jD lD uD, lD, 5, z, hT, fun x' y' h => (tri_iff.mp h).2.1, ?_, hz0, hz1,
            q2, q3 _ (by omega) hs⟩)
        intro x' y' b h1 h2 h3
        rw [hW]; exact exit_white (by norm_num) BD h1 h2 h3
      push_neg at hs
      obtain ⟨a, W, δ, r1, r2, hδ0, hδ1, r3⟩ := hp3 (lD - y) hs.le
      set P := Tn (Jc d c K0) (m + g0) with hP
      set k := a + W + 2 + P with hk
      have hdep := depth_lt hstrip BD hT hxe
      have hkK : 75 * k < 64 * K := by omega
      have hTi : ∀ i < m + g0, Tn (Jc d c K0) i ≤ P := fun i hi => Tn_mono _ hi.le
      have hdamp := case3_damping (Bad := Bad) (R := 5) (X1 := x + k)
        (fun a c _ h => hblk a c h) (by norm_num) BD x y hT'.2.1 a W k (Jc d c K0)
        (fun p => by unfold Jc; omega) (m + g0) le_rfl le_rfl m g0 le_rfl
        (fun _ => d) (fun i => 6 * Tn (Jc d c K0) i + c)
        (fun i => K0 * (d + (6 * Tn (Jc d c K0) i + c)))
        (fun i _ => by simp only [Jc]; omega)
        (fun i hi => by have := hTi i hi; push_cast; omega)
        (fun i hi => nine_pow_le BD.pos hT r1 (by have := hTi i hi; omega))
        hδ0 hδ1 (z := 3 / 2) (by norm_num) (by norm_num) (α := 2) (β := 4) (by norm_num)
        (by norm_num) (by norm_num) hlam.le
      refine induction_step_g (gE_nonneg e) (gE_le_one e) (WB Bad) hlam.le hA0 (k := k)
        (by omega) (by omega) (by linarith) ih hdamp ?_
      refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) r3
      · apply rpow_le_rpow (by positivity) _ hA0
        rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < K - k))]
        exact_mod_cast (by omega : K ≤ 8 * (K - k))
      · exact (Qrec_bounds (wt_nonneg (WB Bad) lam) (wt_le_one (WB Bad) hlam.le)
          (fun _ _ => zero_le_one) (fun _ _ => le_rfl) k x y).1.trans hdamp
  intro K x y hK hx
  have := key K x y
  rwa [show max K 1 = K by omega, Qrec_gE_on _ _ _ _ _ hx] at this

end CollatzConjecture.TaoWalk


/-! # Tao, Proposition 1.17: decay of the Fourier coefficients of the Syracuse variables

`tao_prop117`: for every `A` there is `C` with `‖S_χ(n)‖ ≤ C n^{-A}` for all `n ≥ 1` and all units
`ξ` of `ℤ/3ⁿ` (`χ(x) = e(-xξ/3ⁿ)` of conductor `3ⁿ`), where `S_χ(n) = Schi n ξ` is the first-step
recursion form of Tao's (7.2). It combines the paired-walk bound `norm_Schi_le` ((7.5)–(7.10)), the
black triangles of the phase `theta_blk` (Lemma 7.4) and `tao_prop78` (Proposition 7.8). -/

namespace CollatzConjecture.TaoFourier
open Real Classical CollatzConjecture.TaoGeom CollatzConjecture.TaoWalk CollatzConjecture.TaoTriangles

lemma wt_lower (W : ℤ → ℤ → Prop) {lam : ℝ} (hlam : 0 ≤ lam) (x y : ℤ) (b : ℕ) :
    exp (-lam) ≤ wt W lam x y b := by
  unfold wt; split_ifs
  · exact le_rfl
  · exact exp_le_one_iff.mpr (by linarith)

/-- One more column costs at most a factor `e^{-λ}`. -/
lemma Qrec_succ_ge (W : ℤ → ℤ → Prop) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (k : ℕ) (x y : ℤ), exp (-lam) * Qrec (wt W lam) (fun _ _ => 1) k x y ≤
      Qrec (wt W lam) (fun _ _ => 1) (k + 1) x y := by
  have hw0 := wt_nonneg W lam
  have hw1 := wt_le_one W hlam
  have hb := Qrec_bounds hw0 hw1 (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  have hel : exp (-lam) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  intro k
  induction k with
  | zero =>
    intro x y
    have h : Ex (fun _ => exp (-lam)) ≤ Ex (fun b => wt W lam x y b * 1) :=
      Ex_mono (C := 1) (fun b => by rw [mul_one]; exact wt_lower W hlam x y b)
        (fun b => by rw [abs_of_nonneg (exp_pos _).le]; exact hel)
        (fun b => by rw [mul_one, abs_of_nonneg (hw0 x y b)]; exact hw1 x y b)
    rw [Ex_const] at h
    simpa [Qrec] using h
  | succ k ih =>
    intro x y
    have e : exp (-lam) * Qrec (wt W lam) (fun _ _ => 1) (k + 1) x y =
        Ex (fun b => wt W lam x y b *
          (exp (-lam) * Qrec (wt W lam) (fun _ _ => 1) k (x + 1) (y + b))) := by
      simp only [Qrec, Ex]; rw [← tsum_mul_left]; congr 1; funext b; ring
    rw [e]
    change _ ≤ Ex (fun b => wt W lam x y b * Qrec (wt W lam) (fun _ _ => 1) (k + 1) (x + 1) (y + b))
    have hle : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |u * v| ≤ 1 := fun u v h1 h2 h3 h4 => by
      rw [abs_of_nonneg (mul_nonneg h1 h3)]; exact mul_le_one₀ h2 h3 h4
    exact Ex_mono (C := 1) (fun b => mul_le_mul_of_nonneg_left (ih _ _) (hw0 x y b))
      (fun b => hle _ _ (hw0 x y b) (hw1 x y b) (mul_nonneg (exp_pos _).le (hb _ _ _).1)
        (mul_le_one₀ hel (hb _ _ _).1 (hb _ _ _).2))
      (fun b => hle _ _ (hw0 x y b) (hw1 x y b) (hb _ _ _).1 (hb _ _ _).2)

/-- `Qrec` only sees the good set on the columns it visits. -/
lemma Qrec_congr_W {W W' : ℤ → ℤ → Prop} (lam : ℝ) : ∀ (k : ℕ) (x y : ℤ),
    (∀ x' y', x ≤ x' → x' < x + k → (W (x' + 1) y' ↔ W' (x' + 1) y')) →
    Qrec (wt W lam) (fun _ _ => 1) k x y = Qrec (wt W' lam) (fun _ _ => 1) k x y := by
  intro k
  induction k with
  | zero => intro x y _; rfl
  | succ k ih =>
    intro x y h
    simp only [Qrec]
    congr 1; funext b
    rw [ih _ _ (fun x' y' h1 h2 => h x' y' (by omega) (by push_cast; omega))]
    congr 1
    unfold wt
    simp only [h x (y + 3) le_rfl (by push_cast; omega)]

/-- **Tao, Proposition 1.17.** Superpolynomial decay of the Syracuse character sums, uniformly
over characters of conductor `3ⁿ`. -/
theorem tao_prop117 (A : ℝ) : ∃ C : ℝ, ∀ (n : ℕ) (ξ : ZMod (3 ^ n)), 1 ≤ n → IsUnit ξ →
    ‖Schi n ξ‖ ≤ C * (n : ℝ) ^ (-A) := by
  set ε : ℝ := 1 / (100 * 18 ^ 5) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 100 := by rw [hε]; norm_num
  have hεR : (18 : ℝ) ^ 5 * ε ≤ 1 / 100 := by rw [hε]; norm_num
  set lam : ℝ := π ^ 2 * ε ^ 2 / 2 with hlamd
  have hlam : 0 < lam := by positivity
  set A' : ℝ := max A 1
  have hA' : 1 ≤ A' := le_max_right _ _
  obtain ⟨C, hC⟩ := tao_prop78 hA' hlam
  refine ⟨exp lam * (2 ^ A' * C), fun n ξ hn hξ => ?_⟩
  set K : ℕ := (n + 1) / 2 with hK
  have h1 := norm_Schi_le n ξ hε0.le
  have h2 : Qrec (wt (White n ξ ε) lam) (fun _ _ => 1) (n / 2) 0 0 =
      Qrec (wt (WB (ThBad n ξ ε)) lam) (fun _ _ => 1) (n / 2) 0 0 := by
    apply Qrec_congr_W
    intro x' y' h3 h4
    have e : WB (ThBad n ξ ε) (x' + 1) y' ↔ ¬ ThBad n ξ ε x' (y' - 3) := by simp [WB]
    rw [e]; unfold White ThBad
    rw [show y' - 3 + 3 = y' by ring]
    constructor
    · intro h h'; exact absurd h'.2.2 (not_le.mpr h)
    · intro h; by_contra hc; exact h ⟨h3, by omega, not_lt.mp hc⟩
  set Q := Qrec (wt (WB (ThBad n ξ ε)) lam) (fun _ _ => 1) with hQ
  have hb := Qrec_bounds (wt_nonneg (WB (ThBad n ξ ε)) lam) (wt_le_one (WB (ThBad n ξ ε)) hlam.le)
    (g := fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  have h3 : exp (-lam) * Q (n / 2) 0 0 ≤ Q K 0 0 := by
    rcases (by omega : K = n / 2 ∨ K = n / 2 + 1) with h | h
    · rw [h]
      exact mul_le_of_le_one_left (hb _ _ _).1 (exp_le_one_iff.mpr (by linarith))
    · rw [h]; exact Qrec_succ_ge _ hlam.le _ _ _
  have h4 := hC (ThBad n ξ ε) K (fun x y h => by have := h.2.1; omega)
    (fun x y h => by
      obtain ⟨j, l, u, -, B, T⟩ := theta_blk n ξ ε hn hξ hε0 hε1 5 hεR h
      exact ⟨j, l, u, B, T⟩) K 0 0 (by omega) (by simp)
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnA : (n : ℝ) ^ A' ≤ 2 ^ A' * (K : ℝ) ^ A' := by
    rw [← mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    exact rpow_le_rpow (by linarith) (by exact_mod_cast (by omega : n ≤ 2 * K)) (by linarith)
  have hQ1 : ‖Schi n ξ‖ ≤ exp lam * Q K 0 0 := by
    have : exp lam * (exp (-lam) * Q (n / 2) 0 0) = Q (n / 2) 0 0 := by
      rw [← mul_assoc, ← exp_add]; simp
    calc _ ≤ Q (n / 2) 0 0 := h1.trans h2.le
      _ = exp lam * (exp (-lam) * Q (n / 2) 0 0) := this.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (exp_pos _).le
  have hpos : 0 < (n : ℝ) ^ A' := rpow_pos_of_pos (by linarith) _
  have h5 : (n : ℝ) ^ A' * Q K 0 0 ≤ 2 ^ A' * C := by
    calc _ ≤ 2 ^ A' * (K : ℝ) ^ A' * Q K 0 0 := mul_le_mul_of_nonneg_right hnA (hb _ _ _).1
      _ = 2 ^ A' * ((K : ℝ) ^ A' * Q K 0 0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hC0 : 0 ≤ 2 ^ A' * C := (mul_nonneg hpos.le (hb _ _ _).1).trans h5
  calc _ ≤ exp lam * Q K 0 0 := hQ1
    _ ≤ exp lam * (2 ^ A' * C * (n : ℝ) ^ (-A')) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        rw [rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
    _ = exp lam * (2 ^ A' * C) * (n : ℝ) ^ (-A') := by ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (exp_pos _).le hC0)
        exact rpow_le_rpow_of_exponent_le hn0 (neg_le_neg (le_max_left _ _))

end CollatzConjecture.TaoFourier
