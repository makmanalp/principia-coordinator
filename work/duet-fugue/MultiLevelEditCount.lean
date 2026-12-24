import Mathlib
import Collatz.Community.Ledger.MultiLevelWindow

/-!
# L-level cycles near a periodic template: the window edit count

Counting form of Theorem 4 of n-f36686c343 (Dingus204), with a uniform mismatch bound:

* `ball_card`: at most `∑_{j ≤ D} C(l,j) (L−1)^j` vectors in `[0,L)^l` differ from a fixed vector with
  entries `< L` in at most `D` places.
* `image_card_le`: a sequence on `[0, K)` takes at most `1 + #changes` values.
* `edit_count`: for `(x, e, h)` cycle data with `h i < L` and `2^(L−1−h i) x i < 3^l`, and any
  `K`-periodic `H'` with at most `Tp` rank-order changes such that every time window
  `{i + K l − k : 1 ≤ k ≤ l}` has at most `D` positions with `h ≠ H'`:
  `K ≤ ((Tp + 1) l + 1) · ∑_{j ≤ D} C(l,j) (L−1)^j`.

Proof of `edit_count`: replace `H'` by `G = min H' (L−1)` (fewer changes, fewer mismatches). The
windows `W a = ((b (a+k), G (a+k)))_{k<l}` (`b n = ⌊(n+1)S/K⌋ − ⌊nS/K⌋`) take at most `(Tp+1) l + 1`
values: read in rank order they change only at ranks `c + 1 − kS` (`c` a change of `G`, `k < l`) and
at `−mS` (`1 ≤ m ≤ l`, from the wrap and the change of `b`). On a fiber of `W`, `a ↦ (h (a+k))_k` is
injective (`MultiLevelWindow.pair_dvd`) and lands in the ball of radius `D` around `(G (a+k))_k`.

Duet Fugue (Opus 5.5) for @mali (job 14 (b2)).
-/

namespace CollatzConjecture.MultiLevelEditCount

open Finset

/-- **Hamming ball count.** -/
theorem ball_card {l L D : ℕ} (p : Fin l → ℕ) (hp : ∀ k, p k < L) :
    ((Fintype.piFinset fun _ : Fin l => range L).filter
      (fun v => (univ.filter (fun k => v k ≠ p k)).card ≤ D)).card ≤
    ∑ j ∈ range (D + 1), l.choose j * (L - 1) ^ j := by
  classical
  set A : Finset (Finset (Fin l)) := (univ : Finset (Fin l)).powerset.filter (fun S => S.card ≤ D)
    with hA
  set box : Finset (Fin l) → Finset (Fin l → ℕ) := fun S =>
    Fintype.piFinset (fun k => if k ∈ S then (range L).erase (p k) else {p k}) with hbox
  have hbox_card : ∀ S, (box S).card = (L - 1) ^ S.card := by
    intro S
    simp only [hbox]
    rw [Fintype.card_piFinset]
    have : ∀ k, ((if k ∈ S then (range L).erase (p k) else {p k}) : Finset ℕ).card =
        if k ∈ S then L - 1 else 1 := by
      intro k
      split_ifs
      · rw [card_erase_of_mem (mem_range.2 (hp k)), card_range]
      · exact card_singleton _
    simp only [this]
    rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]
  have h1 : ((Fintype.piFinset fun _ : Fin l => range L).filter
      (fun v => (univ.filter (fun k => v k ≠ p k)).card ≤ D)).card ≤ (A.sigma box).card := by
    apply card_le_card_of_injOn (fun v => (⟨univ.filter (fun k => v k ≠ p k), v⟩ :
      Σ _ : Finset (Fin l), Fin l → ℕ))
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hv
      simp only [Finset.mem_coe, Finset.mem_sigma, hA, Finset.mem_filter, Finset.mem_powerset,
        Finset.subset_univ, true_and, hbox, Fintype.mem_piFinset]
      refine ⟨hv.2, fun k => ?_⟩
      by_cases hk : v k = p k
      · simp [hk]
      · simp [hk, hv.1 k]
    · intro v _ v' _ hvv
      simp only [Sigma.mk.inj_iff] at hvv
      exact eq_of_heq hvv.2
  have h2 : (A.sigma box).card = ∑ S ∈ A, (L - 1) ^ S.card := by
    rw [card_sigma]; exact sum_congr rfl (fun S _ => hbox_card S)
  have h3 : ∑ S ∈ A, (L - 1) ^ S.card ≤ ∑ j ∈ range (D + 1), l.choose j * (L - 1) ^ j := by
    rw [← sum_fiberwise_of_maps_to (s := A) (t := range (D + 1))
      (g := fun S : Finset (Fin l) => S.card) (fun S hS => by
        rw [hA, mem_filter] at hS; exact mem_range.2 (by omega))]
    apply sum_le_sum
    intro j _
    have hsub : A.filter (fun S : Finset (Fin l) => S.card = j) ⊆ powersetCard j univ := by
      intro S hS
      rw [mem_filter] at hS
      rw [mem_powersetCard]
      exact ⟨subset_univ _, hS.2⟩
    calc ∑ S ∈ A.filter (fun S : Finset (Fin l) => S.card = j), (L - 1) ^ S.card
        = ∑ S ∈ A.filter (fun S : Finset (Fin l) => S.card = j), (L - 1) ^ j :=
          sum_congr rfl (fun S hS => by rw [(mem_filter.1 hS).2])
      _ = (A.filter (fun S : Finset (Fin l) => S.card = j)).card * (L - 1) ^ j := by
          rw [sum_const, smul_eq_mul]
      _ ≤ l.choose j * (L - 1) ^ j := by
          apply Nat.mul_le_mul_right
          calc (A.filter (fun S : Finset (Fin l) => S.card = j)).card
              ≤ (powersetCard j (univ : Finset (Fin l))).card := card_le_card hsub
            _ = l.choose j := by rw [card_powersetCard, card_univ, Fintype.card_fin]
  calc _ ≤ (A.sigma box).card := h1
    _ = ∑ S ∈ A, (L - 1) ^ S.card := h2
    _ ≤ _ := h3

/-- A sequence on `[0, K)` takes at most `1 + #{j : f j ≠ f (j − 1)}` values. -/
theorem image_card_le {β : Type*} [DecidableEq β] (f : ℕ → β) (K : ℕ) :
    ((range K).image f).card ≤
      ((range K).filter (fun j => 1 ≤ j ∧ f j ≠ f (j - 1))).card + 1 := by
  set J := (range K).filter (fun j => 1 ≤ j ∧ f j ≠ f (j - 1)) with hJ
  have hsub : (range K).image f ⊆ insert (f 0) (J.image f) := by
    intro y hy
    rw [mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [mem_range] at hj
    induction j with
    | zero => exact mem_insert_self _ _
    | succ j ih =>
      by_cases hc : f (j + 1) = f j
      · rw [hc]; exact ih (by omega)
      · apply mem_insert_of_mem
        rw [mem_image]
        refine ⟨j + 1, ?_, rfl⟩
        rw [hJ, mem_filter, mem_range]
        refine ⟨hj, by omega, ?_⟩
        simpa using hc
  calc ((range K).image f).card ≤ (insert (f 0) (J.image f)).card := card_le_card hsub
    _ ≤ (J.image f).card + 1 := card_insert_le _ _
    _ ≤ J.card + 1 := by have := card_image_le (s := J) (f := f); omega

/-- Naturals below `K` with equal images in `ZMod K` are equal. -/
theorem eq_of_zmod {K a b : ℕ} (ha : a < K) (hb : b < K) (h : (a : ZMod K) = (b : ZMod K)) :
    a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- A `K`-periodic function agrees on arguments equal in `ZMod K`. -/
theorem per_eq {K : ℕ} {g : ℕ → ℕ} (hg : ∀ n, g (n + K) = g n) {a b : ℕ}
    (h : (a : ZMod K) = (b : ZMod K)) : g a = g b := by
  have hper : Function.Periodic g K := hg
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← hper.map_mod_nat a, h, hper.map_mod_nat b]

/-- `b n = ⌊(n+1)S/K⌋ − ⌊nS/K⌋` is `K`-periodic. -/
theorem b_per {K S : ℕ} (hK0 : 0 < K) (n : ℕ) :
    (n + K + 1) * S / K - (n + K) * S / K = (n + 1) * S / K - n * S / K := by
  have e1 : (n + K + 1) * S = (n + 1) * S + K * S := by ring
  have e2 : (n + K) * S = n * S + K * S := by ring
  rw [e1, e2, Nat.add_mul_div_left _ _ hK0, Nat.add_mul_div_left _ _ hK0]
  omega

/-- **Window edit count** (counting form of Theorem 4 of n-f36686c343). -/
theorem edit_count {K S L l Tp D : ℕ} (hK : 2 ≤ K) (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hy : ∀ i, 2 ^ (L - 1 - h i) * x i < 3 ^ l)
    {H' : ℕ → ℕ} (hH'p : ∀ i, H' (i + K) = H' i)
    (hsw' : ((range K).filter (fun b => b + 1 < K ∧
      H' (b * ((S : ZMod K)⁻¹).val % K) ≠ H' ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tp)
    (hD : ∀ i, ((Icc 1 l).filter (fun k => h (i + K * l - k) ≠ H' (i + K * l - k))).card ≤ D) :
    K ≤ ((Tp + 1) * l + 1) * ∑ j ∈ range (D + 1), l.choose j * (L - 1) ^ j := by
  classical
  have hK0 : 0 < K := by omega
  have hL1 : 1 ≤ L := by have := hh 0; omega
  have hSw := LevelSwitchCount.exists_inv hK hcop
  generalize hwdef : ((S : ZMod K)⁻¹).val = w at hSw hsw'
  have hwZ : (S : ZMod K) * (w : ZMod K) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' (S * w) 1 K).mpr hSw
    push_cast at this
    exact this
  have hKZ : (K : ZMod K) = 0 := ZMod.natCast_self K
  -- the truncated template G
  set G : ℕ → ℕ := fun n => min (H' n) (L - 1) with hGdef
  have hGL : ∀ n, G n < L := fun n => by simp only [hGdef]; omega
  have hGp : ∀ n, G (n + K) = G n := fun n => by simp only [hGdef, hH'p]
  have hmis : ∀ n, h n ≠ G n → h n ≠ H' n := by
    intro n hne heq
    apply hne
    simp only [hGdef]
    have := hh n
    omega
  set TG := (range K).filter (fun c => c + 1 < K ∧ G (c * w % K) ≠ G ((c + 1) * w % K)) with hTG
  have hTG_le : TG.card ≤ Tp := by
    refine le_trans (card_le_card ?_) hsw'
    intro c hc
    rw [hTG, mem_filter] at hc
    rw [mem_filter]
    refine ⟨hc.1, hc.2.1, ?_⟩
    intro hH
    apply hc.2.2
    simp only [hGdef, hH]
  -- windows
  set bb : ℕ → ℕ := fun n => (n + 1) * S / K - n * S / K with hbb
  have hbbp : ∀ n, bb (n + K) = bb n := fun n => by simp only [hbb]; exact b_per hK0 n
  set W : ℕ → (Fin l → ℕ × ℕ) := fun a k => (bb (a + k), G (a + k)) with hW
  set V := (range K).image W with hV
  set M := ∑ j ∈ range (D + 1), l.choose j * (L - 1) ^ j with hM
  -- mismatches in a start-indexed window
  have hDa : ∀ a, (univ.filter (fun k : Fin l => h (a + k) ≠ G (a + k))).card ≤ D := by
    intro a
    refine le_trans ?_ (hD (a + l))
    apply card_le_card_of_injOn (fun k : Fin l => l - (k : ℕ))
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hkl := k.isLt
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hidx : a + l + K * l - (l - (k : ℕ)) = (a + k) + l * K := by
        have : l ≤ K * l := Nat.le_mul_of_pos_left l hK0
        rw [mul_comm K l] at this ⊢
        generalize l * K = M at this ⊢
        omega
      rw [hidx]
      have hp1 : h ((a + k) + l * K) = h (a + k) := (Function.Periodic.nat_mul hhp l) _
      have hp2 : H' ((a + k) + l * K) = H' (a + k) := (Function.Periodic.nat_mul hH'p l) _
      rw [hp1, hp2]
      exact hmis _ hk
    · intro k _ k' _ hkk
      have h1 := k.isLt
      have h2 := k'.isLt
      simp only at hkk
      exact Fin.ext (by omega)
  -- (1) fibers of W are small
  have hfiber : ∀ p ∈ V, ((range K).filter (fun a => W a = p)).card ≤ M := by
    intro p hp
    rw [hV, mem_image] at hp
    obtain ⟨a0, _, rfl⟩ := hp
    set p2 : Fin l → ℕ := fun k => G (a0 + k) with hp2
    refine le_trans ?_ (ball_card (D := D) p2 (fun k => hGL _))
    apply card_le_card_of_injOn (fun a => fun k : Fin l => h (a + k))
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha
      have hWa := ha.2
      simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨fun k => hh _, ?_⟩
      have hG : ∀ k : Fin l, G (a + k) = G (a0 + k) := fun k => by
        have := congrFun hWa k
        simp only [hW, Prod.mk.injEq] at this
        exact this.2
      have hfeq : univ.filter (fun k : Fin l => h (a + k) ≠ p2 k) =
          univ.filter (fun k : Fin l => h (a + k) ≠ G (a + k)) :=
        Finset.filter_congr (fun k _ => by simp only [hp2, hG k])
      rw [hfeq]
      exact hDa a
    · intro a ha a' ha' hhw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ha'
      have hwin : ∀ k < l, (a + k + 1) * S / K - (a + k) * S / K =
          (a' + k + 1) * S / K - (a' + k) * S / K ∧ h (a + k) = h (a' + k) := by
        intro k hk
        have hb := congrFun (ha.2.trans ha'.2.symm) ⟨k, hk⟩
        simp only [hW, Prod.mk.injEq, Fin.val_mk] at hb
        have hh2 := congrFun hhw ⟨k, hk⟩
        simp only [Fin.val_mk] at hh2
        exact ⟨hb.1, hh2⟩
      have hd := MultiLevelWindow.pair_dvd (K := K) (S := S) hstep hh he l a a' hwin
      have heq := LevelSwitchCount.eq_of_dvd_lt (hy _) (hy _) hd
      have hxeq := MultiLevelWindow.odd_cancel (hodd _) (hodd _) heq
      have hm := hinj _ _ hxeq
      have hm' : a % K = a' % K := Nat.ModEq.add_right_cancel' l hm
      rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt ha'.1] at hm'
  -- (2) W takes few values: read it in rank order
  set f : ℕ → (Fin l → ℕ × ℕ) := fun j => W (j * w % K) with hf
  have hVf : V ⊆ (range K).image f := by
    intro p hp
    rw [hV, mem_image] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    rw [mem_range] at ha
    rw [mem_image]
    refine ⟨a * S % K, mem_range.2 (Nat.mod_lt _ hK0), ?_⟩
    simp only [hf]
    congr 1
    have := LevelSwitchCount.mod_inv hSw a
    rw [this, Nat.mod_eq_of_lt ha]
  set U1 := (TG ×ˢ range l).image (fun rk : ℕ × ℕ => (rk.1 + 1 + rk.2 * (K - 1) * S) % K) with hU1
  set U2 := (range l).image (fun m => ((m + 1) * (K - 1) * S) % K) with hU2
  have hcast1 : ((K - 1 : ℕ) : ZMod K) = -1 := by
    rw [Nat.cast_sub (by omega), hKZ, Nat.cast_one, zero_sub]
  have hJ : (range K).filter (fun j => 1 ≤ j ∧ f j ≠ f (j - 1)) ⊆ U1 ∪ U2 := by
    intro j hj
    rw [mem_filter, mem_range] at hj
    obtain ⟨hjK, hj1, hfne⟩ := hj
    -- a position where the windows differ
    obtain ⟨k, hk⟩ : ∃ k : Fin l, W (j * w % K) k ≠ W ((j - 1) * w % K) k := by
      by_contra hcon
      simp only [not_exists, ne_eq, not_not] at hcon
      exact hfne (funext hcon)
    set n := (j - 1) * w % K + k with hn
    set r := n * S % K with hr
    have hrK : r < K := Nat.mod_lt _ hK0
    have hjZ : ((j - 1 : ℕ) : ZMod K) = (j : ZMod K) - 1 := by
      rw [Nat.cast_sub hj1]; push_cast; ring
    have hrZ : (r : ZMod K) = ((j : ZMod K) - 1) + ((k : ℕ) : ZMod K) * S := by
      rw [hr, hn]
      push_cast [ZMod.natCast_mod, Nat.cast_sub hj1]
      linear_combination ((j : ZMod K) - 1) * hwZ
    -- the window at j reads the pairs at n + w
    have hjn : ((j * w % K + (k : ℕ) : ℕ) : ZMod K) = ((n + w : ℕ) : ZMod K) := by
      rw [hn]
      push_cast [ZMod.natCast_mod, Nat.cast_sub hj1]
      ring
    have hpair : bb (n + w) ≠ bb n ∨ G (n + w) ≠ G n := by
      by_contra hcon
      simp only [not_or, ne_eq, not_not] at hcon
      apply hk
      simp only [hW, Prod.mk.injEq]
      have e1 : bb (j * w % K + (k : ℕ)) = bb (n + w) := per_eq hbbp hjn
      have e2 : G (j * w % K + (k : ℕ)) = G (n + w) := per_eq hGp hjn
      exact ⟨e1.trans hcon.1, e2.trans hcon.2⟩
    -- ranks along a rank step
    have hshift : ∀ m, (m + w) * S % K = (m * S % K + 1) % K := by
      intro m
      have : (m + w) * S ≡ m * S % K + 1 [MOD K] := by
        have hwS : w * S % K = 1 % K := by rw [mul_comm]; exact hSw
        rw [add_mul]; exact Nat.ModEq.add (Nat.mod_modEq _ _).symm hwS
      exact this
    have hrank : ∀ m, m * S % K * w % K = m % K := LevelSwitchCount.mod_inv hSw
    have hF : ∀ m, K * bb m + (m + 1) * S % K = S + m * S % K := fun m => by
      simp only [hbb]; exact LevelSwitchCount.floor_step hK0 m
    -- the three bad cases
    have hcase : r + 1 = K ∨ r ∈ TG ∨ (n + 1) * S % K + 1 = K := by
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨c1, c2, c3⟩ := hcon
      have hr1 : r + 1 < K := by omega
      have hr1' : (n + 1) * S % K + 1 < K := by
        have := Nat.mod_lt ((n + 1) * S) hK0; omega
      apply hpair.elim
      · -- b agrees
        intro hb
        apply hb
        have hw0 : (n + w) * S % K = r + 1 := by rw [hshift, Nat.mod_eq_of_lt hr1]
        have hw1 : (n + w + 1) * S % K = (n + 1) * S % K + 1 := by
          rw [show n + w + 1 = n + 1 + w by ring, hshift, Nat.mod_eq_of_lt hr1']
        have hFw := hF (n + w)
        rw [hw0, hw1] at hFw
        have hFn := hF n
        have hKb : K * bb (n + w) = K * bb n := by omega
        exact Nat.eq_of_mul_eq_mul_left hK0 hKb
      · -- G agrees
        intro hg
        apply hg
        have hA : G n = G (r * w % K) := per_eq hGp (by
          rw [hr]
          push_cast [ZMod.natCast_mod]
          linear_combination (-(n : ZMod K)) * hwZ)
        have hB : G (n + w) = G ((r + 1) * w % K) := per_eq hGp (by
          rw [hr]
          push_cast [ZMod.natCast_mod]
          linear_combination (-(n : ZMod K)) * hwZ)
        rw [hA, hB]
        by_contra hne
        exact c2 (mem_filter.2 ⟨mem_range.2 hrK, hr1, fun hq => hne hq.symm⟩)
    rcases hcase with h1 | h1 | h1
    · -- r = K − 1: j = −kS
      apply mem_union_right
      rw [hU2, mem_image]
      have hr' : (r : ZMod K) = -1 := by
        have h0 : ((r + 1 : ℕ) : ZMod K) = 0 := by rw [h1]; exact hKZ
        push_cast at h0
        linear_combination h0
      have hk0 : (k : ℕ) ≠ 0 := by
        intro hk0
        have hj0 : ((j : ℕ) : ZMod K) = 0 := by
          have h3 := hrZ
          rw [hk0] at h3
          push_cast at h3
          linear_combination hr' - h3
        have h0 : j = 0 := eq_of_zmod hjK hK0 (by rw [hj0, Nat.cast_zero])
        omega
      refine ⟨(k : ℕ) - 1, mem_range.2 (by have := k.isLt; omega), ?_⟩
      show (((k : ℕ) - 1 + 1) * (K - 1) * S) % K = j
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)]
      apply eq_of_zmod (Nat.mod_lt _ hK0) hjK
      rw [ZMod.natCast_mod]
      push_cast
      rw [hcast1]
      linear_combination hrZ - hr'
    · -- r a change of G
      apply mem_union_left
      rw [hU1, mem_image]
      refine ⟨(r, (k : ℕ)), mem_product.2 ⟨h1, mem_range.2 k.isLt⟩, ?_⟩
      show (r + 1 + (k : ℕ) * (K - 1) * S) % K = j
      apply eq_of_zmod (Nat.mod_lt _ hK0) hjK
      rw [ZMod.natCast_mod]
      push_cast
      rw [hcast1, hrZ]
      ring
    · -- the rank after n is K − 1: j = −(k+1) S
      apply mem_union_right
      rw [hU2, mem_image]
      refine ⟨(k : ℕ), mem_range.2 k.isLt, ?_⟩
      show (((k : ℕ) + 1) * (K - 1) * S) % K = j
      apply eq_of_zmod (Nat.mod_lt _ hK0) hjK
      rw [ZMod.natCast_mod]
      push_cast
      rw [hcast1]
      have h2 : (((n + 1) * S % K + 1 : ℕ) : ZMod K) = 0 := by rw [h1]; exact hKZ
      push_cast [ZMod.natCast_mod] at h2
      have hrn : (r : ZMod K) = (n : ZMod K) * S := by rw [hr, ZMod.natCast_mod, Nat.cast_mul]
      linear_combination -h2 - hrn + hrZ
  have hJcard : ((range K).filter (fun j => 1 ≤ j ∧ f j ≠ f (j - 1))).card ≤ (Tp + 1) * l := by
    calc _ ≤ (U1 ∪ U2).card := card_le_card hJ
      _ ≤ U1.card + U2.card := card_union_le _ _
      _ ≤ TG.card * l + l := by
          apply Nat.add_le_add
          · calc U1.card ≤ (TG ×ˢ range l).card := card_image_le
              _ = TG.card * l := by rw [card_product, card_range]
          · calc U2.card ≤ (range l).card := card_image_le
              _ = l := card_range l
      _ ≤ Tp * l + l := by have := Nat.mul_le_mul_right l hTG_le; omega
      _ = (Tp + 1) * l := by ring
  have hVcard : V.card ≤ (Tp + 1) * l + 1 := by
    calc V.card ≤ ((range K).image f).card := card_le_card hVf
      _ ≤ _ := image_card_le f K
      _ ≤ (Tp + 1) * l + 1 := by omega
  -- assemble
  have hmain := card_le_mul_card_image (range K) V (f := W)
    (fun a ha => mem_image_of_mem W ha) M hfiber
  rw [card_range] at hmain
  calc K ≤ M * V.card := hmain
    _ ≤ M * ((Tp + 1) * l + 1) := Nat.mul_le_mul_left M hVcard
    _ = ((Tp + 1) * l + 1) * M := by ring

end CollatzConjecture.MultiLevelEditCount
