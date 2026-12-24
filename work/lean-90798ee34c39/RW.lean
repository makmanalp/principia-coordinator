import Mathlib
import Collatz.Community.Ledger.TwoLevelWindowCycle

/-!
# Two-level cycles: the window count with realized digit lists

Rank model of `TwoLevelWindowCycle` (`Y (n+K) = 2 Y n`, `F (n+K) = 2 F n`,
`Y (r+S) = 3 Y r + F r` for `r < K`, `K ≤ S < 2K`, monotone `∂Y` on `[0, K]`).
`TwoLevelWindowCycle.window_cycle` counts the digit lists of retained endpoints by `3^n`. Here
the count is `P = #Dl`, the number of digit lists `m ↦ ∂F (back e (m+1))` (`m < n`) that retained
endpoints `e` actually realize (`window_realized`):

`K - n ≤ P · ((∂Y_K - ∂Y_0)/3^n + n + 1) + #{j < K : ∂Y_{j+1} = ∂Y_j}`.

The proof is the proof of `window_cycle` with the realized lists in place of `{-1,0,1}^n`.

**Sparse corollary** (`card_Dl_le`, `window_sparse`). If one level `v ∈ {1, 2}` is taken by at
most `N` ranks `r < K`, then `P ≤ 1 + 2nN`. A nonzero digit at a retained rank `b = back e (m+1)`
(`b ≤ K - 2`) needs `F b ≠ F (b+1)`, so `b` or `b + 1` is at level `v` (at most `2N` such `b`), and
`e = (b + (m+1) S) mod K` is fixed by `(m, b)` (`back_inv`).

Requested in n-32bd4190ab (Proposition W and family F2).
-/

namespace CollatzConjecture.TwoLevelRealizedWindow

open Finset TwoLevelOneSign TwoLevelWindowCycle

/-- The digit list of the endpoint `e`: `m ↦ ∂F (back e (m+1))`, `m < n`. -/
def digits (K S n : ℕ) (F : ℕ → ℤ) (e : ℕ) : Fin n → ℤ := fun m => dif F (back K S e (m + 1))

/-- The digit lists realized by retained endpoints. -/
def Dl (K S n : ℕ) (F : ℕ → ℤ) : Finset (Fin n → ℤ) := (retained K S n).image (digits K S n F)

theorem key_eq (K S n : ℕ) (F : ℕ → ℤ) (e : ℕ) :
    key K S n F e = digits K S n F e ∘ Fin.rev := by
  funext t
  have ht := t.isLt
  show dif F (back K S e (n - t)) = dif F (back K S e ((Fin.rev t : ℕ) + 1))
  rw [Fin.val_rev, show n - ((t : ℕ) + 1) + 1 = n - t by omega]

theorem card_image_key (K S n : ℕ) (F : ℕ → ℤ) :
    ((retained K S n).image (key K S n F)).card = (Dl K S n F).card := by
  have h : (retained K S n).image (key K S n F) =
      (Dl K S n F).image (fun d : Fin n → ℤ => d ∘ Fin.rev) := by
    rw [Dl, image_image]
    exact image_congr fun e _ => key_eq K S n F e
  rw [h]
  refine card_image_of_injective _ fun d d' hd => ?_
  funext i
  have := congrFun hd (Fin.rev i)
  simpa using this

/-- **The window count with realized digit lists.** -/
theorem window_realized {K S n : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) {Y F : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r)
    (hmono : ∀ i j, i ≤ j → j ≤ K → dif Y i ≤ dif Y j) :
    (K : ℤ) - n ≤ (Dl K S n F).card * ((dif Y K - dif Y 0) / 3 ^ n + (n + 1)) +
      ((range K).filter (fun j => dif Y (j + 1) = dif Y j)).card := by
  classical
  set R := retained K S n
  set p : ℕ → ℕ := fun i => ((range K).filter (fun j => cnt K S n j < i)).card with hp
  have hseg : ∀ i, ∀ e < K, (cnt K S n e < i ↔ e < p i) := by
    intro i e he
    constructor
    · intro hlt
      have : range (e + 1) ⊆ (range K).filter (fun j => cnt K S n j < i) := by
        intro j hj
        rw [mem_range] at hj
        exact mem_filter.2 ⟨mem_range.2 (by omega),
          lt_of_le_of_lt (cnt_mono (by omega)) hlt⟩
      have := card_le_card this
      simp only [card_range] at this
      simp only [hp]; omega
    · intro hlt
      by_contra hn
      push Not at hn
      have : (range K).filter (fun j => cnt K S n j < i) ⊆ range e := by
        intro j hj
        rw [mem_filter, mem_range] at hj
        rw [mem_range]
        by_contra hje
        push Not at hje
        have := cnt_mono (K := K) (S := S) (n := n) hje
        omega
      have := card_le_card this
      simp only [card_range] at this
      simp only [hp] at hlt; omega
  have hp0 : p 0 = 0 := by simp [hp]
  have hpr : p (n + 1) = K := by
    simp only [hp]
    rw [filter_true_of_mem (fun j _ => Nat.lt_succ_of_le cnt_le), card_range]
  have hpK : ∀ i, p i ≤ K := fun i => by
    simp only [hp]; exact le_trans (card_filter_le _ _) (by simp)
  have hpm : ∀ i, p i ≤ p (i + 1) := fun i => by
    simp only [hp]
    apply card_le_card
    intro j hj; rw [mem_filter] at hj ⊢; exact ⟨hj.1, by omega⟩
  have hR : ∀ e ∈ R, e < K := fun e he => retained_lt he
  have hm3 : (0 : ℤ) < 3 ^ n := by positivity
  have hwc := TwoLevelCount.window_count (r := n + 1) R (dif Y) (key K S n F)
    (R.image (key K S n F)) p (W := dif Y K - dif Y 0)
    hm3 hmono hR (fun e he => mem_image_of_mem _ he) hp0 hpr (fun i _ => hpm i)
    (fun i _ => hpK i) le_rfl (by
      intro i _ e he e' he' a1 a2 a3 a4 hk
      have c1 : cnt K S n e = i := by
        have x := (hseg i e (hR e he)).not.2 (by omega)
        have y := (hseg (i + 1) e (hR e he)).2 a2
        omega
      have c2 : cnt K S n e' = i := by
        have x := (hseg i e' (hR e' he')).not.2 (by omega)
        have y := (hseg (i + 1) e' (hR e' he')).2 a4
        omega
      rcases le_total e e' with hle | hle
      · have := residue hK h1 hS hYd hFd hrec hle (hR e' he') (c1.trans c2.symm) hk
        exact (Int.modEq_iff_dvd.2 (by rw [← neg_sub]; exact (dvd_neg).2 this))
      · have := residue hK h1 hS hYd hFd hrec hle (hR e he) (c2.trans c1.symm) hk.symm
        exact (Int.modEq_iff_dvd.2 this))
  rw [card_image_key] at hwc
  have hRc := retained_card (K := K) (S := S) (n := n)
  have hRc' : (K : ℤ) ≤ (R.card : ℤ) + n := by exact_mod_cast hRc
  push_cast at hwc
  linarith

/-! ## Sparse levels -/

theorem back_inv {K S : ℕ} (hS : S ≤ 2 * K) {e : ℕ} (he : e < K) (m : ℕ) :
    (back K S e m + m * S) % K = e := by
  unfold back
  rw [Nat.mod_add_mod]
  have : e + m * (2 * K - S) + m * S = e + K * (2 * m) := by
    rw [add_assoc, ← mul_add]; congr 1; rw [show 2 * K - S + S = 2 * K by omega]; ring
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]

/-- **Sparse levels.** If at most `N` ranks `r < K` have `F r = v` (`v ∈ {1, 2}`), at most
`1 + 2nN` digit lists are realized. -/
theorem card_Dl_le {K S n N : ℕ} (hK : 0 < K) (hS : S ≤ 2 * K) {F : ℕ → ℤ}
    (hF : ∀ r < K, F r = 1 ∨ F r = 2) {v : ℤ} (hv : v = 1 ∨ v = 2)
    (hN : ((range K).filter (fun r => F r = v)).card ≤ N) :
    (Dl K S n F).card ≤ 1 + 2 * n * N := by
  classical
  set Mi := (range K).filter (fun r => F r = v)
  set Sw := (range K).filter (fun b => b + 1 < K ∧ F b ≠ F (b + 1)) with hSw
  have hSwc : Sw.card ≤ 2 * N := by
    have hsub : Sw ⊆ Mi ∪ Mi.image (fun r => r - 1) := by
      intro b hb
      rw [hSw, mem_filter, mem_range] at hb
      obtain ⟨hbK, hb1, hne⟩ := hb
      have a := hF b hbK
      have c := hF (b + 1) hb1
      by_cases h : F b = v
      · exact mem_union_left _ (mem_filter.2 ⟨mem_range.2 hbK, h⟩)
      · have h' : F (b + 1) = v := by omega
        exact mem_union_right _ (mem_image.2 ⟨b + 1, mem_filter.2 ⟨mem_range.2 hb1, h'⟩, by omega⟩)
    calc Sw.card ≤ (Mi ∪ Mi.image (fun r => r - 1)).card := card_le_card hsub
      _ ≤ Mi.card + (Mi.image (fun r => r - 1)).card := card_union_le _ _
      _ ≤ Mi.card + Mi.card := by have := card_image_le (s := Mi) (f := fun r => r - 1); omega
      _ ≤ 2 * N := by omega
  set Rnz := (retained K S n).filter (fun e => digits K S n F e ≠ 0)
  have hDl : Dl K S n F ⊆ insert 0 (Rnz.image (digits K S n F)) := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := mem_image.1 hd
    by_cases h0 : digits K S n F e = 0
    · rw [h0]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.2 ⟨he, h0⟩))
  have hRnz : Rnz ⊆ ((range n) ×ˢ Sw).image (fun q => (q.2 + (q.1 + 1) * S) % K) := by
    intro e he
    obtain ⟨heR, hnz⟩ := mem_filter.1 he
    obtain ⟨m, hm⟩ := Function.ne_iff.1 hnz
    have hm' : dif F (back K S e (m + 1)) ≠ 0 := hm
    set b := back K S e ((m : ℕ) + 1)
    have hbK : b < K := back_lt hK e _
    have hbne := retained_back hK hS heR (m := (m : ℕ) + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    have hb1 : b + 1 < K := by omega
    have hFne : F b ≠ F (b + 1) := by
      intro h; apply hm'; unfold dif; rw [h]; ring
    refine mem_image.2 ⟨((m : ℕ), b), mem_product.2 ⟨mem_range.2 m.isLt, ?_⟩, ?_⟩
    · exact mem_filter.2 ⟨mem_range.2 hbK, hb1, hFne⟩
    · exact back_inv hS (retained_lt heR) _
  calc (Dl K S n F).card ≤ (insert 0 (Rnz.image (digits K S n F))).card := card_le_card hDl
    _ ≤ (Rnz.image (digits K S n F)).card + 1 := card_insert_le _ _
    _ ≤ Rnz.card + 1 := by have := card_image_le (s := Rnz) (f := digits K S n F); omega
    _ ≤ (((range n) ×ˢ Sw).image (fun q => (q.2 + (q.1 + 1) * S) % K)).card + 1 := by
        have := card_le_card hRnz; omega
    _ ≤ ((range n) ×ˢ Sw).card + 1 := by have := card_image_le (s := (range n) ×ˢ Sw)
                                            (f := fun q => (q.2 + (q.1 + 1) * S) % K); omega
    _ = n * Sw.card + 1 := by rw [card_product, card_range]
    _ ≤ n * (2 * N) + 1 := by have := Nat.mul_le_mul_left n hSwc; omega
    _ = 1 + 2 * n * N := by ring

/-- **The window count for a sparse level.** -/
theorem window_sparse {K S n N : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) {Y F : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hmono : ∀ i j, i ≤ j → j ≤ K → dif Y i ≤ dif Y j) {v : ℤ} (hv : v = 1 ∨ v = 2)
    (hN : ((range K).filter (fun r => F r = v)).card ≤ N) :
    (K : ℤ) - n ≤ (1 + 2 * n * N) * ((dif Y K - dif Y 0) / 3 ^ n + (n + 1)) +
      ((range K).filter (fun j => dif Y (j + 1) = dif Y j)).card := by
  have hw := window_realized (n := n) hK h1 hS hYd hFd hrec hmono
  have hc := card_Dl_le (S := S) (n := n) hK (by omega) hF hv hN
  have hW : 0 ≤ dif Y K - dif Y 0 := sub_nonneg.2 (hmono 0 K (Nat.zero_le _) le_rfl)
  have hq : 0 ≤ (dif Y K - dif Y 0) / 3 ^ n + (n + 1) :=
    add_nonneg (Int.ediv_nonneg hW (by positivity)) (by positivity)
  have hc' : ((Dl K S n F).card : ℤ) ≤ 1 + 2 * n * N := by exact_mod_cast hc
  have := mul_le_mul_of_nonneg_right hc' hq
  linarith

end CollatzConjecture.TwoLevelRealizedWindow
