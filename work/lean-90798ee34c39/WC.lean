import Mathlib
import Collatz.Community.Ledger.TwoLevelCount
import Collatz.Community.Ledger.TwoLevelOneSign

/-!
# Two-level cycles: the window count (*) on the rank model (part 29, §3)

Rank model as in `TwoLevelOneSign` (`Y (n+K) = 2 Y n`, `Y (r+S) = 3 Y r + F r` on ranks,
`F ∈ {1,2}`), with `K + 3 ≤ S < 2K`. The `m`-th predecessor of rank `e` under `T j = (j+S) mod K`
is `back e m = (e + m(2K - S)) mod K = (e - mS) mod K`; the step out of `back e (m+1)` has
`b = 2` exactly when `back e m < B = S - K` (`b_val`). The cut points are `cut m = mS mod K`
and `cnt e = #{1 ≤ m ≤ n : cut m ≤ e}`; equal `cnt` gives equal templates (`template`).
Retained endpoints avoid rank `K - 1` among `back e m`, `1 ≤ m ≤ n` (at most `n` dropped,
`retained_card`); their digit lists `c = ∂F` lie in `{-1,0,1}^n`, and equal templates and digit
lists give `D ≡ D' (mod 3^n)` (`TwoLevelWindow.endpoint_residue`). With monotone `D = ∂Y` on
`[0, K]` (`TwoLevelOneSign.two_level_convexity`) this is (*) without the seven-pair saving:
`K - n ≤ 3^n ((D_K - D_0)/3^n + n + 1) + #{j < K : E_j = 0}` (`window_cycle`).
-/

namespace CollatzConjecture.TwoLevelWindowCycle

open Finset TwoLevelOneSign

def back (K S e m : ℕ) : ℕ := (e + m * (2 * K - S)) % K

def cut (K S m : ℕ) : ℕ := m * S % K

def cnt (K S n e : ℕ) : ℕ := ((Icc 1 n).filter (fun m => cut K S m ≤ e)).card

theorem back_succ {K S : ℕ} (hS : S ≤ 2 * K) (e m : ℕ) :
    (back K S e (m + 1) + S) % K = back K S e m := by
  unfold back
  rw [Nat.mod_add_mod]
  have : e + (m + 1) * (2 * K - S) + S = e + m * (2 * K - S) + K * 2 := by
    rw [add_mul, one_mul]; omega
  rw [this, Nat.add_mul_mod_self_left]

theorem back_zero {K S e : ℕ} (he : e < K) : back K S e 0 = e := by
  unfold back; simp [Nat.mod_eq_of_lt he]

theorem back_lt {K S : ℕ} (hK : 0 < K) (e m : ℕ) : back K S e m < K := Nat.mod_lt _ hK

theorem cut_lt {K S : ℕ} (hK : 0 < K) (m : ℕ) : cut K S m < K := Nat.mod_lt _ hK

theorem two_cases {K q e : ℕ} (hK : 0 < K) (he : e < K) (hq : q < 2 * K) (hm : q % K = e) :
    q = e ∨ q = e + K := by
  have h1 := Nat.mod_add_div q K
  have h2 : q / K < 2 := (Nat.div_lt_iff_lt_mul hK).2 (by linarith)
  interval_cases h : q / K <;> omega

theorem decomp {K S : ℕ} (hK : 0 < K) (hS : S ≤ 2 * K) {e : ℕ} (he : e < K) (m : ℕ) :
    back K S e m + cut K S m = e ∨ back K S e m + cut K S m = e + K := by
  apply two_cases hK he (by have := back_lt (S := S) hK e m; have := cut_lt (S := S) hK m; omega)
  unfold back cut
  rw [Nat.add_mod_mod, Nat.mod_add_mod]
  have : e + m * (2 * K - S) + m * S = e + K * (2 * m) := by
    rw [add_assoc, ← mul_add]; congr 1; rw [show 2 * K - S + S = 2 * K by omega]; ring
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]

theorem cut_succ {K S : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) (m : ℕ) :
    cut K S (m + 1) = cut K S m + (S - K) ∨ cut K S (m + 1) + K = cut K S m + (S - K) := by
  have hq : (cut K S m + (S - K)) % K = cut K S (m + 1) := by
    unfold cut
    rw [← Nat.add_mod_right, show m * S % K + (S - K) + K = m * S % K + S by omega,
      Nat.mod_add_mod, add_mul, one_mul]
  have hc := cut_lt (S := S) hK m
  have hc1 := cut_lt (S := S) hK (m + 1)
  rcases two_cases (q := cut K S m + (S - K)) hK hc1 (by omega) hq with h | h <;> omega

theorem b_val {K S j : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) (hj : j < K) :
    ((j + S) / K = 2 ∧ (j + S) % K < S - K) ∨ ((j + S) / K = 1 ∧ S - K ≤ (j + S) % K) := by
  have e1 := Nat.mod_add_div (j + S) K
  have e2 : (j + S) / K < 3 := (Nat.div_lt_iff_lt_mul hK).2 (by omega)
  have e3 : 1 ≤ (j + S) / K := (Nat.le_div_iff_mul_le hK).2 (by omega)
  have e4 := Nat.mod_lt (j + S) hK
  interval_cases h : (j + S) / K <;> omega

theorem cnt_mono {K S n e e' : ℕ} (h : e ≤ e') : cnt K S n e ≤ cnt K S n e' := by
  unfold cnt
  apply card_le_card
  intro m hm
  rw [mem_filter] at hm ⊢
  exact ⟨hm.1, le_trans hm.2 h⟩

theorem cnt_le {K S n e : ℕ} : cnt K S n e ≤ n := by
  unfold cnt
  calc _ ≤ (Icc 1 n).card := card_filter_le _ _
    _ = n := by simp

theorem same_cut {K S n e e' : ℕ} (h : e ≤ e') (hc : cnt K S n e = cnt K S n e') {m : ℕ}
    (hm : m ∈ Icc 1 n) : (cut K S m ≤ e ↔ cut K S m ≤ e') := by
  have hsub : (Icc 1 n).filter (fun m => cut K S m ≤ e) ⊆
      (Icc 1 n).filter (fun m => cut K S m ≤ e') := by
    intro x hx; rw [mem_filter] at hx ⊢; exact ⟨hx.1, le_trans hx.2 h⟩
  have heq := eq_of_subset_of_card_le hsub (by unfold cnt at hc; omega)
  constructor
  · intro h1; exact le_trans h1 h
  · intro h1
    have : m ∈ (Icc 1 n).filter (fun m => cut K S m ≤ e') := mem_filter.2 ⟨hm, h1⟩
    rw [← heq] at this
    exact (mem_filter.1 this).2

/-- Equal cut counts give equal templates. -/
theorem template {K S n e e' : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K)
    (h : e ≤ e') (he' : e' < K) (hc : cnt K S n e = cnt K S n e') {m : ℕ} (hm : m < n) :
    (back K S e m < S - K ↔ back K S e' m < S - K) := by
  have he : e < K := by omega
  have hd := decomp (S := S) hK (by omega) he m
  have hd' := decomp (S := S) hK (by omega) he' m
  have hb := back_lt (S := S) hK e m
  have hb' := back_lt (S := S) hK e' m
  have hcm := cut_lt (S := S) hK m
  have hcm1 := cut_lt (S := S) hK (m + 1)
  have hcs := cut_succ hK h1 hS m
  have hA : cut K S m ≤ e ↔ cut K S m ≤ e' := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp [cut]
    · exact same_cut h hc (mem_Icc.2 ⟨h0, hm.le⟩)
  have hB : cut K S (m + 1) ≤ e ↔ cut K S (m + 1) ≤ e' :=
    same_cut h hc (mem_Icc.2 ⟨by omega, hm⟩)
  omega

/-- The rank relation for `D = ∂Y`. -/
theorem d_rel {K S : ℕ} (hK : 0 < K) {Y F : ℕ → ℤ} (hYd : ∀ n, Y (n + K) = 2 * Y n)
    (hFd : ∀ n, F (n + K) = 2 * F n) (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (r : ℕ) :
    2 ^ ((r + S) / K) * dif Y ((r + S) % K) = 3 * dif Y r + dif F r := by
  have := rank_rel (dif_dbl hYd) (dif_rec (rec_all hK hYd hFd hrec)) r
  unfold tr at this
  exact this

def key (K S n : ℕ) (F : ℕ → ℤ) (e : ℕ) : Fin n → ℤ := fun t => dif F (back K S e (n - t))

theorem residue {K S n : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) {Y F : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) {e e' : ℕ} (h : e ≤ e') (he' : e' < K)
    (hc : cnt K S n e = cnt K S n e') (hk : key K S n F e = key K S n F e') :
    (3 : ℤ) ^ n ∣ dif Y e - dif Y e' := by
  have he : e < K := by omega
  have hrel : ∀ x, ∀ t < n, 2 ^ ((back K S x (n - t) + S) / K) * dif Y (back K S x (n - (t + 1)))
      = 3 * dif Y (back K S x (n - t)) + dif F (back K S x (n - t)) := by
    intro x t ht
    have hnt : n - t = (n - (t + 1)) + 1 := by omega
    have := d_rel hK hYd hFd hrec (back K S x (n - t))
    rw [hnt, back_succ (K := K) (S := S) (by omega)] at this
    rw [hnt]; exact this
  have hres := TwoLevelWindow.endpoint_residue (n := n)
    (b := fun t => (back K S e (n - t) + S) / K)
    (D := fun t => dif Y (back K S e (n - t))) (D' := fun t => dif Y (back K S e' (n - t)))
    (c := fun t => dif F (back K S e (n - t))) (fun t ht => hrel e t ht) (by
      intro t ht
      have hb : (back K S e (n - t) + S) / K = (back K S e' (n - t) + S) / K := by
        have hnt : n - t = (n - (t + 1)) + 1 := by omega
        have ht2 := template hK h1 hS h he' hc (m := n - (t + 1)) (by omega)
        have v := b_val hK h1 hS (back_lt (S := S) hK e (n - t))
        have v' := b_val hK h1 hS (back_lt (S := S) hK e' (n - t))
        rw [hnt, back_succ (K := K) (S := S) (by omega)] at v v'
        rw [hnt]
        omega
      have hcd : dif F (back K S e (n - t)) = dif F (back K S e' (n - t)) :=
        congrFun hk ⟨t, ht⟩
      show 2 ^ ((back K S e (n - t) + S) / K) * dif Y (back K S e' (n - (t + 1))) =
        3 * dif Y (back K S e' (n - t)) + dif F (back K S e (n - t))
      rw [hb, hcd]
      exact hrel e' t ht) n le_rfl
  have h2 : (3 : ℤ) ^ n ∣ dif Y (back K S e (n - n)) - dif Y (back K S e' (n - n)) := hres
  rw [Nat.sub_self, back_zero he, back_zero he'] at h2
  exact h2

def retained (K S n : ℕ) : Finset ℕ :=
  range K \ (Icc 1 n).image (fun m => (K - 1 + cut K S m) % K)

theorem retained_lt {K S n e : ℕ} (he : e ∈ retained K S n) : e < K :=
  mem_range.1 (mem_sdiff.1 he).1

theorem retained_back {K S n e : ℕ} (hK : 0 < K) (hS : S ≤ 2 * K) (he : e ∈ retained K S n)
    {m : ℕ} (hm : m ∈ Icc 1 n) : back K S e m ≠ K - 1 := by
  intro hb
  have he' := retained_lt he
  apply (mem_sdiff.1 he).2
  apply mem_image.2 ⟨m, hm, ?_⟩
  rcases decomp hK hS he' m with h | h
  · rw [← hb, h, Nat.mod_eq_of_lt he']
  · rw [← hb, h, Nat.add_mod_right, Nat.mod_eq_of_lt he']

theorem retained_card {K S n : ℕ} : K ≤ (retained K S n).card + n := by
  have h1 := le_card_sdiff ((Icc 1 n).image (fun m => (K - 1 + cut K S m) % K)) (range K)
  have h2 := card_image_le (s := Icc 1 n) (f := fun m => (K - 1 + cut K S m) % K)
  simp only [card_range, Nat.card_Icc, Nat.add_sub_cancel] at h1 h2
  unfold retained
  omega

theorem key_mem {K S n : ℕ} (hK : 0 < K) (hS : S ≤ 2 * K) {F : ℕ → ℤ} (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    {e : ℕ} (he : e ∈ retained K S n) :
    key K S n F e ∈ Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ)) := by
  rw [Fintype.mem_piFinset]
  intro t
  have hr := retained_back hK hS he (m := n - t) (mem_Icc.2 ⟨by omega, by omega⟩)
  have hb := back_lt (S := S) hK e (n - t)
  have a := hF _ hb
  have b := hF (back K S e (n - t) + 1) (by omega)
  simp only [key, dif, mem_insert, mem_singleton]
  rcases a with a | a <;> rcases b with b | b <;> rw [a, b] <;> norm_num

/-- The window count (*) on the rank model, digit lists in `{-1,0,1}^n`. -/
theorem window_cycle {K S n : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) {Y F : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hmono : ∀ i j, i ≤ j → j ≤ K → dif Y i ≤ dif Y j) :
    (K : ℤ) - n ≤ 3 ^ n * ((dif Y K - dif Y 0) / 3 ^ n + (n + 1)) +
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
      push_neg at hn
      have : (range K).filter (fun j => cnt K S n j < i) ⊆ range e := by
        intro j hj
        rw [mem_filter, mem_range] at hj
        rw [mem_range]
        by_contra hje
        push_neg at hje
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
    (Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ))) p (W := dif Y K - dif Y 0)
    hm3 hmono hR (fun e he => key_mem hK (by omega) hF he) hp0 hpr (fun i _ => hpm i)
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
  have hcard : (Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ))).card = 3 ^ n := by
    rw [Fintype.card_piFinset]; simp
  rw [hcard] at hwc
  have hRc := retained_card (K := K) (S := S) (n := n)
  have hRc' : (K : ℤ) ≤ (R.card : ℤ) + n := by exact_mod_cast hRc
  push_cast at hwc
  linarith

end CollatzConjecture.TwoLevelWindowCycle
