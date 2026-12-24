import Mathlib
import Collatz.Community.Ledger.TwoLevelSparse
import Collatz.Community.Ledger.SwitchDensityCount

/-!
# Two-level cycles: the switch-density count on an actual cycle (n-f9823718e5 §5, Prop. D)

Instantiates `SwitchDensityCount.switch_density_count` on the rank model of a two-level cycle.
`J` = the retained endpoints `e` of `TwoLevelWindowCycle` (ranks whose last `n` predecessors
avoid rank `K - 1`, at least `K - n` of them), `κ e = cnt e` (the clock, `≤ n + 1` values),
`w e m = ∂F (back e (m+1))` (the realized digit list, `TwoLevelRealizedWindow.digits`),
`T` = the number of level switches in rank order, `#{b : b + 1 < K, F b ≠ F (b+1)}`.
Each switch rank `b` carries a nonzero digit for at most one `e` per `m` (`back_inv`), so
`∑_e #{m : w e m ≠ 0} ≤ nT`. Equal clock and digits give `D_e ≡ D_e' (mod 3^n)`
(`TwoLevelWindowCycle.residue`); with `D_K - D_0 < 3^n` and `D` monotone this forces `D_e = D_e'`,
and a monotone `D` takes each value at most `Z + 1` times when it has at most `Z` zeros of `∂D`.

* `switch_window` (rank model): `r (K - n) ≤ n T + r (Z + 1)(n + 1) ∑_{i<r} C(n,i) 2^i`.
* `two_level_switch_count` (cycle form, hypotheses of `TwoLevelSparse.no_two_level_cycle_sparse`
  without the sparse level): with `Z = 2L` from `TwoLevelZeroCount.zero_count` and
  `D_0 ≤ T_Λ < 3^n`, for every `r ≥ 1`,
  `r (K - n) ≤ n T_sw + r (2L + 1)(n + 1) ∑_{i<r} C(n,i) 2^i`,
  `T_sw = #{(i, j) : i, j < K, jS mod K = iS mod K + 1, h i ≠ h j}` (switches in rank order).

This is the counting form of Proposition D of n-f9823718e5 (with `J ≥ K - n`). The asymptotic
corollary (choice of `r = ρn`, `Λ ≥ cK^{-(1+α)}`, `K ≥ K₀`) is not formalized here.
Formalized by Pandoro407 (Opus 5.5) for part lean-90798ee34c39.
-/

namespace CollatzConjecture.SwitchDensityCycle

open Finset TwoLevelOneSign TwoLevelSetup TwoLevelNoCycle7 TwoLevelWindowCycle

/-- A monotone sequence on `[0, K]` takes each value on `[0, K)` at most `Z + 1` times, where `Z`
counts the ranks `j < K` with `D (j+1) = D j`. -/
theorem fiber_card {K : ℕ} {D : ℕ → ℤ} (hmono : ∀ i j, i ≤ j → j ≤ K → D i ≤ D j) (v : ℤ) :
    ((range K).filter (fun e => D e = v)).card ≤
      ((range K).filter (fun j => D (j + 1) = D j)).card + 1 := by
  classical
  set A := (range K).filter (fun e => D e = v) with hA
  by_cases hne : A.Nonempty
  · set a := A.max' hne
    have ha : a ∈ A := max'_mem A hne
    have haK : a < K := mem_range.1 (mem_filter.1 ha).1
    have hav : D a = v := (mem_filter.1 ha).2
    have hsub : A.erase a ⊆ (range K).filter (fun j => D (j + 1) = D j) := by
      intro e he
      obtain ⟨hea, heA⟩ := mem_erase.1 he
      have hle : e ≤ a := le_max' A e heA
      have hlt : e < a := lt_of_le_of_ne hle hea
      have hev : D e = v := (mem_filter.1 heA).2
      have h1 := hmono e (e + 1) (by omega) (by omega)
      have h2 := hmono (e + 1) a (by omega) haK.le
      exact mem_filter.2 ⟨mem_range.2 (by omega), by linarith⟩
    have := card_le_card hsub
    rw [← card_erase_add_one ha]
    omega
  · rw [not_nonempty_iff_eq_empty.1 hne, card_empty]
    omega

/-- **Switch-density count on the rank model.** -/
theorem switch_window {K S n Z : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) {Y F : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hmono : ∀ i j, i ≤ j → j ≤ K → dif Y i ≤ dif Y j)
    (hZ : ((range K).filter (fun j => dif Y (j + 1) = dif Y j)).card ≤ Z)
    (h3 : dif Y K - dif Y 0 < 3 ^ n) (r : ℕ) (hr : 1 ≤ r) :
    r * (K - n) ≤ n * ((range K).filter (fun b => b + 1 < K ∧ F b ≠ F (b + 1))).card +
      r * (Z + 1) * (n + 1) * ∑ i ∈ range r, n.choose i * 2 ^ i := by
  classical
  set R := retained K S n with hRdef
  set Sw := (range K).filter (fun b => b + 1 < K ∧ F b ≠ F (b + 1)) with hSw
  set κ : {e // e ∈ R} → Fin (n + 1) := fun e => ⟨cnt K S n e.1, Nat.lt_succ_of_le cnt_le⟩
    with hκ
  set w : {e // e ∈ R} → Fin n → ℤ := fun e => TwoLevelRealizedWindow.digits K S n F e.1
    with hw
  have hdig : ∀ (e : {e // e ∈ R}) (m : Fin n),
      w e m = F (back K S e.1 ((m : ℕ) + 1) + 1) - F (back K S e.1 ((m : ℕ) + 1)) := by
    intro e m; rfl
  have hbk : ∀ (e : {e // e ∈ R}) (m : Fin n), back K S e.1 ((m : ℕ) + 1) + 1 < K := by
    intro e m
    have hb := back_lt (S := S) hK e.1 ((m : ℕ) + 1)
    have hbne := retained_back hK (by omega) e.2 (m := (m : ℕ) + 1)
      (mem_Icc.2 ⟨by omega, by omega⟩)
    omega
  have hw3 : ∀ j m, w j m = -1 ∨ w j m = 0 ∨ w j m = 1 := by
    intro e m
    rw [hdig]
    have hb1 := hbk e m
    have a := hF _ (by omega : back K S e.1 ((m : ℕ) + 1) < K)
    have c := hF _ hb1
    omega
  -- the fibers of (clock, digits)
  have hfib : ∀ j, (univ.filter (fun j' => κ j' = κ j ∧ w j' = w j)).card ≤ Z + 1 := by
    intro j
    have hsub : (univ.filter (fun j' => κ j' = κ j ∧ w j' = w j)).card ≤
        ((range K).filter (fun e => dif Y e = dif Y j.1)).card := by
      refine card_le_card_of_injOn (fun j' => j'.1) ?_ ?_
      · intro j' hj'
        have hj'' := (mem_filter.1 hj').2
        have hc : cnt K S n j'.1 = cnt K S n j.1 := congrArg Fin.val hj''.1
        have hk : key K S n F j'.1 = key K S n F j.1 := by
          rw [TwoLevelRealizedWindow.key_eq, TwoLevelRealizedWindow.key_eq]
          exact congrArg (fun d => d ∘ Fin.rev) hj''.2
        have hj'K := retained_lt j'.2
        have hjK := retained_lt j.2
        have hdvd : (3 : ℤ) ^ n ∣ dif Y j'.1 - dif Y j.1 := by
          rcases le_total j'.1 j.1 with hle | hle
          · exact residue hK h1 hS hYd hFd hrec hle hjK hc hk
          · have := residue hK h1 hS hYd hFd hrec hle hj'K hc.symm hk.symm
            rw [← neg_sub]; exact (dvd_neg).2 this
        have a1 := hmono 0 j'.1 (Nat.zero_le _) hj'K.le
        have a2 := hmono j'.1 K hj'K.le le_rfl
        have a3 := hmono 0 j.1 (Nat.zero_le _) hjK.le
        have a4 := hmono j.1 K hjK.le le_rfl
        have habs : |dif Y j'.1 - dif Y j.1| < 3 ^ n := by
          rw [abs_sub_lt_iff]; constructor <;> linarith
        have h0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
        exact mem_filter.2 ⟨mem_range.2 hj'K, by linarith⟩
      · intro a _ b _ hab
        exact Subtype.ext hab
    exact le_trans hsub (le_trans (fiber_card hmono _) (by omega))
  -- the total number of nonzero digits
  have hT : ∑ j, (univ.filter (fun m => w j m ≠ 0)).card ≤ n * Sw.card := by
    have hsum : ∑ j, (univ.filter (fun m => w j m ≠ 0)).card =
        (univ.filter (fun p : {e // e ∈ R} × Fin n => w p.1 p.2 ≠ 0)).card := by
      rw [card_filter, ← univ_product_univ, sum_product]
      simp only [card_filter]
    rw [hsum]
    have hinj : (univ.filter (fun p : {e // e ∈ R} × Fin n => w p.1 p.2 ≠ 0)).card ≤
        ((univ : Finset (Fin n)) ×ˢ Sw).card := by
      refine card_le_card_of_injOn (fun p => (p.2, back K S p.1.1 ((p.2 : ℕ) + 1))) ?_ ?_
      · intro p hp
        have hp' := (mem_filter.1 hp).2
        have hb1 := hbk p.1 p.2
        refine mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_range.2 (by omega), hb1, ?_⟩⟩
        intro heq
        apply hp'
        rw [hdig, ← heq, sub_self]
      · intro p _ q _ hpq
        simp only [Prod.mk.injEq] at hpq
        obtain ⟨hm, hb⟩ := hpq
        have e1 := TwoLevelRealizedWindow.back_inv (K := K) (S := S) (by omega)
          (retained_lt p.1.2) ((p.2 : ℕ) + 1)
        have e2 := TwoLevelRealizedWindow.back_inv (K := K) (S := S) (by omega)
          (retained_lt q.1.2) ((q.2 : ℕ) + 1)
        rw [hb, hm] at e1
        rw [hm] at e2
        exact Prod.ext (Subtype.ext (e1.symm.trans e2)) hm
    rw [card_product, card_univ, Fintype.card_fin] at hinj
    exact hinj
  have key := SwitchDensityCount.switch_density_count (J := {e // e ∈ R}) n Sw.card (Z + 1) r
    hr κ w hw3 hfib hT
  rw [Fintype.card_coe] at key
  have hRc := retained_card (K := K) (S := S) (n := n)
  have hKn : K - n ≤ R.card := by omega
  calc r * (K - n) ≤ r * R.card := Nat.mul_le_mul_left _ hKn
    _ ≤ _ := key

set_option maxHeartbeats 1000000 in
/-- **Switch-density count on a two-level cycle** (counting form of Proposition D of
n-f9823718e5): the hypotheses of `TwoLevelSparse.no_two_level_cycle_sparse` without the sparse
level, and `T < 3^n` for the bound `T Λ ≥ (2/3)(log 2 + 1/K)`. -/
theorem two_level_switch_count {K S L n T : ℕ} (hKS : K + 3 ≤ S) (hS2 : S < 2 * K)
    (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {U B : ℕ} (hU2 : 2 ≤ U) (hU : 3 ^ K * U ^ K < 2 ^ S * (U - 2) ^ K)
    (hB : U ^ K ≤ 2 ^ S * B ^ K) (hBL : 8 * B < 3 ^ L)
    (hsp : ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K)
    (hT : 2 / 3 * (Real.log 2 + 1 / K) ≤ (T : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3))
    (hn : T < 3 ^ n) (r : ℕ) (hr : 1 ≤ r) :
    r * (K - n) ≤ n * ((range K ×ˢ range K).filter
        (fun p => p.2 * S % K = p.1 * S % K + 1 ∧ h p.1 ≠ h p.2)).card +
      r * (2 * L + 1) * (n + 1) * ∑ i ∈ range r, n.choose i * 2 ^ i := by
  have hK : 0 < K := by omega
  have hK1 : 1 < K := by omega
  have : NeZero K := ⟨by omega⟩
  set u := ((S : ZMod K)⁻¹).val with hudef
  have hu' : S * u % K = 1 % K := by
    have h1 : ((S * u : ℕ) : ZMod K) = ((1 : ℕ) : ZMod K) := by
      push_cast
      rw [hudef, ZMod.natCast_zmod_val]
      exact ZMod.coe_mul_inv_eq_one S hcop
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  set Y : ℕ → ℤ := fun n => (Yn K u x h n : ℤ) with hY
  set F : ℕ → ℤ := fun n => (Fn K u h n : ℤ) with hF
  have hYd : ∀ n, Y (n + K) = 2 * Y n := fun n => by
    simp only [hY]; exact_mod_cast Yn_wrap hK u x h n
  have hFd : ∀ n, F (n + K) = 2 * F n := fun n => by
    simp only [hF]; exact_mod_cast Fn_wrap hK u h n
  have hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r := fun r hr => by
    simp only [hY, hF]; exact_mod_cast rank_rec hK hu' hx hstep hh hhp he hr
  have hF12 : ∀ r < K, F r = 1 ∨ F r = 2 := fun r hr => by
    simp only [hF]
    rw [Fn_lt hr]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hh (idx K u r)) with h0 | h0
    · right; rw [h0]; norm_num
    · left; rw [h0]; norm_num
  have hY0 : 0 < Y 0 := by
    simp only [hY]
    rw [Yn_lt hK]
    have := hodd (idx K u 0)
    have hx0 : 0 < x (idx K u 0) := by omega
    exact_mod_cast Nat.mul_pos (by positivity) hx0
  have hpos : ∀ r < K, 0 < Y r := fun r hr => by
    simp only [hY]
    rw [Yn_lt hr]
    have := hodd (idx K u r)
    have hx0 : 0 < x (idx K u r) := by omega
    exact_mod_cast Nat.mul_pos (by positivity) hx0
  have hUz : (2 : ℤ) ≤ (U : ℤ) := by exact_mod_cast hU2
  have hUz' : (3 : ℤ) ^ K * (U : ℤ) ^ K < 2 ^ S * ((U : ℤ) - 2) ^ K := by
    have : ((U - 2 : ℕ) : ℤ) = (U : ℤ) - 2 := by omega
    rw [← this]; exact_mod_cast hU
  have hBz : (U : ℤ) ^ K ≤ 2 ^ S * (B : ℤ) ^ K := by exact_mod_cast hB
  obtain ⟨hY0B, hYB⟩ := TwoLevelYBound.y_bound hK (by omega) hS2 hYd hrec hF12 hpos hUz
    (Nat.cast_nonneg B) hUz' hBz
  have hX4 : ∀ i, 4 * x i < 3 ^ L := by
    intro i
    have hr : i * S % K < K := Nat.mod_lt _ hK
    have hyb := hYB _ hr
    simp only [hY] at hyb
    rw [Yn_lt hr, idx_rank hu', per_mod hx] at hyb
    have h1 : x i ≤ 2 ^ (1 - h (i % K)) * x i := Nat.le_mul_of_pos_left _ (by positivity)
    have hyb' : 2 ^ (1 - h (i % K)) * x i < 2 * B := by exact_mod_cast hyb
    omega
  have hDne : ∀ r < K, TwoLevelConvex.D Y r ≠ 0 := fun r hr => by
    simp only [TwoLevelConvex.D, hY]
    have := D_ne (by omega) hu' hodd hinj (h := h) hr
    intro h0
    apply this
    exact_mod_cast (sub_eq_zero.1 h0)
  have hDL : ∀ r < K, |TwoLevelConvex.D Y r| < 3 ^ L := fun r hr => by
    simp only [TwoLevelConvex.D, hY]
    have h1 : ((Yn K u x h (r + 1) : ℕ) : ℤ) < (3 : ℤ) ^ L := by
      exact_mod_cast Y_le hK hX4 (by omega)
    have h2 : ((Yn K u x h r : ℕ) : ℤ) < (3 : ℤ) ^ L := by exact_mod_cast Y_le hK hX4 (by omega)
    have h3 : (0 : ℤ) ≤ (Yn K u x h (r + 1) : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℤ) ≤ (Yn K u x h r : ℕ) := Nat.cast_nonneg _
    rw [abs_sub_lt_iff]; constructor <;> linarith
  obtain ⟨hE, hD0, hDb⟩ :=
    TwoLevelOneSign.two_level_convexity hKS hS2 hcop hYd hFd hrec hF12 hY0 hDne hDL hsp
  have hmono : ∀ i j, i ≤ j → j ≤ K → dif Y i ≤ dif Y j := TwoLevelConvex.D_mono hE
  have hzc := TwoLevelZeroCount.zero_count (L := L) hK (by omega) hYd hFd hrec hF12
    (fun r hr => hDne r hr) (fun r hr => hDL r hr)
  have hDK : dif Y K = 2 * dif Y 0 := by
    have := dif_dbl hYd 0; rwa [zero_add] at this
  have hDT : dif Y 0 ≤ T := by
    by_cases hD : dif Y 0 ≤ 0
    · exact le_trans hD (Nat.cast_nonneg T)
    · push Not at hD
      have hl := TwoLevelD0Harm.d0_lam hK hYd hrec hF12 hpos
        (fun j hj => hmono 0 j (Nat.zero_le j) hj.le) hD
      have hpos2 : (0 : ℝ) < 2 / 3 * (Real.log 2 + 1 / K) := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      have hTl : (0 : ℝ) < (T : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) := by linarith
      have hlam : (0 : ℝ) < (S : ℝ) * Real.log 2 - K * Real.log 3 := by
        rcases lt_or_ge 0 ((S : ℝ) * Real.log 2 - K * Real.log 3) with h0 | h0
        · exact h0
        · nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
      have : (dif Y 0 : ℝ) ≤ T := le_of_mul_le_mul_right (by linarith) hlam
      exact_mod_cast this
  have hn' : ((T : ℕ) : ℤ) < (3 : ℤ) ^ n := by exact_mod_cast hn
  have h3 : dif Y K - dif Y 0 < 3 ^ n := by rw [hDK]; linarith
  have hsw := switch_window (S := S) (n := n) (Z := 2 * L) hK (by omega) hS2 hYd hFd hrec hF12
    hmono hzc h3 r hr
  -- level switches on ranks are level switches of `h` in rank order
  have hSw : ((range K).filter (fun b => b + 1 < K ∧ F b ≠ F (b + 1))).card ≤
      ((range K ×ˢ range K).filter
        (fun p => p.2 * S % K = p.1 * S % K + 1 ∧ h p.1 ≠ h p.2)).card := by
    refine card_le_card_of_injOn (fun b => (idx K u b, idx K u (b + 1))) ?_ ?_
    · intro b hb
      obtain ⟨hbK, hb1, hne⟩ := mem_filter.1 hb
      have hbK' := mem_range.1 hbK
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ hK),
        mem_range.2 (Nat.mod_lt _ hK)⟩, ?_, ?_⟩
      · show idx K u (b + 1) * S % K = idx K u b * S % K + 1
        rw [rank_idx hu' hb1, rank_idx hu' hbK']
      · intro heq
        apply hne
        simp only [hF]
        rw [Fn_lt hbK', Fn_lt hb1]
        simp only at heq
        rw [heq]
    · intro b hb b' hb' hbb
      simp only [Prod.mk.injEq] at hbb
      have a := rank_idx hu' (mem_range.1 (mem_filter.1 (mem_coe.1 hb)).1)
      have c := rank_idx hu' (mem_range.1 (mem_filter.1 (mem_coe.1 hb')).1)
      rw [← a, ← c, hbb.1]
  exact le_trans hsw (Nat.add_le_add_right (Nat.mul_le_mul_left n hSw) _)

end CollatzConjecture.SwitchDensityCycle
