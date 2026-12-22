import Collatz.Community.Ledger.AffineCriterionSteer
import Collatz.Community.Ledger.HartLeafCoeffBounds

/-!
# Hart leaf forms (13), part (b): a leaf-indexed steering guarantee

Source: @matthewhart, "A square-root test for every affine pair" (16 Dec, linked from
n-68676185e9), Part II §6, the leaf forms (13) and the charging of survivors; line check
n-4f83b66f7d (Pandoro302). Formalized by Pandoro323 (@mali's coordinator), backlog #501 lemma
L4(b); plan in work/p321-hart-transfer/PLAN.md. Coefficient bounds: HartLeafCoeffBounds (L4(a)).

The landed `SteeringGuarantee` (AffineCriterionBase / AffineCriterionSteer, @uimspeedrun) only
counts the surviving (unmerged) residue classes, via the term `C_surv η^J (X + H)`. Hart's Part II
charges survivors back to the adjacent series, which needs the leaves themselves. This file keeps
them:

* `leaf_class`: every `x` lies in its leaf progression `x = r + M^J (a mod 2^t) + M^J 2^t z`
  with `z = leafParam J x` and `t = leafBits J (x mod H) ≤ L₁ J`.
* `change_implies_charged_or_arm`: an adjacent change `g x ≠ g (x+1)` on `[X, 2X)` is either
  charged to a `(P, Q)`-discrepancy in `[X / C_map^J, X C_map^J]` by a division (as in the landed
  `merged_change_implies_charged_discrep`, whose proof is reused here with the merged hypothesis
  dropped), or the two leaf arms `w^J 3^{e₀} z + c₀`, `w^J 3^{e₁} z + c₁` (`ArmState.eval₀/eval₁`)
  have different labels and both lie in `[X / A^J, 2 X A^J]`.
* `adj_card_le_leaf`: the counting form: adjacent changes on `[X, 2X)` are at most the alive
  leaves whose arms differ in label (and lie at scale `X A^{±J}`) plus `2 J H` times the
  discrepancies.
* `LeafSteeringGuarantee`, `exists_leafSteeringGuarantee`: the bundled interface, with leaf forms,
  the coefficient bounds `≤ 2^{C₂(1+J)}` (Hart's (13)), the survival count `C_surv η^J H`, and
  the leaf-indexed adjacent bound, for every pair with `P.norm ≠ Q.norm`.

This does not prove `HartOrientTransfer` and does not prove Collatz.
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

namespace SteerParams

variable {P Q : AffineForm} (sp : SteerParams P Q)

/-- The leaf state of residue class `h` (mod `H = M^J 2^{L₁ J}`) after `J` blocks. -/
def leafState (J h : ℕ) : ArmState :=
  sp.runBlocks J J (sp.initState J (h % sp.D.M ^ J)) (h / sp.D.M ^ J)

/-- Bits of the class consumed by the `J` blocks (the `t` of the leaf progression). -/
def leafBits (J h : ℕ) : ℕ :=
  (sp.trackBlocks J J (sp.initState J (h % sp.D.M ^ J)) (h / sp.D.M ^ J) 0).2.2

/-- Unread high part of the class bits after the `J` blocks. -/
def leafRest (J h : ℕ) : ℕ :=
  (sp.trackBlocks J J (sp.initState J (h % sp.D.M ^ J)) (h / sp.D.M ^ J) 0).2.1

/-- The leaf parameter `z` of `x`: the arms of `x` are `eval₀/eval₁` of the leaf state at `z`. -/
def leafParam (J x : ℕ) : ℤ :=
  ((sp.leafRest J (x % (sp.D.M ^ J * 2 ^ (sp.L₁ * J))) : ℕ) : ℤ) +
    ((2 ^ (sp.L₁ * J - sp.leafBits J (x % (sp.D.M ^ J * 2 ^ (sp.L₁ * J)))) : ℕ) : ℤ) *
      ((x / (sp.D.M ^ J * 2 ^ (sp.L₁ * J)) : ℕ) : ℤ)

/-- **Charged or arm discrepancy.** Hart Part II §6: for `x ∈ [X, 2X)` above the cutoff with
`g x ≠ g (x + 1)`, either a division at some block `m < J` is charged to a `(P, Q)`-discrepancy
in `[lo, hi]`, or the two arms of the leaf of `x` at `z = leafParam J x` differ in label and lie
in `[X / A^J, 2 X A^J]`. The proof is the landed `merged_change_implies_charged_discrep`
(AffineCriterionSteer, @uimspeedrun) with the merged hypothesis dropped. -/
theorem change_implies_charged_or_arm {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    {J : ℕ} (hJ : 1 ≤ J) {X : ℕ}
    (hX : ((D₀ + 1 : ℕ) : ℝ) * sp.C_map ^ (2 * J) ≤ (X : ℝ))
    {x : ℕ} (hx_lo : X ≤ x) (hx_hi : x < 2 * X) (hchg : g x ≠ g (x + 1)) :
    let H := sp.D.M ^ J * 2 ^ (sp.L₁ * J)
    let lo := Nat.floor ((X : ℝ) / sp.C_map ^ J)
    let hi := Nat.ceil ((X : ℝ) * sp.C_map ^ J)
    (∃ m ∈ Finset.range J, ∃ side : Bool,
      sp.divHappens J (x % H) m = true ∧
      0 ≤ sp.chargeInt J (x % H) m side (x / H) ∧
      sp.chargeArg J (x % H) m side (x / H) ∈
        (Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))) ∨
    (g ((sp.leafState J (x % H)).eval₀ sp.D.red.Q₁.a J (sp.leafParam J x)).toNat ≠
        g ((sp.leafState J (x % H)).eval₁ sp.D.red.Q₁.a J (sp.leafParam J x)).toNat ∧
      ((X : ℝ) / (sp.A_blk : ℝ) ^ J ≤
          ((sp.leafState J (x % H)).eval₀ sp.D.red.Q₁.a J (sp.leafParam J x) : ℝ) ∧
        ((sp.leafState J (x % H)).eval₀ sp.D.red.Q₁.a J (sp.leafParam J x) : ℝ) ≤
          2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J) ∧
      ((X : ℝ) / (sp.A_blk : ℝ) ^ J ≤
          ((sp.leafState J (x % H)).eval₁ sp.D.red.Q₁.a J (sp.leafParam J x) : ℝ) ∧
        ((sp.leafState J (x % H)).eval₁ sp.D.red.Q₁.a J (sp.leafParam J x) : ℝ) ≤
          2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J)) := by
  dsimp only
  set MJ := sp.D.M ^ J
  set N := sp.L₁ * J
  set H := MJ * 2 ^ N
  set h_res := x % H
  set q := x / H
  set r := h_res % MJ
  set a := h_res / MJ
  have hr_eq : r = x % MJ := Nat.mod_mod_of_dvd x (dvd_mul_right MJ (2 ^ N))
  have ha_eq : a = (x / MJ) % 2 ^ N := by
    dsimp [a, h_res, H]
    exact Nat.mod_mul_right_div_self x MJ (2 ^ N)
  have hApos : (0 : ℝ) < (sp.A_blk : ℝ) := by
    exact_mod_cast (show 0 < sp.A_blk by have := sp.A_blk_ge; omega)
  have hAge1 : (1 : ℝ) ≤ (sp.A_blk : ℝ) := by
    exact_mod_cast (show 1 ≤ sp.A_blk by have := sp.A_blk_ge; omega)
  have hKcon_ge : (10 : ℝ) ≤ (sp.K_const : ℝ) := by
    exact_mod_cast (show 10 ≤ sp.K_const by unfold K_const; omega)
  have hKprod_ge1 : (1 : ℝ) ≤ (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by
    linarith [sp.K_prod_ge_const]
  have hX_div_A := sp.scale_X_div_A hJ hX
  have hD1_prod_ge : ((D₀ + 1 : ℕ) : ℝ) ≤
      ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by
    calc ((D₀ + 1 : ℕ) : ℝ)
        = ((D₀ + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((D₀ + 1 : ℕ) : ℝ) * ((sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) :=
          mul_le_mul_of_nonneg_left hKprod_ge1 (Nat.cast_nonneg _)
      _ = ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by ring
  let yAt (m : ℕ) : ℤ :=
    let res := sp.trackBlocks J m (sp.initState J r) a 0
    ((res.2.1 : ℕ) : ℤ) + ((2 ^ (N - res.2.2) : ℕ) : ℤ) * (q : ℤ)
  have hy0_eval : (sp.initState J r).eval₀ sp.D.red.Q₁.a J (yAt 0) = (x : ℤ) ∧
      (sp.initState J r).eval₁ sp.D.red.Q₁.a J (yAt 0) = (x + 1 : ℤ) := by
    have hMJ_eq : sp.D.red.Q₁.a ^ J * 3 ^ (sp.D.j * J) = MJ := by
      dsimp [MJ]; rw [sp.D.hM_def, mul_pow, pow_mul, mul_comm]
    have hy0_eq : yAt 0 = ((x / MJ : ℕ) : ℤ) := by
      change ((a : ℕ) : ℤ) + ((2 ^ (N - 0) : ℕ) : ℤ) * (q : ℤ) = ((x / MJ : ℕ) : ℤ)
      rw [Nat.sub_zero, ha_eq]
      have hdiv : x / MJ = (x / MJ) % 2 ^ N + 2 ^ N * q := by
        dsimp [q, H]
        rw [← Nat.div_div_eq_div_mul, add_comm]
        exact (Nat.div_add_mod (x / MJ) (2 ^ N)).symm
      exact_mod_cast hdiv.symm
    have hmod_add : (MJ : ℤ) * ((x / MJ : ℕ) : ℤ) + (r : ℤ) = (x : ℤ) := by
      rw [hr_eq]; exact_mod_cast Nat.div_add_mod x MJ
    unfold initState ArmState.eval₀ ArmState.eval₁
    dsimp only
    rw [hMJ_eq, hy0_eq]
    constructor <;> linarith
  have htrack_inv : ∀ m ≤ J,
      let st_m := (sp.trackBlocks J m (sp.initState J r) a 0).1
      ((X : ℝ) / (sp.A_blk : ℝ) ^ m ≤ (st_m.eval₀ sp.D.red.Q₁.a J (yAt m) : ℝ) ∧
       (st_m.eval₀ sp.D.red.Q₁.a J (yAt m) : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m) ∧
      ((X : ℝ) / (sp.A_blk : ℝ) ^ m ≤ (st_m.eval₁ sp.D.red.Q₁.a J (yAt m) : ℝ) ∧
       (st_m.eval₁ sp.D.red.Q₁.a J (yAt m) : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m) ∧
      ((∀ m' < m, sp.divHappens J h_res m' = true →
          g (sp.divInputZ J h_res m' q).toNat =
            g (((sp.divInputZ J h_res m' q - sp.D.b₀) / (3 : ℤ) ^ sp.D.j).toNat)) →
        g x = g (st_m.eval₀ sp.D.red.Q₁.a J (yAt m)).toNat ∧
        g (x + 1) = g (st_m.eval₁ sp.D.red.Q₁.a J (yAt m)).toNat) := by
    intro m
    induction m with
    | zero =>
      intro _
      dsimp only [trackBlocks]
      rw [hy0_eval.1, hy0_eval.2]
      have hxR_lo : (X : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_lo
      have hxR_hi : (x : ℝ) + 1 ≤ 2 * (X : ℝ) := by exact_mod_cast (show x + 1 ≤ 2 * X by omega)
      refine ⟨⟨by simpa using hxR_lo, by simpa using (by linarith : (x : ℝ) ≤ 2 * (X : ℝ))⟩,
        ⟨by simpa using (by linarith : (X : ℝ) ≤ (x : ℝ) + 1), by simpa using hxR_hi⟩,
        fun _ => by simp⟩
    | succ m ih =>
      intro hm_le
      dsimp only
      obtain ⟨hz0_b, hz1_b, hlab_m⟩ := ih (by omega)
      set res := sp.trackBlocks J m (sp.initState J r) a 0
      set st_m := res.1
      set a_m := res.2.1
      set t_m := res.2.2
      set L := sp.oneBlockLen st_m
      have hstep := sp.trackBlocks_step J m (sp.initState J r) a 0
      have hbits_m : t_m ≤ sp.L₁ * m := by
        simpa [t_m, res, Nat.zero_add] using sp.trackBlocks_bits_le J m (sp.initState J r) a 0
      have hL_le : L ≤ sp.L₁ := sp.oneBlockLen_le st_m
      have hbits_next : t_m + L ≤ N := by
        have h1 : sp.L₁ * m + sp.L₁ = sp.L₁ * (m + 1) := (Nat.mul_succ _ _).symm
        have h2 : sp.L₁ * (m + 1) ≤ sp.L₁ * J := Nat.mul_le_mul_left sp.L₁ hm_le
        omega
      have hy_m : yAt m = (a_m : ℤ) + ((2 ^ (N - t_m) : ℕ) : ℤ) * (q : ℤ) := rfl
      have hy_m1 : yAt (m + 1) =
          ((a_m / 2 ^ L : ℕ) : ℤ) + ((2 ^ (N - (t_m + L)) : ℕ) : ℤ) * (q : ℤ) := by
        dsimp only [yAt]; rw [hstep]
      have hy_rel : yAt m = (2 : ℤ) ^ L * yAt (m + 1) + ((a_m % 2 ^ L : ℕ) : ℤ) := by
        rw [hy_m, hy_m1]
        have h2pow : 2 ^ (N - t_m) = 2 ^ L * 2 ^ (N - (t_m + L)) := by
          rw [← pow_add, show L + (N - (t_m + L)) = N - t_m by omega]
        have ham : a_m = 2 ^ L * (a_m / 2 ^ L) + a_m % 2 ^ L := (Nat.div_add_mod a_m (2 ^ L)).symm
        have hcast1 : (a_m : ℤ) = (2 : ℤ) ^ L * ((a_m / 2 ^ L : ℕ) : ℤ) + ((a_m % 2 ^ L : ℕ) : ℤ) := by
          exact_mod_cast ham
        have hcast2 : ((2 ^ (N - t_m) : ℕ) : ℤ) =
            (2 : ℤ) ^ L * ((2 ^ (N - (t_m + L)) : ℕ) : ℤ) := by exact_mod_cast h2pow
        rw [hcast1, hcast2]
        ring
      have h2L_le_A : (2 : ℝ) ^ L ≤ (sp.A_blk : ℝ) := by
        have h1 : 2 ^ L ≤ 2 ^ sp.L₁ := Nat.pow_le_pow_right (by omega) hL_le
        have h2 : 2 ^ sp.L₁ ≤ sp.A_blk := by unfold A_blk; exact Nat.le_mul_of_pos_right _ (by positivity)
        exact_mod_cast (h1.trans h2)
      have hD1_le_m : ((D₀ + 1 : ℕ) : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ m := by
        have hAm : (sp.A_blk : ℝ) ^ m ≤ (sp.A_blk : ℝ) ^ J := pow_le_pow_right₀ hAge1 (by omega)
        exact hD1_prod_ge.trans (hX_div_A.trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hApos m) hAm))
      have h1_le_m : (1 : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ m := by
        have h1 : (1 : ℝ) ≤ ((D₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ D₀ + 1)
        exact h1.trans hD1_le_m
      have hz0_ge1 : 1 ≤ st_m.eval₀ sp.D.red.Q₁.a J (yAt m) := by exact_mod_cast (h1_le_m.trans hz0_b.1)
      have hz1_ge1 : 1 ≤ st_m.eval₁ sp.D.red.Q₁.a J (yAt m) := by exact_mod_cast (h1_le_m.trans hz1_b.1)
      have h2LD0_le : ((2 ^ L * D₀ : ℕ) : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ m := by
        have hAm1 : (sp.A_blk : ℝ) ^ (m + 1) ≤ (sp.A_blk : ℝ) ^ J := pow_le_pow_right₀ hAge1 hm_le
        have hD0_le : (D₀ : ℝ) ≤ ((D₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : D₀ ≤ D₀ + 1)
        have h3 : (D₀ : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ (m + 1) :=
          (hD0_le.trans hD1_prod_ge).trans (hX_div_A.trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hApos _) hAm1))
        have h5 : (sp.A_blk : ℝ) * (D₀ : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ m := by
          rw [le_div_iff₀ (pow_pos hApos m)]
          rw [le_div_iff₀ (pow_pos hApos (m + 1)), pow_succ] at h3
          linarith
        push_cast
        have h6 : (2 : ℝ) ^ L * (D₀ : ℝ) ≤ (sp.A_blk : ℝ) * (D₀ : ℝ) :=
          mul_le_mul_of_nonneg_right h2L_le_A (Nat.cast_nonneg _)
        exact h6.trans h5
      have hz0_def : ((2 ^ L * D₀ : ℕ) : ℤ) ≤ st_m.eval₀ sp.D.red.Q₁.a J (yAt m) := by
        exact_mod_cast (h2LD0_le.trans hz0_b.1)
      have hz1_def : ((2 ^ L * D₀ : ℕ) : ℤ) ≤ st_m.eval₁ sp.D.red.Q₁.a J (yAt m) := by
        exact_mod_cast (h2LD0_le.trans hz1_b.1)
      have hst_next : (sp.trackBlocks J (m + 1) (sp.initState J r) a 0).1 = sp.oneBlock J st_m a_m := by
        rw [hstep]
      rw [hst_next]
      have hb0 := T_iter_bounds L hz0_ge1
      have hb1 := T_iter_bounds L hz1_ge1
      have hT0_lo : (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L) ≤
          (T^[L] (st_m.eval₀ sp.D.red.Q₁.a J (yAt m)) : ℝ) := by
        rw [← div_div]; exact (div_le_div_of_nonneg_right hz0_b.1 (by positivity)).trans hb0.1
      have hT1_lo : (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L) ≤
          (T^[L] (st_m.eval₁ sp.D.red.Q₁.a J (yAt m)) : ℝ) := by
        rw [← div_div]; exact (div_le_div_of_nonneg_right hz1_b.1 (by positivity)).trans hb1.1
      have hT0_hi : (T^[L] (st_m.eval₀ sp.D.red.Q₁.a J (yAt m)) : ℝ) ≤
          2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L := by
        calc (T^[L] (st_m.eval₀ sp.D.red.Q₁.a J (yAt m)) : ℝ)
            ≤ (2 : ℝ) ^ L * (st_m.eval₀ sp.D.red.Q₁.a J (yAt m) : ℝ) := hb0.2
          _ ≤ (2 : ℝ) ^ L * (2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hz0_b.2 (by positivity)
          _ = 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L := by ring
      have hT1_hi : (T^[L] (st_m.eval₁ sp.D.red.Q₁.a J (yAt m)) : ℝ) ≤
          2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L := by
        calc (T^[L] (st_m.eval₁ sp.D.red.Q₁.a J (yAt m)) : ℝ)
            ≤ (2 : ℝ) ^ L * (st_m.eval₁ sp.D.red.Q₁.a J (yAt m) : ℝ) := hb1.2
          _ ≤ (2 : ℝ) ^ L * (2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hz1_b.2 (by positivity)
          _ = 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L := by ring
      by_cases hm_or_s : st_m.merged = true ∨ sp.inSmallSet st_m = true
      · have hblk_ord : sp.oneBlock J st_m a_m = runOrd sp.D.red.Q₁.a J L st_m a_m := by
          by_cases hmg : st_m.merged = true
          · have hL0 : L = 0 := by
              show (if st_m.merged then 0 else _) = 0; rw [ite_eq_left hmg]
            show (if st_m.merged then st_m else _) = runOrd sp.D.red.Q₁.a J L st_m a_m
            rw [ite_eq_left hmg, hL0]; rfl
          · have hsm : sp.inSmallSet st_m = true := hm_or_s.resolve_left hmg
            have hLs : L = sp.L_small := by
              show (if st_m.merged then 0 else if sp.inSmallSet st_m then sp.L_small else sp.L₀) = sp.L_small
              rw [ite_eq_right hmg, ite_eq_left hsm]
            show (if st_m.merged then st_m else if sp.inSmallSet st_m then
                runOrd sp.D.red.Q₁.a J sp.L_small st_m a_m else _) = runOrd sp.D.red.Q₁.a J L st_m a_m
            rw [ite_eq_right hmg, ite_eq_left hsm, hLs]
        rw [hblk_ord, runOrd_eval₀, runOrd_eval₁, ← hy_rel]
        refine ⟨sp.nodiv_step_size_bounds hL_le hT0_lo hT0_hi,
          sp.nodiv_step_size_bounds hL_le hT1_lo hT1_hi, ?_⟩
        intro hall
        obtain ⟨hl0, hl1⟩ := hlab_m (fun m' hm' => hall m' (by omega))
        rw [T_iter_label_eq hdef hz0_def, T_iter_label_eq hdef hz1_def]
        exact ⟨hl0, hl1⟩
      · push Not at hm_or_s
        have hmg_f : st_m.merged = false := Bool.eq_false_iff.mpr hm_or_s.1
        have hsm_f : sp.inSmallSet st_m = false := Bool.eq_false_iff.mpr hm_or_s.2
        have hL_eq : L = sp.L₀ := by
          show (if st_m.merged then 0 else if sp.inSmallSet st_m then sp.L_small else sp.L₀) = sp.L₀
          rw [ite_eq_right hm_or_s.1, ite_eq_right hm_or_s.2]
        have hblk_u : sp.oneBlock J st_m a_m =
            applyDiv sp.D sp.L₀ st_m (runOrd sp.D.red.Q₁.a J sp.L₀ st_m a_m) := by
          unfold oneBlock usualBlock
          rw [ite_eq_right hm_or_s.1, ite_eq_right hm_or_s.2]
        rw [hblk_u]
        set st_pre := runOrd sp.D.red.Q₁.a J sp.L₀ st_m a_m
        have hev0_pre : st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) =
            T^[L] (st_m.eval₀ sp.D.red.Q₁.a J (yAt m)) := by
          change (runOrd sp.D.red.Q₁.a J sp.L₀ st_m a_m).eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) = _
          rw [← hL_eq, runOrd_eval₀, ← hy_rel]
        have hev1_pre : st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) =
            T^[L] (st_m.eval₁ sp.D.red.Q₁.a J (yAt m)) := by
          change (runOrd sp.D.red.Q₁.a J sp.L₀ st_m a_m).eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) = _
          rw [← hL_eq, runOrd_eval₁, ← hy_rel]
        have hpre0_lo : (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L) ≤
            (st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) : ℝ) := hev0_pre ▸ hT0_lo
        have hpre1_lo : (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L) ≤
            (st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) : ℝ) := hev1_pre ▸ hT1_lo
        have hpre0_hi : (st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) : ℝ) ≤
            2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L := hev0_pre ▸ hT0_hi
        have hpre1_hi : (st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) : ℝ) ≤
            2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L := hev1_pre ▸ hT1_hi
        have hy_post_eq : yAt (m + 1) = ((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) +
            ((2 ^ (sp.L₁ * J - (t_m + sp.L₀)) : ℕ) : ℤ) * (q : ℤ) := by
          rw [hy_m1, hL_eq]
        have he_m := sp.trackBlocks_e_ge J m (J - m) (sp.initState J r) a 0
          (by dsimp [initState]; rw [Nat.add_sub_of_le (by omega)])
          (by dsimp [initState]; rw [Nat.add_sub_of_le (by omega)])
        have he_pre := runOrd_e_bounds sp.D.red.Q₁.a J sp.L₀ st_m a_m
        have hdj0 : sp.D.j ≤ st_pre.e₀ :=
          (Nat.le_mul_of_pos_right _ (by omega)).trans (he_m.1.trans he_pre.1)
        have hdj1 : sp.D.j ≤ st_pre.e₁ :=
          (Nat.le_mul_of_pos_right _ (by omega)).trans (he_m.2.trans he_pre.2.2.1)
        unfold applyDiv
        by_cases hcan1 : canDivArm1 sp.D sp.L₀ st_m st_pre = true
        · rw [ite_eq_left hcan1]
          have hdvd_c1 : (sp.D.M : ℤ) ∣ st_pre.c₁ - sp.D.r₀ := by
            unfold canDivArm1 at hcan1; simp only [decide_eq_true_eq] at hcan1; exact hcan1.2
          obtain ⟨_, hdvd3_Z1, hev1_div⟩ :=
            sp.eval_div_exact hJ hdj1 (y := yAt (m + 1)) hdvd_c1
          have hdiv_true : sp.divHappens J h_res m = true := by
            change (if (st_m.merged || sp.inSmallSet st_m) then false
              else canDivArm1 sp.D sp.L₀ st_m st_pre || canDivArm0 sp.D sp.L₀ st_m st_pre) = true
            rw [hmg_f, hsm_f, hcan1]; rfl
          have hZ_eq : sp.divInputZ J h_res m q = st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) := by
            change (if canDivArm1 sp.D sp.L₀ st_m st_pre then
              st_pre.eval₁ sp.D.red.Q₁.a J _ else st_pre.eval₀ sp.D.red.Q₁.a J _) = _
            rw [ite_eq_left hcan1, ← hy_post_eq]
          refine ⟨sp.nodiv_step_size_bounds hL_le hpre0_lo hpre0_hi, ?_, ?_⟩
          · unfold ArmState.eval₁; dsimp only; rw [hev1_div]
            exact sp.div_step_size_bounds hm_le hL_le hX_div_A hpre1_lo hpre1_hi hdvd3_Z1
          · intro hall
            obtain ⟨hl0, hl1⟩ := hlab_m (fun m' hm' => hall m' (by omega))
            have hdiv_pres := hall m (by omega) hdiv_true
            rw [hZ_eq] at hdiv_pres
            constructor
            · change g x = g (st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1))).toNat
              rw [hev0_pre, T_iter_label_eq hdef hz0_def, hl0]
            · change g (x + 1) = g (((sp.D.red.Q₁.a ^ J * 3 ^ (st_pre.e₁ - sp.D.j) : ℕ) : ℤ) *
                yAt (m + 1) + (st_pre.c₁ - sp.D.b₀) / (3 : ℤ) ^ sp.D.j).toNat
              rw [hev1_div]
              change g (x + 1) = g (((st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) - sp.D.b₀) /
                (3 : ℤ) ^ sp.D.j).toNat)
              rw [← hdiv_pres, hev1_pre, T_iter_label_eq hdef hz1_def, hl1]
        · rw [ite_eq_right hcan1]
          by_cases hcan0 : canDivArm0 sp.D sp.L₀ st_m st_pre = true
          · rw [ite_eq_left hcan0]
            have hdvd_c0 : (sp.D.M : ℤ) ∣ st_pre.c₀ - sp.D.r₀ := by
              unfold canDivArm0 at hcan0; simp only [decide_eq_true_eq] at hcan0; exact hcan0.2
            obtain ⟨_, hdvd3_Z0, hev0_div⟩ :=
              sp.eval_div_exact hJ hdj0 (y := yAt (m + 1)) hdvd_c0
            have hdiv_true : sp.divHappens J h_res m = true := by
              change (if (st_m.merged || sp.inSmallSet st_m) then false
                else canDivArm1 sp.D sp.L₀ st_m st_pre || canDivArm0 sp.D sp.L₀ st_m st_pre) = true
              rw [hmg_f, hsm_f, hcan0, Bool.or_true]; rfl
            have hZ_eq : sp.divInputZ J h_res m q = st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) := by
              change (if canDivArm1 sp.D sp.L₀ st_m st_pre then
                st_pre.eval₁ sp.D.red.Q₁.a J _ else st_pre.eval₀ sp.D.red.Q₁.a J _) = _
              rw [ite_eq_right hcan1, ← hy_post_eq]
            refine ⟨?_, sp.nodiv_step_size_bounds hL_le hpre1_lo hpre1_hi, ?_⟩
            · unfold ArmState.eval₀; dsimp only; rw [hev0_div]
              exact sp.div_step_size_bounds hm_le hL_le hX_div_A hpre0_lo hpre0_hi hdvd3_Z0
            · intro hall
              obtain ⟨hl0, hl1⟩ := hlab_m (fun m' hm' => hall m' (by omega))
              have hdiv_pres := hall m (by omega) hdiv_true
              rw [hZ_eq] at hdiv_pres
              constructor
              · change g x = g (((sp.D.red.Q₁.a ^ J * 3 ^ (st_pre.e₀ - sp.D.j) : ℕ) : ℤ) *
                  yAt (m + 1) + (st_pre.c₀ - sp.D.b₀) / (3 : ℤ) ^ sp.D.j).toNat
                rw [hev0_div]
                change g x = g (((st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) - sp.D.b₀) /
                  (3 : ℤ) ^ sp.D.j).toNat)
                rw [← hdiv_pres, hev0_pre, T_iter_label_eq hdef hz0_def, hl0]
              · change g (x + 1) = g (st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1))).toNat
                rw [hev1_pre, T_iter_label_eq hdef hz1_def, hl1]
          · rw [ite_eq_right hcan0]
            refine ⟨sp.nodiv_step_size_bounds hL_le hpre0_lo hpre0_hi,
              sp.nodiv_step_size_bounds hL_le hpre1_lo hpre1_hi, ?_⟩
            intro hall
            obtain ⟨hl0, hl1⟩ := hlab_m (fun m' hm' => hall m' (by omega))
            rw [hev0_pre, hev1_pre, T_iter_label_eq hdef hz0_def, T_iter_label_eq hdef hz1_def]
            exact ⟨hl0, hl1⟩
  obtain ⟨hJ0, hJ1, hlab_J⟩ := htrack_inv J (le_refl J)
  by_cases hno : ∀ m' < J, sp.divHappens J h_res m' = true →
      g (sp.divInputZ J h_res m' q).toNat =
        g (((sp.divInputZ J h_res m' q - sp.D.b₀) / (3 : ℤ) ^ sp.D.j).toNat)
  · right
    obtain ⟨h0, h1⟩ := hlab_J hno
    have hst : sp.leafState J h_res = (sp.trackBlocks J J (sp.initState J r) a 0).1 :=
      (sp.trackBlocks_fst J J _ _ _).symm
    have hyJ : sp.leafParam J x = yAt J := rfl
    rw [hst, hyJ]
    exact ⟨fun heq => hchg (h0.trans (heq.trans h1.symm)), hJ0, hJ1⟩
  left
  have hex_fail : ∃ m < J, sp.divHappens J h_res m = true ∧
      g (sp.divInputZ J h_res m q).toNat ≠
        g (((sp.divInputZ J h_res m q - sp.D.b₀) / (3 : ℤ) ^ sp.D.j).toNat) := by
    push Not at hno
    exact hno
  obtain ⟨m, hm_lt, hdiv_m, hdiv_chg⟩ := hex_fail
  set Z := sp.divInputZ J h_res m q
  obtain ⟨hz0_m, hz1_m, _⟩ := htrack_inv m hm_lt.le
  set res := sp.trackBlocks J m (sp.initState J r) a 0
  set st_m := res.1
  set a_m := res.2.1
  set t_m := res.2.2
  set st_pre := runOrd sp.D.red.Q₁.a J sp.L₀ st_m a_m
  have hnot_skip : st_m.merged = false ∧ sp.inSmallSet st_m = false := by
    have hdiv_m' : (if (st_m.merged || sp.inSmallSet st_m) then false
        else canDivArm1 sp.D sp.L₀ st_m st_pre || canDivArm0 sp.D sp.L₀ st_m st_pre) = true := hdiv_m
    cases h1 : st_m.merged <;> cases h2 : sp.inSmallSet st_m <;> simp_all
  have hL_eq : sp.oneBlockLen st_m = sp.L₀ := by
    show (if st_m.merged then 0 else if sp.inSmallSet st_m then sp.L_small else sp.L₀) = sp.L₀
    rw [hnot_skip.1, hnot_skip.2]; rfl
  have hbits_m : t_m ≤ sp.L₁ * m := by
    simpa [t_m, res, Nat.zero_add] using sp.trackBlocks_bits_le J m (sp.initState J r) a 0
  have hL0_le : sp.L₀ ≤ sp.L₁ := le_max_left _ _
  have hbits_next : t_m + sp.L₀ ≤ N := by
    have h1 : sp.L₁ * m + sp.L₁ = sp.L₁ * (m + 1) := (Nat.mul_succ _ _).symm
    have h2 : sp.L₁ * (m + 1) ≤ sp.L₁ * J := Nat.mul_le_mul_left sp.L₁ hm_lt
    omega
  have hy_m : yAt m = (a_m : ℤ) + ((2 ^ (N - t_m) : ℕ) : ℤ) * (q : ℤ) := rfl
  have hy_post_eq : yAt (m + 1) = ((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) +
      ((2 ^ (sp.L₁ * J - (t_m + sp.L₀)) : ℕ) : ℤ) * (q : ℤ) := by
    dsimp only [yAt]; rw [sp.trackBlocks_step]
    change ((a_m / 2 ^ sp.oneBlockLen st_m : ℕ) : ℤ) +
      ((2 ^ (N - (t_m + sp.oneBlockLen st_m)) : ℕ) : ℤ) * (q : ℤ) = _
    rw [hL_eq]
  have hy_rel : yAt m = (2 : ℤ) ^ sp.L₀ * yAt (m + 1) + ((a_m % 2 ^ sp.L₀ : ℕ) : ℤ) := by
    rw [hy_m, hy_post_eq]
    have h2pow : 2 ^ (N - t_m) = 2 ^ sp.L₀ * 2 ^ (N - (t_m + sp.L₀)) := by
      rw [← pow_add, show sp.L₀ + (N - (t_m + sp.L₀)) = N - t_m by omega]
    have ham : a_m = 2 ^ sp.L₀ * (a_m / 2 ^ sp.L₀) + a_m % 2 ^ sp.L₀ :=
      (Nat.div_add_mod a_m (2 ^ sp.L₀)).symm
    have hcast1 : (a_m : ℤ) = (2 : ℤ) ^ sp.L₀ * ((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) +
        ((a_m % 2 ^ sp.L₀ : ℕ) : ℤ) := by exact_mod_cast ham
    have hcast2 : ((2 ^ (N - t_m) : ℕ) : ℤ) =
        (2 : ℤ) ^ sp.L₀ * ((2 ^ (N - (t_m + sp.L₀)) : ℕ) : ℤ) := by exact_mod_cast h2pow
    change (a_m : ℤ) + ((2 ^ (N - t_m) : ℕ) : ℤ) * (q : ℤ) =
        (2 : ℤ) ^ sp.L₀ * (((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) + ((2 ^ (N - (t_m + sp.L₀)) : ℕ) : ℤ) * (q : ℤ)) +
        ((a_m % 2 ^ sp.L₀ : ℕ) : ℤ)
    rw [hcast1, hcast2]; ring
  have hZ_bounds : (X : ℝ) / (sp.A_blk : ℝ) ^ J ≤ (Z : ℝ) ∧
      (Z : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J := by
    have h2L0_le_A : (2 : ℝ) ^ sp.L₀ ≤ (sp.A_blk : ℝ) := by
      have h1 : 2 ^ sp.L₀ ≤ 2 ^ sp.L₁ := Nat.pow_le_pow_right (by omega) hL0_le
      have h2 : 2 ^ sp.L₁ ≤ sp.A_blk := by unfold A_blk; exact Nat.le_mul_of_pos_right _ (by positivity)
      exact_mod_cast (h1.trans h2)
    have hAm1_le : (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ sp.L₀ ≤ (sp.A_blk : ℝ) ^ J := by
      calc (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ sp.L₀
          ≤ (sp.A_blk : ℝ) ^ m * (sp.A_blk : ℝ) := mul_le_mul_of_nonneg_left h2L0_le_A (pow_nonneg hApos.le m)
        _ = (sp.A_blk : ℝ) ^ (m + 1) := (pow_succ _ m).symm
        _ ≤ (sp.A_blk : ℝ) ^ J := pow_le_pow_right₀ hAge1 hm_lt
    have hAm_le : (sp.A_blk : ℝ) ^ m ≤ (sp.A_blk : ℝ) ^ J := pow_le_pow_right₀ hAge1 hm_lt.le
    have hfloor_m : (1 : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ m := by
      have hD1 : (1 : ℝ) ≤ ((D₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ D₀ + 1)
      have h1 : (1 : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ J := (hD1.trans hD1_prod_ge).trans hX_div_A
      exact h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hApos m) hAm_le)
    have hz0_ge1 : 1 ≤ st_m.eval₀ sp.D.red.Q₁.a J (yAt m) := by exact_mod_cast (hfloor_m.trans hz0_m.1)
    have hz1_ge1 : 1 ≤ st_m.eval₁ sp.D.red.Q₁.a J (yAt m) := by exact_mod_cast (hfloor_m.trans hz1_m.1)
    have hZ_def : Z = if canDivArm1 sp.D sp.L₀ st_m st_pre then
        st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) else st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) := by
      change (if canDivArm1 sp.D sp.L₀ st_m st_pre then
        st_pre.eval₁ sp.D.red.Q₁.a J _ else st_pre.eval₀ sp.D.red.Q₁.a J _) = _
      rw [← hy_post_eq]
    rw [hZ_def]
    split_ifs
    · rw [runOrd_eval₁, ← hy_rel]
      have hb := T_iter_bounds sp.L₀ hz1_ge1
      constructor
      · calc (X : ℝ) / (sp.A_blk : ℝ) ^ J
            ≤ (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ sp.L₀) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hAm1_le
          _ = ((X : ℝ) / (sp.A_blk : ℝ) ^ m) / (2 : ℝ) ^ sp.L₀ := by rw [div_div]
          _ ≤ (st_m.eval₁ sp.D.red.Q₁.a J (yAt m) : ℝ) / (2 : ℝ) ^ sp.L₀ :=
              div_le_div_of_nonneg_right hz1_m.1 (by positivity)
          _ ≤ _ := hb.1
      · calc (T^[sp.L₀] (st_m.eval₁ sp.D.red.Q₁.a J (yAt m)) : ℝ)
            ≤ (2 : ℝ) ^ sp.L₀ * (st_m.eval₁ sp.D.red.Q₁.a J (yAt m) : ℝ) := hb.2
          _ ≤ (2 : ℝ) ^ sp.L₀ * (2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hz1_m.2 (by positivity)
          _ = 2 * (X : ℝ) * ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ sp.L₀) := by ring
          _ ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J :=
              mul_le_mul_of_nonneg_left hAm1_le (by positivity)
    · rw [runOrd_eval₀, ← hy_rel]
      have hb := T_iter_bounds sp.L₀ hz0_ge1
      constructor
      · calc (X : ℝ) / (sp.A_blk : ℝ) ^ J
            ≤ (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ sp.L₀) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hAm1_le
          _ = ((X : ℝ) / (sp.A_blk : ℝ) ^ m) / (2 : ℝ) ^ sp.L₀ := by rw [div_div]
          _ ≤ (st_m.eval₀ sp.D.red.Q₁.a J (yAt m) : ℝ) / (2 : ℝ) ^ sp.L₀ :=
              div_le_div_of_nonneg_right hz0_m.1 (by positivity)
          _ ≤ _ := hb.1
      · calc (T^[sp.L₀] (st_m.eval₀ sp.D.red.Q₁.a J (yAt m)) : ℝ)
            ≤ (2 : ℝ) ^ sp.L₀ * (st_m.eval₀ sp.D.red.Q₁.a J (yAt m) : ℝ) := hb.2
          _ ≤ (2 : ℝ) ^ sp.L₀ * (2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hz0_m.2 (by positivity)
          _ = 2 * (X : ℝ) * ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ sp.L₀) := by ring
          _ ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J :=
              mul_le_mul_of_nonneg_left hAm1_le (by positivity)
  have hM_dvd_Z : (sp.D.M : ℤ) ∣ Z - sp.D.r₀ := by
    have he_m := sp.trackBlocks_e_ge J m (J - m) (sp.initState J r) a 0
      (by dsimp [initState]; rw [Nat.add_sub_of_le hm_lt.le])
      (by dsimp [initState]; rw [Nat.add_sub_of_le hm_lt.le])
    have he_pre := runOrd_e_bounds sp.D.red.Q₁.a J sp.L₀ st_m a_m
    have hdj0 : sp.D.j ≤ st_pre.e₀ :=
      (Nat.le_mul_of_pos_right _ (by omega)).trans (he_m.1.trans he_pre.1)
    have hdj1 : sp.D.j ≤ st_pre.e₁ :=
      (Nat.le_mul_of_pos_right _ (by omega)).trans (he_m.2.trans he_pre.2.2.1)
    have hdiv_or : canDivArm1 sp.D sp.L₀ st_m st_pre = true ∨ canDivArm0 sp.D sp.L₀ st_m st_pre = true := by
      have hdiv_m' : (if (st_m.merged || sp.inSmallSet st_m) then false
        else canDivArm1 sp.D sp.L₀ st_m st_pre || canDivArm0 sp.D sp.L₀ st_m st_pre) = true := hdiv_m
      rw [hnot_skip.1, hnot_skip.2] at hdiv_m'
      simpa using hdiv_m'
    change (sp.D.M : ℤ) ∣ (if canDivArm1 sp.D sp.L₀ st_m st_pre then
        st_pre.eval₁ sp.D.red.Q₁.a J _ else st_pre.eval₀ sp.D.red.Q₁.a J _) - sp.D.r₀
    by_cases hcan1 : canDivArm1 sp.D sp.L₀ st_m st_pre = true
    · rw [ite_eq_left hcan1]
      have hc1 : (sp.D.M : ℤ) ∣ st_pre.c₁ - sp.D.r₀ := by
        unfold canDivArm1 at hcan1; simp only [decide_eq_true_eq] at hcan1; exact hcan1.2
      exact (sp.eval_div_exact hJ hdj1 hc1).1
    · rw [ite_eq_right hcan1]
      have hcan0 : canDivArm0 sp.D sp.L₀ st_m st_pre = true := hdiv_or.resolve_left hcan1
      have hc0 : (sp.D.M : ℤ) ∣ st_pre.c₀ - sp.D.r₀ := by
        unfold canDivArm0 at hcan0; simp only [decide_eq_true_eq] at hcan0; exact hcan0.2
      exact (sp.eval_div_exact hJ hdj0 hc0).1
  rcases sp.charged_params_discrep hdef hJ hX_div_A hZ_bounds.1 hZ_bounds.2 hM_dvd_Z hdiv_chg with
      ⟨hn1_nn, hn1_mem⟩ | ⟨hn2_nn, hn2_mem⟩
  · refine ⟨m, Finset.mem_range.mpr hm_lt, false, hdiv_m, ?_, ?_⟩
    · simpa [chargeInt] using hn1_nn
    · simpa [chargeArg, chargeInt] using hn1_mem
  · refine ⟨m, Finset.mem_range.mpr hm_lt, true, hdiv_m, ?_, ?_⟩
    · simpa [chargeInt] using hn2_nn
    · simpa [chargeArg, chargeInt] using hn2_mem

theorem trackBlocks_rest (J : ℕ) : ∀ (m : ℕ) (st : ArmState) (a t : ℕ),
    t ≤ (sp.trackBlocks J m st a t).2.2 ∧
    (sp.trackBlocks J m st a t).2.1 = a / 2 ^ ((sp.trackBlocks J m st a t).2.2 - t)
  | 0, _, a, t => ⟨le_rfl, by show a = a / 2 ^ (t - t); rw [Nat.sub_self, pow_zero, Nat.div_one]⟩
  | m + 1, st, a, t => by
    have ih := trackBlocks_rest J m (sp.oneBlock J st a) (a / 2 ^ sp.oneBlockLen st)
      (t + sp.oneBlockLen st)
    have e : sp.trackBlocks J (m + 1) st a t = sp.trackBlocks J m (sp.oneBlock J st a)
        (a / 2 ^ sp.oneBlockLen st) (t + sp.oneBlockLen st) := rfl
    rw [e]
    refine ⟨by omega, ?_⟩
    rw [ih.2, Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    omega

/-- **The leaf progression.** With `H = M^J 2^{L₁ J}` and `t = leafBits J (x mod H) ≤ L₁ J`,
`x = (x mod M^J) + M^J ((x mod H) / M^J mod 2^t) + M^J 2^t z` with `z = leafParam J x`: each leaf
is a class `r + M^J 2^t z` of Hart's (13). -/
theorem leaf_class (J x : ℕ) :
    sp.leafBits J (x % (sp.D.M ^ J * 2 ^ (sp.L₁ * J))) ≤ sp.L₁ * J ∧
    (x : ℤ) = ((x % sp.D.M ^ J : ℕ) : ℤ) + ((sp.D.M ^ J : ℕ) : ℤ) *
      (((x % (sp.D.M ^ J * 2 ^ (sp.L₁ * J))) / sp.D.M ^ J %
        2 ^ sp.leafBits J (x % (sp.D.M ^ J * 2 ^ (sp.L₁ * J))) : ℕ) : ℤ) +
      ((sp.D.M ^ J : ℕ) : ℤ) * 2 ^ sp.leafBits J (x % (sp.D.M ^ J * 2 ^ (sp.L₁ * J))) *
        sp.leafParam J x := by
  set MJ := sp.D.M ^ J
  set N := sp.L₁ * J
  set H := MJ * 2 ^ N
  set t := sp.leafBits J (x % H)
  have hbits : t ≤ N := by
    have h := sp.trackBlocks_bits_le J J (sp.initState J ((x % H) % MJ)) ((x % H) / MJ) 0
    rw [Nat.zero_add] at h
    exact h
  have hrest := (sp.trackBlocks_rest J J (sp.initState J ((x % H) % MJ)) ((x % H) / MJ) 0).2
  have ha : (x % H) / MJ = (x / MJ) % 2 ^ N := Nat.mod_mul_right_div_self x MJ _
  set a := (x % H) / MJ
  have hrest' : sp.leafRest J (x % H) = a / 2 ^ t := by
    have : t = (sp.trackBlocks J J (sp.initState J ((x % H) % MJ)) a 0).2.2 - 0 := by
      rw [Nat.sub_zero]; rfl
    rw [this]; exact hrest
  refine ⟨hbits, ?_⟩
  have hq : x / MJ = a + 2 ^ N * (x / H) := by
    rw [ha, show x / H = x / MJ / 2 ^ N from (Nat.div_div_eq_div_mul x MJ _).symm]
    exact (Nat.mod_add_div _ _).symm
  have hxdecomp : x = x % MJ + MJ * (x / MJ) := (Nat.mod_add_div x MJ).symm
  have hadecomp : a = a % 2 ^ t + 2 ^ t * (a / 2 ^ t) := (Nat.mod_add_div a _).symm
  have hpow : 2 ^ N = 2 ^ t * 2 ^ (N - t) := by rw [← pow_add]; congr 1; omega
  have hlp : sp.leafParam J x =
      ((a / 2 ^ t : ℕ) : ℤ) + ((2 ^ (N - t) : ℕ) : ℤ) * ((x / H : ℕ) : ℤ) := by
    change ((sp.leafRest J (x % H) : ℕ) : ℤ) + ((2 ^ (N - t) : ℕ) : ℤ) * ((x / H : ℕ) : ℤ) = _
    rw [hrest']
  have key : x = x % MJ + MJ * (a % 2 ^ t) +
      MJ * 2 ^ t * (a / 2 ^ t + 2 ^ (N - t) * (x / H)) := by
    have h1 : x = x % MJ + MJ * (a + 2 ^ N * (x / H)) := by rw [← hq]; exact hxdecomp
    have h2 : a + 2 ^ N * (x / H) = a % 2 ^ t + 2 ^ t * (a / 2 ^ t) +
        2 ^ t * 2 ^ (N - t) * (x / H) := by rw [← hpow, ← hadecomp]
    calc x = x % MJ + MJ * (a + 2 ^ N * (x / H)) := h1
      _ = _ := by rw [h2]; ring
  rw [hlp]
  have hk := congrArg (fun n : ℕ => (n : ℤ)) key
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hk ⊢
  linarith

/-- **Leaf-indexed adjacent bound.** Adjacent changes on `[X, 2X)` are at most the alive leaves
whose two arms differ in label and lie in `[X / A^J, 2 X A^J]`, plus `2 J H` times the
`(P, Q)`-discrepancies in `[X / C_map^J, X C_map^J]`. This refines `SteeringGuarantee.adj_bound`
(whose first term counts all alive classes). -/
theorem adj_card_le_leaf {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    {J : ℕ} (hJ : 1 ≤ J) {X : ℕ}
    (hX : ((D₀ + 1 : ℕ) : ℝ) * sp.C_map ^ (2 * J) ≤ (X : ℝ)) :
    let H := sp.D.M ^ J * 2 ^ (sp.L₁ * J)
    let lo := Nat.floor ((X : ℝ) / sp.C_map ^ J)
    let hi := Nat.ceil ((X : ℝ) * sp.C_map ^ J)
    let arm₀ := fun x : ℕ => (sp.leafState J (x % H)).eval₀ sp.D.red.Q₁.a J (sp.leafParam J x)
    let arm₁ := fun x : ℕ => (sp.leafState J (x % H)).eval₁ sp.D.red.Q₁.a J (sp.leafParam J x)
    (((Finset.Ico X (2 * X)).filter (fun x => g x ≠ g (x + 1))).card : ℝ) ≤
      (((Finset.Ico X (2 * X)).filter (fun x => (sp.leafState J (x % H)).merged = false ∧
          g (arm₀ x).toNat ≠ g (arm₁ x).toNat ∧
          ((X : ℝ) / (sp.A_blk : ℝ) ^ J ≤ (arm₀ x : ℝ) ∧
            (arm₀ x : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J) ∧
          ((X : ℝ) / (sp.A_blk : ℝ) ^ J ≤ (arm₁ x : ℝ) ∧
            (arm₁ x : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J))).card : ℝ) +
      (2 * J * H : ℝ) *
        (((Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))).card : ℝ) := by
  intro H lo hi arm₀ arm₁
  have hH_pos : 1 ≤ H := Nat.mul_pos (Nat.pow_pos sp.D.hM_pos) (Nat.pow_pos (by omega))
  set S_all := (Finset.Ico X (2 * X)).filter (fun x => g x ≠ g (x + 1)) with hS_all
  set S_arm := (Finset.Ico X (2 * X)).filter (fun x => (sp.leafState J (x % H)).merged = false ∧
          g (arm₀ x).toNat ≠ g (arm₁ x).toNat ∧
          ((X : ℝ) / (sp.A_blk : ℝ) ^ J ≤ (arm₀ x : ℝ) ∧
            (arm₀ x : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J) ∧
          ((X : ℝ) / (sp.A_blk : ℝ) ^ J ≤ (arm₁ x : ℝ) ∧
            (arm₁ x : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J)) with hS_arm
  set BadSet := (Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))
    with hBad
  let Idx := Finset.range H ×ˢ (Finset.range J ×ˢ (Finset.univ : Finset Bool))
  let piece (idx : ℕ × ℕ × Bool) : Finset ℕ :=
    S_all.filter (fun x =>
      x % H = idx.1 ∧
      sp.divHappens J idx.1 idx.2.1 = true ∧
      0 ≤ sp.chargeInt J idx.1 idx.2.1 idx.2.2 (x / H) ∧
      sp.chargeArg J idx.1 idx.2.1 idx.2.2 (x / H) ∈ BadSet)
  have hsub : S_all ⊆ S_arm ∪ Idx.biUnion piece := by
    intro x hx
    have hx' := hx
    simp only [hS_all, Finset.mem_filter, Finset.mem_Ico] at hx'
    obtain ⟨⟨hx_lo, hx_hi⟩, hchg⟩ := hx'
    rcases sp.change_implies_charged_or_arm hdef hJ hX hx_lo hx_hi hchg with
      ⟨m, hm_mem, side, hdiv, hnn, hbad⟩ | ⟨hne, hb0, hb1⟩
    · apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨(x % H, m, side), ?_, ?_⟩
      · simp only [Idx, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
        exact ⟨Nat.mod_lt x hH_pos, Finset.mem_range.mp hm_mem⟩
      · exact Finset.mem_filter.mpr ⟨hx, rfl, hdiv, hnn, hbad⟩
    · apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hx_lo, hx_hi⟩, ?_, hne, hb0, hb1⟩
      cases hm : (sp.leafState J (x % H)).merged
      · rfl
      · exact absurd (congrArg (fun v : ℤ => g v.toNat)
          (ArmState.eval_eq_of_merged sp.D.red.Q₁.a J hm (sp.leafParam J x))) hne
  have hpiece_le : ∀ idx ∈ Idx, (piece idx).card ≤ BadSet.card := by
    intro ⟨h_res, m, side⟩ hidx
    simp only [Idx, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hidx
    apply Finset.card_le_card_of_injOn (fun x => sp.chargeArg J h_res m side (x / H))
    · intro x hx
      simp only [piece, Finset.mem_coe, Finset.mem_filter] at hx
      exact hx.2.2.2.2
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [piece, Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
      have hsm := sp.chargeInt_strictMono hJ hidx.2 side hx₁.2.2.1
      have hq_eq : x₁ / H = x₂ / H := by
        apply hsm.injective
        dsimp only at heq ⊢
        have h1 : (sp.chargeArg J h_res m side (x₁ / H) : ℤ) =
            sp.chargeInt J h_res m side (x₁ / H) := Int.toNat_of_nonneg hx₁.2.2.2.1
        have h2 : (sp.chargeArg J h_res m side (x₂ / H) : ℤ) =
            sp.chargeInt J h_res m side (x₂ / H) := Int.toNat_of_nonneg hx₂.2.2.2.1
        rw [← h1, ← h2, heq]
      calc x₁ = H * (x₁ / H) + x₁ % H := (Nat.div_add_mod x₁ H).symm
        _ = H * (x₂ / H) + x₂ % H := by rw [hq_eq, hx₁.2.1, hx₂.2.1]
        _ = x₂ := Nat.div_add_mod x₂ H
  have hcard_m : (Idx.biUnion piece).card ≤ (2 * J * H) * BadSet.card := by
    calc (Idx.biUnion piece).card
        ≤ ∑ idx ∈ Idx, (piece idx).card := Finset.card_biUnion_le
      _ ≤ ∑ _idx ∈ Idx, BadSet.card := Finset.sum_le_sum hpiece_le
      _ = Idx.card * BadSet.card := by rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * J * H) * BadSet.card := by
          have hIdx_card : Idx.card = 2 * J * H := by
            simp only [Idx, Finset.card_product, Finset.card_range, Finset.card_univ,
              Fintype.card_bool]
            ring
          rw [hIdx_card]
  have htot : S_all.card ≤ S_arm.card + (2 * J * H) * BadSet.card :=
    ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left hcard_m _)
  have hcast : (S_all.card : ℝ) ≤ ((S_arm.card + (2 * J * H) * BadSet.card : ℕ) : ℝ) := by
    exact_mod_cast htot
  push_cast at hcast
  exact hcast

end SteerParams

/-- The steering parameters built in the landed `exists_steering_guarantee` (copied
construction, @uimspeedrun), exposed so that the leaf data can be read off. -/
theorem exists_steerParams_box (P Q : AffineForm) (hne : P.norm ≠ Q.norm) :
    ∃ sp : SteerParams P Q, ∀ st : ArmState, sp.inSmallSet st = false → sp.K < sp.V st := by
  obtain ⟨D⟩ := exists_divisionData P Q hne
  obtain ⟨L₀, hL₀, hreach⟩ := reach_class_common_len D.hM_pos D.hM_odd D.r₀ D.hr₀_not_dvd
  let D_bound : ℕ := L₀ + D.j
  let δ : ℝ := (D.j : ℝ) / (4 * ((2 ^ L₀ : ℕ) : ℝ) * ((D_bound : ℝ) ^ 2))
  let lam_h : ℝ := 1 - (1 / 2) * δ * ((D.j : ℝ) / ((2 ^ L₀ : ℕ) : ℝ))
  let lam_v : ℝ := max lam_h rhoConst
  let C₀ : ℝ := Real.exp (δ * ((2 * L₀ + D.j : ℕ) : ℝ)) + (L₀ : ℝ) + Real.sqrt (D.b₀.natAbs : ℝ)
  let lam' : ℝ := (1 + lam_v) / 2
  let K : ℝ := max 1 (C₀ / (lam' - lam_v))
  let H_max : ℕ := Nat.floor (K / δ)
  let B_max : ℕ := Nat.ceil ((3 : ℝ) ^ H_max * K ^ 2)
  choose mergeTime hmergeTime using relMergeStep_terminates
  let SmallBox : Finset (ℕ × ℤ) :=
    Finset.Icc 0 H_max ×ˢ Finset.Icc (-(B_max : ℤ)) (B_max : ℤ)
  let L_small : ℕ := max 1 (SmallBox.sup mergeTime)
  have hmerge_box : ∀ p : ℕ × ℤ, p.1 ≤ H_max → p.2.natAbs ≤ B_max →
      relMergeStep^[L_small] p = (0, 0) := by
    intro p hp1 hp2
    have hmem : p ∈ SmallBox := by
      simp only [SmallBox, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨Nat.zero_le _, hp1⟩, by omega, by omega⟩
    have hle : mergeTime p ≤ L_small :=
      le_trans (Finset.le_sup (f := mergeTime) hmem) (le_max_right _ _)
    rw [show L_small = (L_small - mergeTime p) + mergeTime p by omega,
      Function.iterate_add_apply, hmergeTime p, relMergeStep_iter_zero_zero]
  let sp : SteerParams P Q := {
    D := D
    L₀ := L₀
    hL₀ := hL₀
    hreach := hreach
    H_max := H_max
    B_max := B_max
    L_small := L_small
    hL_small := le_max_left _ _
    hmerge_box := hmerge_box
  }
  have hK_box : ∀ st : ArmState, sp.inSmallSet st = false → sp.K < sp.V st := by
    intro st hfalse
    have hnot : ¬ (st.grade ≤ H_max ∧ st.offset.natAbs ≤ B_max) := by
      unfold SteerParams.inSmallSet at hfalse
      simpa using hfalse
    have hδ_pos : 0 < sp.δ := sp.δ_pos
    have hK_pos : 0 < sp.K := by linarith [sp.K_ge_one]
    by_cases hg : st.grade ≤ H_max
    · have hb : B_max < st.offset.natAbs := by omega
      have hU_gt : sp.K ^ 2 < st.U := by
        unfold ArmState.U
        have h3le : (3 : ℝ) ^ st.grade ≤ (3 : ℝ) ^ H_max :=
          pow_le_pow_right₀ (by norm_num) hg
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ st.grade := by positivity
        rw [lt_div_iff₀ h3pos]
        have hB : (3 : ℝ) ^ H_max * sp.K ^ 2 ≤ (B_max : ℝ) := Nat.le_ceil _
        have hbR : (B_max : ℝ) < (st.offset.natAbs : ℝ) := by exact_mod_cast hb
        nlinarith [sq_nonneg sp.K]
      have hsqrt_gt : sp.K < Real.sqrt st.U := by
        rw [← Real.sqrt_sq hK_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg sp.K) hU_gt
      unfold SteerParams.V
      linarith [Real.exp_pos (sp.δ * (st.grade : ℝ))]
    · have hgt : H_max < st.grade := by omega
      have hfloor : K / δ < (st.grade : ℝ) := by
        have h1 : (H_max : ℝ) + 1 ≤ (st.grade : ℝ) := by exact_mod_cast hgt
        have h2 : K / δ < (H_max : ℝ) + 1 := Nat.lt_floor_add_one (K / δ)
        linarith
      have hmul : sp.K < sp.δ * (st.grade : ℝ) := by
        have h1 : sp.K / sp.δ < (st.grade : ℝ) := hfloor
        linarith [(div_lt_iff₀ hδ_pos).mp h1]
      have hexp : sp.K < Real.exp (sp.δ * (st.grade : ℝ)) := by
        have := Real.add_one_le_exp (sp.δ * (st.grade : ℝ))
        linarith
      unfold SteerParams.V
      linarith [Real.sqrt_nonneg st.U]
  exact ⟨sp, hK_box⟩

/-- **Leaf-indexed steering guarantee** (Hart Part II §6, the leaf forms (13)). Refines
`SteeringGuarantee`: besides the period `H = M₀^J 2^{L₁ J}`, the survival count and the charged
discrepancies, it exposes every leaf: the class `x = r + M₀^J (a mod 2^t) + M₀^J 2^t z`, its two
arms `w^J 3^{e₀} z + c₀`, `w^J 3^{e₁} z + c₁` (`ArmState.eval₀/eval₁`, ratio of slopes a power
of `3`), all coefficients `≤ 2^{C₂(1+J)}`, and the adjacent count charged to arm discrepancies
of alive leaves at scale `X A^{±J}`. -/
structure LeafSteeringGuarantee (P Q : AffineForm) where
  M₀ : ℕ
  w : ℕ
  j : ℕ
  L₁ : ℕ
  hM₀ : M₀ = 3 ^ j * w
  hw_odd : w % 2 = 1
  hL₁ : 1 ≤ L₁
  η : ℝ
  hη_pos : 0 < η
  hη_lt : η < 1
  C_surv : ℝ
  C_map : ℝ
  A : ℝ
  hC_surv : 0 ≤ C_surv
  hC_map : 1 ≤ C_map
  hA : 1 ≤ A
  C₂ : ℕ
  /-- The leaf state of residue class `h` mod `H` after `J` blocks. -/
  leaf : ℕ → ℕ → ArmState
  /-- The number `t` of class bits read by the `J` blocks. -/
  leafBits : ℕ → ℕ → ℕ
  /-- The leaf parameter `z` of `x`. -/
  leafParam : ℕ → ℕ → ℤ
  leaf_class : ∀ J x : ℕ,
    leafBits J (x % (M₀ ^ J * 2 ^ (L₁ * J))) ≤ L₁ * J ∧
    (x : ℤ) = ((x % M₀ ^ J : ℕ) : ℤ) + ((M₀ ^ J : ℕ) : ℤ) *
      (((x % (M₀ ^ J * 2 ^ (L₁ * J))) / M₀ ^ J %
        2 ^ leafBits J (x % (M₀ ^ J * 2 ^ (L₁ * J))) : ℕ) : ℤ) +
      ((M₀ ^ J : ℕ) : ℤ) * 2 ^ leafBits J (x % (M₀ ^ J * 2 ^ (L₁ * J))) * leafParam J x
  leaf_coeff : ∀ J h : ℕ,
    (leaf J h).e₀ ≤ C₂ * (1 + J) ∧ (leaf J h).e₁ ≤ C₂ * (1 + J) ∧
    w ^ J * 3 ^ (leaf J h).e₀ ≤ 2 ^ (C₂ * (1 + J)) ∧
    w ^ J * 3 ^ (leaf J h).e₁ ≤ 2 ^ (C₂ * (1 + J)) ∧
    |(leaf J h).c₀| ≤ (2 : ℤ) ^ (C₂ * (1 + J)) ∧ |(leaf J h).c₁| ≤ (2 : ℤ) ^ (C₂ * (1 + J))
  surv : ∀ J : ℕ, 1 ≤ J →
    (((Finset.range (M₀ ^ J * 2 ^ (L₁ * J))).filter
      (fun h => (leaf J h).merged = false)).card : ℝ) ≤
      C_surv * η ^ J * ((M₀ ^ J * 2 ^ (L₁ * J) : ℕ) : ℝ)
  adj_leaf :
    ∀ {g : ℕ → Bool} {D₀ : ℕ}, FinDefect g D₀ →
    ∀ J : ℕ, 1 ≤ J →
    ∀ X : ℕ, ((D₀ + 1 : ℕ) : ℝ) * C_map ^ (2 * J) ≤ (X : ℝ) →
      let H := M₀ ^ J * 2 ^ (L₁ * J)
      let lo := Nat.floor ((X : ℝ) / C_map ^ J)
      let hi := Nat.ceil ((X : ℝ) * C_map ^ J)
      let arm₀ := fun x : ℕ => (leaf J (x % H)).eval₀ w J (leafParam J x)
      let arm₁ := fun x : ℕ => (leaf J (x % H)).eval₁ w J (leafParam J x)
      (((Finset.Ico X (2 * X)).filter (fun x => g x ≠ g (x + 1))).card : ℝ) ≤
        (((Finset.Ico X (2 * X)).filter (fun x => (leaf J (x % H)).merged = false ∧
            g (arm₀ x).toNat ≠ g (arm₁ x).toNat ∧
            ((X : ℝ) / A ^ J ≤ (arm₀ x : ℝ) ∧ (arm₀ x : ℝ) ≤ 2 * (X : ℝ) * A ^ J) ∧
            ((X : ℝ) / A ^ J ≤ (arm₁ x : ℝ) ∧ (arm₁ x : ℝ) ≤ 2 * (X : ℝ) * A ^ J))).card : ℝ) +
        (2 * J * H : ℝ) *
          (((Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))).card : ℝ)

/-- Build the leaf-indexed guarantee from steering parameters. -/
noncomputable def SteerParams.toLeafSteeringGuarantee {P Q : AffineForm} (sp : SteerParams P Q)
    (hK_box : ∀ st : ArmState, sp.inSmallSet st = false → sp.K < sp.V st) :
    LeafSteeringGuarantee P Q where
  M₀ := sp.D.M
  w := sp.D.red.Q₁.a
  j := sp.D.j
  L₁ := sp.L₁
  hM₀ := sp.D.hM_def
  hw_odd := sp.D.red.hQ₁_odd
  hL₁ := le_trans sp.hL₀ (le_max_left _ _)
  η := sp.η
  hη_pos := sp.η_pos
  hη_lt := sp.η_lt_one
  C_surv := sp.C_surv
  C_map := sp.C_map
  A := (sp.A_blk : ℝ)
  hC_surv := by unfold SteerParams.C_surv; linarith [sp.A_gt_one]
  hC_map := sp.C_map_ge_one
  hA := by exact_mod_cast (show 1 ≤ sp.A_blk by have := sp.A_blk_ge; omega)
  C₂ := HartLeaf.Steer.C₂ sp
  leaf := sp.leafState
  leafBits := sp.leafBits
  leafParam := sp.leafParam
  leaf_class := sp.leaf_class
  leaf_coeff := fun J h =>
    HartLeaf.Steer.leaf_coeff_bounds sp J (Nat.mod_lt h (Nat.pow_pos sp.D.hM_pos)) (h / sp.D.M ^ J)
  surv := fun J hJ => sp.alive_classes_bound hJ hK_box
  adj_leaf := fun hdef J hJ X hX => sp.adj_card_le_leaf hdef hJ hX

/-- **Every pair with `P.norm ≠ Q.norm` has a leaf-indexed steering guarantee** (Hart Part II
§6 with the leaf forms (13), on top of the landed steering of Part I §§2–3). -/
theorem exists_leafSteeringGuarantee (P Q : AffineForm) (hne : P.norm ≠ Q.norm) :
    Nonempty (LeafSteeringGuarantee P Q) := by
  obtain ⟨sp, hK_box⟩ := exists_steerParams_box P Q hne
  exact ⟨sp.toLeafSteeringGuarantee hK_box⟩

end CollatzConjecture.AffineCriterion

#print axioms CollatzConjecture.AffineCriterion.exists_leafSteeringGuarantee
