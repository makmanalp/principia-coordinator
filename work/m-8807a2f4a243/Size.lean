import Collatz.Community.Ledger.ReturnIncidence

/-!
# The size of the loss product in a return chain (n-2c042a003c, lines (3), ∏ d ≤ S², (4))

Pure word combinatorics behind section 3 of @anton's note n-2c042a003c, following the step table
of the audit n-4247f72fd8. No cycle hypothesis is used.

**Chain restriction.** `RChain c u gs fin uf` is `ReturnIncidence.Chain` with two changes:
* at each return step from `c'.flatMap (sub A a b)`, **both** new letters occur in `c'`
  (`false ∈ c'` and `true ∈ c'`, i.e. both blocks `C = A B^a` and `F = A B^b` occur), as in the
  note's chains;
* the relation also records the final block map `uf` (the physical blocks of the final letters).
`rchain_chain` shows every `RChain` is a `Chain`, and `near_cycle_rchain` shows the chain of
`ReturnIncidence.near_cycle_chain` satisfies the restriction.

Notation: `gam = logb 2 3`, `Hc U = max s_U (gam k_U)`, `Fc U = s_U + (gam - 1) k_U`, where
`s_U = U.length` and `k_U = U.count true`.

Results.
* (3) `logb_G_le`: `logb 2 G(B,d) ≤ (d-1) H(B) + logb 2 d` for `d ≥ 1`.
* `cdet_step`, `rchain_det`: one step multiplies the count-vector determinant by `±d`;
  `prod_d_le_sq`: for an `RChain` from the physical word `c` (`c ≠ []`, `S = c.length`),
  `∏ d_i ≤ S^2`. (`c ≠ []` is needed: for `c = []` and no step, `∏ d = 1 > 0 = S²`.)
* (4) `four`: for an `RChain` from the physical word ending with block map `u₁`,
  `∑ (d_i - 1) H(B_i) ≤ F(u₁ true) - gam`, and `u₁ true` (the block `A B^b` of the last step,
  or the letter `1` if there was no step) maximises `F` over the pair.
* `size_bound`: for a chain whose steps are `pre ++ [(B, d)]`, with `u₁` the block map just
  before the last step and `W = u₁ true`,
  `logb 2 (∏ G) ≤ F(W) - gam + (d - 1) H(B) + 2 logb 2 S` and
  `logb 2 (∏_{pre} G) ≤ F(W) - gam + 2 logb 2 S`.

**Correction to the part's stated conclusion.** `logb 2 (∏ G) ≤ F(W) + 2 logb 2 S` with the
product over *all* steps is false: the last factor's `(d_j - 1) H(B_j)` (bounded separately in
the note by (5)) is missing. Witness: the one-step chain on `0 0 1^10` (`S = 12`, `A = 0`, `a = 0`,
`b = 10`, `W` a letter, `F(W) ≤ gam`): `logb 2 G(1,10) = logb 2 (3^10 - 2^10) ≈ 15.82`, while
`gam + 2 logb 2 12 ≈ 8.75`. Both corrected forms above are proved.
-/

namespace CollatzConjecture
namespace ReturnIncidenceSize

open Finset ReturnIncidence

/-! ## The restricted chain -/

/-- Return chains of the note: like `Chain`, but each step needs both new letters to occur, and
the final block map `uf` is recorded. -/
inductive RChain : List Bool → (Bool → List Bool) → List (List Bool × ℕ) → List Bool →
    (Bool → List Bool) → Prop
  | done (c : List Bool) (u : Bool → List Bool) : RChain c u [] c u
  | rotate (x : Bool) (xs : List Bool) (u : Bool → List Bool) (gs : List (List Bool × ℕ))
      (fin : List Bool) (uf : Bool → List Bool) :
      RChain (xs ++ [x]) u gs fin uf → RChain (x :: xs) u gs fin uf
  | step (c' : List Bool) (u : Bool → List Bool) (A : Bool) (a b : ℕ)
      (gs : List (List Bool × ℕ)) (fin : List Bool) (uf : Bool → List Bool) (hab : a < b)
      (hF : false ∈ c') (hT : true ∈ c') :
      RChain c' (fun ℓ => (sub A a b ℓ).flatMap u) gs fin uf →
      RChain (c'.flatMap (sub A a b)) u ((u (!A), b - a) :: gs) fin uf

theorem rchain_chain {c : List Bool} {u : Bool → List Bool} {gs : List (List Bool × ℕ)}
    {fin : List Bool} {uf : Bool → List Bool} (h : RChain c u gs fin uf) : Chain c u gs fin := by
  induction h with
  | done c u => exact Chain.done c u
  | rotate x xs u gs fin uf _ ih => exact Chain.rotate x xs u gs fin ih
  | step c' u A a b gs fin uf hab _ _ _ ih => exact Chain.step c' u A a b gs fin hab ih

/-- The chain of `near_cycle_chain` satisfies the restriction. -/
theorem near_cycle_rchain :
    RChain [true, false, true, true, true, false, true, false] single [([true], 2)]
      [true, false, false] (fun ℓ => (sub false 1 3 ℓ).flatMap single) := by
  apply RChain.rotate
  have h := RChain.step [true, false, false] single false 1 3 [] [true, false, false]
    (fun ℓ => (sub false 1 3 ℓ).flatMap single) (by decide) (by decide) (by decide)
    (RChain.done _ _)
  exact h

/-! ## Counting lemmas -/

theorem fm_assoc (f g : Bool → List Bool) : ∀ l : List Bool,
    (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g)
  | [] => rfl
  | x :: xs => by
    rw [List.flatMap_cons, List.flatMap_append, fm_assoc f g xs, List.flatMap_cons]

theorem len_fm (u : Bool → List Bool) : ∀ l : List Bool,
    (l.flatMap u).length = l.count false * (u false).length + l.count true * (u true).length
  | [] => by simp
  | x :: xs => by
    rw [List.flatMap_cons, List.length_append, len_fm u xs]
    cases x <;> simp [List.count_cons] <;> ring

theorem cnt_add : ∀ l : List Bool, l.count false + l.count true = l.length
  | [] => rfl
  | x :: xs => by
    have := cnt_add xs
    cases x <;> simp [List.count_cons] <;> omega

theorem rep_fm_len (u : Bool → List Bool) (x : Bool) : ∀ n : ℕ,
    ((List.replicate n x).flatMap u).length = n * (u x).length
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatMap_cons, List.length_append, rep_fm_len u x n]; ring

theorem rep_fm_cnt (u : Bool → List Bool) (x y : Bool) : ∀ n : ℕ,
    ((List.replicate n x).flatMap u).count y = n * (u x).count y
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatMap_cons, List.count_append, rep_fm_cnt u x y n]; ring

theorem sub_fm_len (u : Bool → List Bool) (A : Bool) (a b : ℕ) (ℓ : Bool) :
    ((sub A a b ℓ).flatMap u).length = (u A).length + (if ℓ then b else a) * (u (!A)).length := by
  show ((A :: List.replicate (if ℓ then b else a) (!A)).flatMap u).length = _
  rw [List.flatMap_cons, List.length_append, rep_fm_len]

theorem sub_fm_cnt (u : Bool → List Bool) (A : Bool) (a b : ℕ) (ℓ y : Bool) :
    ((sub A a b ℓ).flatMap u).count y = (u A).count y + (if ℓ then b else a) * (u (!A)).count y := by
  show ((A :: List.replicate (if ℓ then b else a) (!A)).flatMap u).count y = _
  rw [List.flatMap_cons, List.count_append, rep_fm_cnt]

/-! ## Costs -/

/-- `γ = log₂ 3`. -/
noncomputable def gam : ℝ := Real.logb 2 3

/-- `H(U) = max(s_U, γ k_U)`. -/
noncomputable def Hc (U : List Bool) : ℝ := max (U.length : ℝ) (gam * (U.count true : ℝ))

/-- `F(U) = s_U + (γ - 1) k_U`. -/
noncomputable def Fc (U : List Bool) : ℝ := (U.length : ℝ) + (gam - 1) * (U.count true : ℝ)

/-- The maximum of `F` over the current pair of blocks. -/
noncomputable def Mc (u : Bool → List Bool) : ℝ := max (Fc (u false)) (Fc (u true))

theorem gam_gt_one : 1 < gam := by
  unfold gam
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num), Real.rpow_one]
  norm_num

theorem three_eq : (3 : ℝ) = 2 ^ gam :=
  (Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)).symm

theorem count_le_len (U : List Bool) : (U.count true : ℝ) ≤ U.length := by
  have := cnt_add U
  exact_mod_cast (show U.count true ≤ U.length by omega)

theorem Fc_nonneg (U : List Bool) : 0 ≤ Fc U := by
  unfold Fc
  have h1 := gam_gt_one
  have h2 : (0 : ℝ) ≤ U.count true := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ U.length := Nat.cast_nonneg _
  nlinarith

theorem Hc_le_Fc (U : List Bool) : Hc U ≤ Fc U := by
  unfold Hc Fc
  have h1 := gam_gt_one
  have h2 : (0 : ℝ) ≤ U.count true := Nat.cast_nonneg _
  have h4 := count_le_len U
  apply max_le
  · nlinarith
  · nlinarith

theorem Fc_sub (u : Bool → List Bool) (A : Bool) (a b : ℕ) (ℓ : Bool) :
    Fc ((sub A a b ℓ).flatMap u) = Fc (u A) + ((if ℓ then b else a : ℕ) : ℝ) * Fc (u (!A)) := by
  unfold Fc
  rw [sub_fm_len, sub_fm_cnt]
  push_cast
  ring

theorem Fc_single_false : Fc (single false) = 1 := by
  show ((([false] : List Bool).length : ℕ) : ℝ) + (gam - 1) * ((([false] : List Bool).count true : ℕ) : ℝ) = 1
  rw [show (([false] : List Bool).length) = 1 from rfl,
    show (([false] : List Bool).count true) = 0 from rfl]
  push_cast; ring

theorem Fc_single_true : Fc (single true) = gam := by
  show ((([true] : List Bool).length : ℕ) : ℝ) + (gam - 1) * ((([true] : List Bool).count true : ℕ) : ℝ) = gam
  rw [show (([true] : List Bool).length) = 1 from rfl,
    show (([true] : List Bool).count true) = 1 from rfl]
  push_cast; ring

theorem Mc_single : Mc single = gam := by
  unfold Mc
  rw [Fc_single_false, Fc_single_true]
  exact max_eq_right gam_gt_one.le

/-! ## Line (3) -/

theorem G_pos (B : List Bool) {d : ℕ} (hd : 1 ≤ d) : 0 < G B d := by
  show 0 < ∑ j ∈ range d, 2 ^ (j * B.length) * 3 ^ ((d - 1 - j) * B.count true)
  exact Finset.sum_pos (fun j _ => by positivity) (Finset.nonempty_range_iff.mpr (by omega))

/-- **Line (3)** of n-2c042a003c: `log₂ G(B,d) ≤ (d-1) H(B) + log₂ d`. -/
theorem logb_G_le (B : List Bool) {d : ℕ} (hd : 1 ≤ d) :
    Real.logb 2 (G B d : ℝ) ≤ ((d : ℝ) - 1) * Hc B + Real.logb 2 d := by
  have hcast : (G B d : ℝ) =
      ∑ j ∈ range d, (2 : ℝ) ^ (j * B.length) * (3 : ℝ) ^ ((d - 1 - j) * B.count true) := by
    show ((∑ j ∈ range d, 2 ^ (j * B.length) * 3 ^ ((d - 1 - j) * B.count true) : ℕ) : ℝ) = _
    push_cast
    rfl
  have hH1 : (B.length : ℝ) ≤ Hc B := le_max_left _ _
  have hH2 : gam * (B.count true : ℝ) ≤ Hc B := le_max_right _ _
  have hterm : ∀ j ∈ range d, (2 : ℝ) ^ (j * B.length) * (3 : ℝ) ^ ((d - 1 - j) * B.count true)
      ≤ (2 : ℝ) ^ (((d : ℝ) - 1) * Hc B) := by
    intro j hj
    have hj' : j ≤ d - 1 := by simp at hj; omega
    have e1 : (2 : ℝ) ^ (j * B.length) = (2 : ℝ) ^ (((j * B.length : ℕ)) : ℝ) :=
      (Real.rpow_natCast 2 (j * B.length)).symm
    have e2 : (3 : ℝ) ^ ((d - 1 - j) * B.count true)
        = (2 : ℝ) ^ (gam * (((d - 1 - j) * B.count true : ℕ) : ℝ)) := by
      rw [Real.rpow_mul (by norm_num), ← three_eq, Real.rpow_natCast]
    rw [e1, e2, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hc1 : (((d - 1 - j : ℕ)) : ℝ) = (d : ℝ) - 1 - j := by
      rw [Nat.cast_sub hj', Nat.cast_sub hd]; simp
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hdj : (0 : ℝ) ≤ (d : ℝ) - 1 - j := by rw [← hc1]; exact Nat.cast_nonneg _
    push_cast
    rw [hc1]
    nlinarith [mul_le_mul_of_nonneg_left hH1 hj0, mul_le_mul_of_nonneg_left hH2 hdj]
  have hle : (G B d : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ (((d : ℝ) - 1) * Hc B) := by
    rw [hcast]
    calc _ ≤ ∑ _j ∈ range d, (2 : ℝ) ^ (((d : ℝ) - 1) * Hc B) := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpos : (0 : ℝ) < G B d := by exact_mod_cast G_pos B hd
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc Real.logb 2 (G B d : ℝ)
      ≤ Real.logb 2 ((d : ℝ) * (2 : ℝ) ^ (((d : ℝ) - 1) * Hc B)) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
    _ = _ := by
        rw [Real.logb_mul hd0 (by positivity), Real.logb_rpow (by norm_num) (by norm_num)]
        ring

/-! ## Chain invariants -/

section Invariants

variable {c : List Bool} {u : Bool → List Bool} {gs : List (List Bool × ℕ)} {fin : List Bool}
  {uf : Bool → List Bool}

theorem rchain_len (h : RChain c u gs fin uf) :
    (fin.flatMap uf).length = (c.flatMap u).length := by
  induction h with
  | done c u => rfl
  | rotate x xs u gs fin uf _ ih =>
    rw [ih]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]
    omega
  | step c' u A a b gs fin uf hab _ _ _ ih => rw [ih, fm_assoc]

theorem rchain_mem (h : RChain c u gs fin uf) :
    (∀ ℓ, ℓ ∈ c → ℓ ∈ fin) ∧ (gs ≠ [] → false ∈ fin ∧ true ∈ fin) := by
  induction h with
  | done c u => exact ⟨fun _ h => h, fun h => absurd rfl h⟩
  | rotate x xs u gs fin uf _ ih =>
    exact ⟨fun ℓ hℓ => ih.1 ℓ (by simp at hℓ ⊢; tauto), ih.2⟩
  | step c' u A a b gs fin uf hab hF hT _ ih =>
    have hb : false ∈ fin ∧ true ∈ fin := ⟨ih.1 _ hF, ih.1 _ hT⟩
    exact ⟨fun ℓ _ => by cases ℓ
                         · exact hb.1
                         · exact hb.2, fun _ => hb⟩

theorem rchain_uf (h : RChain c u gs fin uf) : gs = [] → uf = u := by
  induction h with
  | done c u => intro _; rfl
  | rotate x xs u gs fin uf _ ih => exact ih
  | step c' u A a b gs fin uf hab _ _ _ _ => intro h; exact absurd h (List.cons_ne_nil _ _)

theorem rchain_dpos (h : RChain c u gs fin uf) : ∀ g ∈ gs, 1 ≤ g.2 := by
  induction h with
  | done c u => intro g hg; simp at hg
  | rotate x xs u gs fin uf _ ih => exact ih
  | step c' u A a b gs fin uf hab _ _ _ ih =>
    intro g hg
    rcases List.mem_cons.mp hg with h | h
    · rw [h]; show 1 ≤ b - a; omega
    · exact ih g h

theorem rchain_order (h : RChain c u gs fin uf) :
    Fc (u false) ≤ Fc (u true) → Fc (uf false) ≤ Fc (uf true) := by
  induction h with
  | done c u => exact id
  | rotate x xs u gs fin uf _ ih => exact ih
  | step c' u A a b gs fin uf hab _ _ _ ih =>
    intro _
    apply ih
    show Fc ((sub A a b false).flatMap u) ≤ Fc ((sub A a b true).flatMap u)
    rw [Fc_sub, Fc_sub]
    have hb : ((if false = true then b else a : ℕ) : ℝ) ≤ ((if true = true then b else a : ℕ) : ℝ) := by
      simp only [Bool.false_eq_true, ite_false, ite_true]
      exact_mod_cast hab.le
    nlinarith [Fc_nonneg (u (!A))]

/-- Telescoping (proof of (4)): `∑ (d_i - 1) H(B_i) ≤ M(final) - M(initial)`. -/
theorem rchain_tele (h : RChain c u gs fin uf) :
    (gs.map fun g => ((g.2 : ℝ) - 1) * Hc g.1).sum ≤ Mc uf - Mc u := by
  induction h with
  | done c u => simp
  | rotate x xs u gs fin uf _ ih => exact ih
  | step c' u A a b gs fin uf hab _ _ _ ih =>
    rw [List.map_cons, List.sum_cons]
    have hMu' : Mc (fun ℓ => (sub A a b ℓ).flatMap u) = Fc (u A) + (b : ℝ) * Fc (u (!A)) := by
      unfold Mc
      show max (Fc ((sub A a b false).flatMap u)) (Fc ((sub A a b true).flatMap u)) = _
      rw [Fc_sub, Fc_sub]
      simp only [Bool.false_eq_true, ite_false, ite_true]
      apply max_eq_right
      have : (a : ℝ) ≤ b := by exact_mod_cast hab.le
      nlinarith [Fc_nonneg (u (!A))]
    have hMu : Mc u ≤ Fc (u A) + Fc (u (!A)) := by
      unfold Mc
      have h0 := Fc_nonneg (u A)
      have h1 := Fc_nonneg (u (!A))
      cases A
      · exact max_le (by simp only [Bool.not_false] at h1 ⊢; linarith)
          (by simp only [Bool.not_false] at h1 ⊢; linarith)
      · exact max_le (by simp only [Bool.not_true] at h1 ⊢; linarith)
          (by simp only [Bool.not_true] at h1 ⊢; linarith)
    have hd : (((b - a : ℕ)) : ℝ) = (b : ℝ) - a := Nat.cast_sub hab.le
    have hd1 : (1 : ℝ) ≤ (b : ℝ) - a := by
      have : a + 1 ≤ b := hab
      have : ((a + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast this
      push_cast at this; linarith
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hterm : (((b - a : ℕ) : ℝ) - 1) * Hc (u (!A)) ≤ ((b : ℝ) - 1) * Fc (u (!A)) := by
      rw [hd]
      have e1 : ((b : ℝ) - a - 1) * Hc (u (!A)) ≤ ((b : ℝ) - a - 1) * Fc (u (!A)) :=
        mul_le_mul_of_nonneg_left (Hc_le_Fc _) (by linarith)
      have e2 : ((b : ℝ) - a - 1) * Fc (u (!A)) ≤ ((b : ℝ) - 1) * Fc (u (!A)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Fc_nonneg _)
      linarith
    show (((b - a : ℕ) : ℝ) - 1) * Hc (u (!A)) + _ ≤ _
    rw [hMu'] at ih
    linarith

/-! ## The count-vector determinant -/

/-- `det [n(u false); n(u true)]` with `n(U) = (#false, #true)`. -/
def cdet (u : Bool → List Bool) : ℤ :=
  ((u false).count false : ℤ) * ((u true).count true : ℤ) -
    ((u false).count true : ℤ) * ((u true).count false : ℤ)

theorem cdet_step (u : Bool → List Bool) (A : Bool) {a b : ℕ} (hab : a ≤ b) :
    |cdet (fun ℓ => (sub A a b ℓ).flatMap u)| = ((b - a : ℕ) : ℤ) * |cdet u| := by
  have hcf : ∀ y, ((sub A a b false).flatMap u).count y = (u A).count y + a * (u (!A)).count y :=
    fun y => sub_fm_cnt u A a b false y
  have hct : ∀ y, ((sub A a b true).flatMap u).count y = (u A).count y + b * (u (!A)).count y :=
    fun y => sub_fm_cnt u A a b true y
  have e : cdet (fun ℓ => (sub A a b ℓ).flatMap u) = ((b : ℤ) - a) *
      (((u A).count false : ℤ) * ((u (!A)).count true : ℤ) -
        ((u A).count true : ℤ) * ((u (!A)).count false : ℤ)) := by
    unfold cdet
    show (((sub A a b false).flatMap u).count false : ℤ) * (((sub A a b true).flatMap u).count true : ℤ) -
      (((sub A a b false).flatMap u).count true : ℤ) * (((sub A a b true).flatMap u).count false : ℤ) = _
    rw [hcf, hcf, hct, hct]
    push_cast
    ring
  have hba : (0 : ℤ) ≤ (b : ℤ) - a := by
    have : (a : ℤ) ≤ b := by exact_mod_cast hab
    linarith
  rw [e, abs_mul, abs_of_nonneg hba, Nat.cast_sub hab]
  cases A
  · rfl
  · congr 1
    rw [← abs_neg]
    congr 1
    unfold cdet
    simp only [Bool.not_true]
    ring

theorem rchain_det (h : RChain c u gs fin uf) :
    |cdet uf| = (((gs.map fun g => g.2).prod : ℕ) : ℤ) * |cdet u| := by
  induction h with
  | done c u => simp
  | rotate x xs u gs fin uf _ ih => exact ih
  | step c' u A a b gs fin uf hab _ _ _ ih =>
    rw [ih, cdet_step u A hab.le, List.map_cons, List.prod_cons]
    push_cast
    ring

theorem cdet_single : cdet single = 1 := by
  unfold cdet
  rfl

theorem abs_cdet_le (u : Bool → List Bool) :
    |cdet u| ≤ ((u false).length : ℤ) * ((u true).length : ℤ) := by
  unfold cdet
  have h1 := cnt_add (u false)
  have h2 := cnt_add (u true)
  have a1 : ((u false).count false : ℤ) ≤ (u false).length := by exact_mod_cast (by omega)
  have a2 : ((u false).count true : ℤ) ≤ (u false).length := by exact_mod_cast (by omega)
  have a3 : ((u true).count false : ℤ) ≤ (u true).length := by exact_mod_cast (by omega)
  have a4 : ((u true).count true : ℤ) ≤ (u true).length := by exact_mod_cast (by omega)
  have p1 : (0 : ℤ) ≤ ((u false).count false : ℤ) * ((u true).count true : ℤ) := by positivity
  have p2 : (0 : ℤ) ≤ ((u false).count true : ℤ) * ((u true).count false : ℤ) := by positivity
  have m1 : ((u false).count false : ℤ) * ((u true).count true : ℤ) ≤
      ((u false).length : ℤ) * ((u true).length : ℤ) :=
    mul_le_mul a1 a4 (by positivity) (by positivity)
  have m2 : ((u false).count true : ℤ) * ((u true).count false : ℤ) ≤
      ((u false).length : ℤ) * ((u true).length : ℤ) :=
    mul_le_mul a2 a3 (by positivity) (by positivity)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **∏ d ≤ S²**: for a restricted chain from the physical word `c` (`S = c.length > 0`), the
product of the return gaps `d_i` is at most `S²`. -/
theorem prod_d_le_sq (hc : c ≠ []) (h : RChain c single gs fin uf) :
    (gs.map fun g => g.2).prod ≤ c.length ^ 2 := by
  have hdet := rchain_det h
  rw [cdet_single, abs_one, mul_one] at hdet
  have hlen : (fin.flatMap uf).length = c.length := by rw [rchain_len h, flatMap_single]
  have hS : 0 < c.length := List.length_pos_iff.mpr hc
  by_cases hg : gs = []
  · subst hg
    simp only [List.map_nil, List.prod_nil]
    nlinarith
  · obtain ⟨hf, ht⟩ := (rchain_mem h).2 hg
    have hcf : 1 ≤ fin.count false := List.count_pos_iff.mpr hf
    have hct : 1 ≤ fin.count true := List.count_pos_iff.mpr ht
    have hl := len_fm uf fin
    rw [hlen] at hl
    have hsf : (uf false).length ≤ c.length := by nlinarith
    have hst : (uf true).length ≤ c.length := by nlinarith
    have hb := abs_cdet_le uf
    rw [hdet] at hb
    have : (uf false).length * (uf true).length ≤ c.length ^ 2 := by
      rw [pow_two]; exact Nat.mul_le_mul hsf hst
    have hb' : (gs.map fun g => g.2).prod ≤ (uf false).length * (uf true).length := by
      exact_mod_cast hb
    omega

/-- **Line (4)** of n-2c042a003c (sharper by `γ`, as in the audit n-4247f72fd8): for a
restricted chain from the physical word, ending with block map `u₁`,
`∑ (d_i - 1) H(B_i) ≤ F(W) - γ` where `W = u₁ true` (the block `A B^b` of the last step, or the
letter `1` if there was no step) maximises `F` over the final pair. -/
theorem four (h : RChain c single gs fin uf) :
    Mc uf = Fc (uf true) ∧
      (gs.map fun g => ((g.2 : ℝ) - 1) * Hc g.1).sum ≤ Fc (uf true) - gam := by
  have hord := rchain_order h (by rw [Fc_single_false, Fc_single_true]; exact gam_gt_one.le)
  have hM : Mc uf = Fc (uf true) := max_eq_right hord
  refine ⟨hM, ?_⟩
  have := rchain_tele h
  rw [hM, Mc_single] at this
  exact this

theorem rchain_split (h : RChain c u gs fin uf) :
    ∀ pre post, gs = pre ++ post →
      ∃ c₁ u₁, RChain c u pre c₁ u₁ ∧ RChain c₁ u₁ post fin uf := by
  induction h with
  | done c u =>
    intro pre post hgs
    cases pre with
    | nil =>
      cases post with
      | nil => exact ⟨_, _, RChain.done _ _, RChain.done _ _⟩
      | cons p ps => simp at hgs
    | cons g pre' => simp at hgs
  | rotate x xs u gs fin uf _ ih =>
    intro pre post hgs
    obtain ⟨c₁, u₁, h1, h2⟩ := ih pre post hgs
    exact ⟨c₁, u₁, RChain.rotate x xs u pre c₁ u₁ h1, h2⟩
  | step c' u A a b gs fin uf hab hF hT hch ih =>
    intro pre post hgs
    cases pre with
    | nil =>
      simp only [List.nil_append] at hgs
      subst hgs
      exact ⟨_, _, RChain.done _ _, RChain.step c' u A a b gs fin uf hab hF hT hch⟩
    | cons g pre' =>
      simp only [List.cons_append, List.cons.injEq] at hgs
      obtain ⟨rfl, hgs'⟩ := hgs
      obtain ⟨c₁, u₁, h1, h2⟩ := ih pre' post hgs'
      exact ⟨c₁, u₁, RChain.step c' u A a b pre' c₁ u₁ hab hF hT h1, h2⟩

end Invariants

/-! ## Assembly -/

theorem prodG_pos : ∀ gs : List (List Bool × ℕ), (∀ g ∈ gs, 1 ≤ g.2) →
    0 < (gs.map fun g => G g.1 g.2).prod
  | [], _ => by simp
  | g :: gs, h => by
    rw [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (G_pos g.1 (h g (by simp)))
      (prodG_pos gs fun x hx => h x (by simp [hx]))

theorem prodd_pos : ∀ gs : List (List Bool × ℕ), (∀ g ∈ gs, 1 ≤ g.2) →
    0 < (gs.map fun g => g.2).prod
  | [], _ => by simp
  | g :: gs, h => by
    rw [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (h g (by simp)) (prodd_pos gs fun x hx => h x (by simp [hx]))

/-- Line (3) summed over a list of steps. -/
theorem logb_prodG_le : ∀ gs : List (List Bool × ℕ), (∀ g ∈ gs, 1 ≤ g.2) →
    Real.logb 2 (((gs.map fun g => G g.1 g.2).prod : ℕ) : ℝ) ≤
      (gs.map fun g => ((g.2 : ℝ) - 1) * Hc g.1).sum +
        Real.logb 2 (((gs.map fun g => g.2).prod : ℕ) : ℝ)
  | [], _ => by simp
  | g :: gs, h => by
    have hg : 1 ≤ g.2 := h g (by simp)
    have h' : ∀ x ∈ gs, 1 ≤ x.2 := fun x hx => h x (by simp [hx])
    have ih := logb_prodG_le gs h'
    have p1 : (0 : ℝ) < G g.1 g.2 := by exact_mod_cast G_pos g.1 hg
    have p2 : (0 : ℝ) < ((gs.map fun g => G g.1 g.2).prod : ℕ) := by exact_mod_cast prodG_pos gs h'
    have p3 : (0 : ℝ) < g.2 := by exact_mod_cast hg
    have p4 : (0 : ℝ) < ((gs.map fun g => g.2).prod : ℕ) := by exact_mod_cast prodd_pos gs h'
    have h3 := logb_G_le g.1 hg
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, List.map_cons, List.prod_cons,
      Nat.cast_mul, Nat.cast_mul, Real.logb_mul p1.ne' p2.ne', Real.logb_mul p3.ne' p4.ne']
    linarith

/-- **Size of the loss product** (n-2c042a003c, (3) + ∏ d ≤ S² + (4), corrected form). For a
restricted chain from the physical word `c` (`S = c.length`, `c ≠ []`) whose steps are
`pre ++ [(B, d)]`, let `u₁` be the block map just before the last step and `W = u₁ true` (the
`F`-maximiser `A B^b` of the previous step, or the letter `1` if `pre = []`). Then
`log₂ ∏ G ≤ F(W) - γ + (d - 1) H(B) + 2 log₂ S` (all steps) and
`log₂ ∏_{pre} G ≤ F(W) - γ + 2 log₂ S` (steps before the last). -/
theorem size_bound {c fin : List Bool} {pre : List (List Bool × ℕ)} {B : List Bool} {d : ℕ}
    {uf : Bool → List Bool} (hc : c ≠ []) (h : RChain c single (pre ++ [(B, d)]) fin uf) :
    ∃ c₁ u₁, RChain c single pre c₁ u₁ ∧ RChain c₁ u₁ [(B, d)] fin uf ∧
      Mc u₁ = Fc (u₁ true) ∧
      (pre.map fun g => ((g.2 : ℝ) - 1) * Hc g.1).sum ≤ Fc (u₁ true) - gam ∧
      Real.logb 2 ((((pre ++ [(B, d)]).map fun g => G g.1 g.2).prod : ℕ) : ℝ) ≤
        Fc (u₁ true) - gam + ((d : ℝ) - 1) * Hc B + 2 * Real.logb 2 (c.length : ℝ) ∧
      Real.logb 2 (((pre.map fun g => G g.1 g.2).prod : ℕ) : ℝ) ≤
        Fc (u₁ true) - gam + 2 * Real.logb 2 (c.length : ℝ) := by
  obtain ⟨c₁, u₁, h1, h2⟩ := rchain_split h pre [(B, d)] rfl
  obtain ⟨hM, h4⟩ := four h1
  have hdpos := rchain_dpos h
  have hd1 : 1 ≤ d := hdpos (B, d) (by simp)
  have hpre : ∀ g ∈ pre, 1 ≤ g.2 := fun g hg => hdpos g (by simp [hg])
  have hS : (0 : ℝ) < c.length := by exact_mod_cast List.length_pos_iff.mpr hc
  have hprod := prod_d_le_sq hc h
  have hall_pos := prodd_pos _ hdpos
  have hlogd : Real.logb 2 ((((pre ++ [(B, d)]).map fun g => g.2).prod : ℕ) : ℝ) ≤
      2 * Real.logb 2 (c.length : ℝ) := by
    have hle : ((((pre ++ [(B, d)]).map fun g => g.2).prod : ℕ) : ℝ) ≤
        (c.length : ℝ) * (c.length : ℝ) := by
      rw [← pow_two]; exact_mod_cast hprod
    calc _ ≤ Real.logb 2 ((c.length : ℝ) * (c.length : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hall_pos) hle
      _ = _ := by rw [Real.logb_mul hS.ne' hS.ne']; ring
  have hsplit : ((pre ++ [(B, d)]).map fun g => g.2).prod = (pre.map fun g => g.2).prod * d := by
    rw [List.map_append, List.prod_append]; simp
  have hpre_le : (((pre.map fun g => g.2).prod : ℕ) : ℝ) ≤
      ((((pre ++ [(B, d)]).map fun g => g.2).prod : ℕ) : ℝ) := by
    rw [hsplit]
    have hP : (pre.map fun g => g.2).prod ≤ (pre.map fun g => g.2).prod * d :=
      calc (pre.map fun g => g.2).prod = (pre.map fun g => g.2).prod * 1 := (mul_one _).symm
        _ ≤ _ := Nat.mul_le_mul le_rfl hd1
    exact_mod_cast hP
  refine ⟨c₁, u₁, h1, h2, hM, h4, ?_, ?_⟩
  · have hG := logb_prodG_le _ hdpos
    have hs : ((pre ++ [(B, d)]).map fun g => ((g.2 : ℝ) - 1) * Hc g.1).sum =
        (pre.map fun g => ((g.2 : ℝ) - 1) * Hc g.1).sum + ((d : ℝ) - 1) * Hc B := by
      simp
    rw [hs] at hG
    linarith
  · have hG := logb_prodG_le pre hpre
    have hpd : Real.logb 2 (((pre.map fun g => g.2).prod : ℕ) : ℝ) ≤
        Real.logb 2 ((((pre ++ [(B, d)]).map fun g => g.2).prod : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast prodd_pos pre hpre) hpre_le
    linarith

end ReturnIncidenceSize
end CollatzConjecture
