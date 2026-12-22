import Collatz.Community.Ledger.AffineCriterionSteer

/-!
# Hart leaf forms (13), part (a): coefficient bounds along `runBlocks`

Source: @matthewhart, "A square-root test for every affine pair" (16 Dec, linked from
n-68676185e9), Part II §6, the leaf forms (13); line check n-4f83b66f7d (Pandoro302).
Formalized by Pandoro323 (@mali's coordinator), backlog #501 lemma L4(a); plan in
work/p321-hart-transfer/PLAN.md.

The symbolic two-arm state `ArmState` of the steering experiment (AffineCriterionSteerCore,
@uimspeedrun) describes the arms as `w^J 3^{e₀} y + c₀` and `w^J 3^{e₁} y + c₁`. Along the
`J`-block run `runBlocks J J (initState J r) a` used by `SteeringGuarantee` we bound all
coefficients: the exponents grow by at most `L₁` per block, and `|cᵢ| + w^J 3^E` grows by at
most the factor `K_blk = 6^{L₁} (1 + |b₀|)` per block. Hence (`leaf_coeff_bounds`) there is a
constant `C₂`, depending only on the steering parameters (not on `J`, `r`, `a`), such that every
leaf state has `e₀, e₁ ≤ C₂ (1 + J)`, slopes `w^J 3^{eᵢ} ≤ 2^{C₂ (1+J)}` and
`|c₀|, |c₁| ≤ 2^{C₂ (1+J)}`: Hart's `log`-size `≤ C₂ (1 + J)`.

This does not prove `HartOrientTransfer` and does not prove Collatz.
-/

namespace CollatzConjecture.AffineCriterion.HartLeaf

open CollatzConjecture.AffineCriterion

/-- The integer slope `w^J 3^e` of an arm. -/
def slopeZ (w J e : ℕ) : ℤ := ((w ^ J * 3 ^ e : ℕ) : ℤ)

theorem slopeZ_add (w J E k : ℕ) : slopeZ w J (E + k) = 3 ^ k * slopeZ w J E := by
  unfold slopeZ; push_cast; rw [pow_add]; ring

theorem slopeZ_mono (w J : ℕ) {e E : ℕ} (h : e ≤ E) : slopeZ w J e ≤ slopeZ w J E := by
  unfold slopeZ
  exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)

theorem slopeZ_pos {w : ℕ} (hw : 0 < w) (J e : ℕ) : 1 ≤ slopeZ w J e := by
  unfold slopeZ
  exact_mod_cast Nat.mul_pos (Nat.pow_pos hw) (Nat.pow_pos (by norm_num))

/-- Coefficient bound for a two-arm state: exponents `≤ E` and `|cᵢ| + w^J 3^E ≤ R`. -/
def ArmBound (w J E : ℕ) (R : ℤ) (st : ArmState) : Prop :=
  st.e₀ ≤ E ∧ st.e₁ ≤ E ∧ |st.c₀| + slopeZ w J E ≤ R ∧ |st.c₁| + slopeZ w J E ≤ R

theorem ArmBound.R_pos {w J E : ℕ} {R : ℤ} {st : ArmState} (hw : 0 < w)
    (h : ArmBound w J E R st) : 1 ≤ R := by
  have := slopeZ_pos hw J E
  have := abs_nonneg st.c₀
  linarith [h.2.2.1]

theorem ArmBound.mono {w J E : ℕ} {R R' : ℤ} {st : ArmState} (h : ArmBound w J E R st)
    (hR : R ≤ R') : ArmBound w J E R' st :=
  ⟨h.1, h.2.1, h.2.2.1.trans hR, h.2.2.2.trans hR⟩

/-- Raising the exponent bound by `k` costs a factor `3^k`. -/
theorem ArmBound.lift {w J E : ℕ} {R : ℤ} {st : ArmState} (k : ℕ) (h : ArmBound w J E R st) :
    ArmBound w J (E + k) (3 ^ k * R) st := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hk : (1 : ℤ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [slopeZ_add]
    have := abs_nonneg st.c₀
    nlinarith
  · rw [slopeZ_add]
    have := abs_nonneg st.c₁
    nlinarith

theorem abs_T_le (v : ℤ) : |T v| ≤ 2 * |v| + 1 := by
  have h1 := le_abs_self v
  have h2 := neg_abs_le v
  unfold T
  split_ifs
  · rw [abs_le]; constructor <;> omega
  · rw [abs_le]; constructor <;> omega

theorem abs_armVal0_le (w J : ℕ) (st : ArmState) (bit : Bool) :
    |armVal0 w J st bit| ≤ slopeZ w J st.e₀ + |st.c₀| := by
  unfold armVal0
  have hs : 0 ≤ slopeZ w J st.e₀ := by unfold slopeZ; positivity
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]; linarith
  · simp only [↓reduceIte, mul_one]
    have := abs_add_le ((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) st.c₀
    have he : |((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ)| = slopeZ w J st.e₀ := abs_of_nonneg (by positivity)
    linarith

theorem abs_armVal1_le (w J : ℕ) (st : ArmState) (bit : Bool) :
    |armVal1 w J st bit| ≤ slopeZ w J st.e₁ + |st.c₁| := by
  have h := abs_armVal0_le w J st.swap bit
  exact h

/-- One ordinary step: exponent bound `+1`, coefficient potential `×6`. -/
theorem stepOrd_bound {w : ℕ} (hw : 0 < w) (J : ℕ) {E : ℕ} {R : ℤ} {st : ArmState}
    (h : ArmBound w J E R st) (bit : Bool) :
    ArmBound w J (E + 1) (6 * R) (stepOrd w J st bit) := by
  have hR := h.R_pos hw
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hp0 := armPar0_le_one w J st bit
  have hp1 := armPar1_le_one w J st bit
  have hS := slopeZ_pos hw J E
  have hS1 : slopeZ w J (E + 1) = 3 * slopeZ w J E := by
    rw [slopeZ_add]; ring
  have hm0 := slopeZ_mono w J h0
  have hm1 := slopeZ_mono w J h1
  have hv0 := abs_armVal0_le w J st bit
  have hv1 := abs_armVal1_le w J st bit
  have hT0 := abs_T_le (armVal0 w J st bit)
  have hT1 := abs_T_le (armVal1 w J st bit)
  have hc0 := abs_nonneg st.c₀
  have hc1 := abs_nonneg st.c₁
  refine ⟨?_, ?_, ?_, ?_⟩
  · show st.e₀ + armPar0 w J st bit ≤ E + 1; omega
  · show st.e₁ + armPar1 w J st bit ≤ E + 1; omega
  · show |T (armVal0 w J st bit)| + slopeZ w J (E + 1) ≤ 6 * R
    rw [hS1]; linarith
  · show |T (armVal1 w J st bit)| + slopeZ w J (E + 1) ≤ 6 * R
    rw [hS1]; linarith

/-- `t` ordinary steps: exponent bound `+t`, potential `×6^t`. -/
theorem runOrd_bound {w : ℕ} (hw : 0 < w) (J : ℕ) :
    ∀ (t : ℕ) {E : ℕ} {R : ℤ} {st : ArmState} (a : ℕ), ArmBound w J E R st →
      ArmBound w J (E + t) (6 ^ t * R) (runOrd w J t st a)
  | 0, E, R, st, a, h => by simpa [runOrd] using h
  | t + 1, E, R, st, a, h => by
    have h1 := stepOrd_bound hw J h (decide (a % 2 = 1))
    have ih := runOrd_bound hw J t (a / 2) h1
    have he : E + 1 + t = E + (t + 1) := by omega
    have hr : 6 ^ t * (6 * R) = 6 ^ (t + 1) * R := by ring
    rw [he, hr] at ih
    exact ih

/-- A division step `c ↦ (c - b₀) / 3^j` (with `e ↦ e - j`) adds at most `|b₀|`. -/
theorem applyDiv_bound {P Q : AffineForm} (D : DivisionData P Q) (L₀ : ℕ) {w J E : ℕ} {R : ℤ}
    {st_entry st_after : ArmState} (h : ArmBound w J E R st_after) :
    ArmBound w J E (R + |D.b₀|) (applyDiv D L₀ st_entry st_after) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hb := abs_nonneg D.b₀
  have hdiv : ∀ c : ℤ, |(c - D.b₀) / (3 : ℤ) ^ D.j| ≤ |c| + |D.b₀| := fun c =>
    (Int.abs_ediv_le_abs _ _).trans (abs_sub _ _)
  unfold applyDiv
  split_ifs
  · exact ⟨h0, by dsimp only; omega, by dsimp only; linarith,
      by dsimp only; linarith [hdiv st_after.c₁]⟩
  · exact ⟨by dsimp only; omega, h1, by dsimp only; linarith [hdiv st_after.c₀],
      by dsimp only; linarith⟩
  · exact ⟨h0, h1, by linarith, by linarith⟩

theorem three_pow_mul_six_pow_le (a b : ℕ) : (3 : ℤ) ^ a * 6 ^ b ≤ 6 ^ (a + b) := by
  rw [pow_add]
  have : (3 : ℤ) ^ a ≤ 6 ^ a := pow_le_pow_left₀ (by norm_num) (by norm_num) a
  have : (0 : ℤ) ≤ 6 ^ b := by positivity
  nlinarith

namespace Steer

variable {P Q : AffineForm} (sp : SteerParams P Q)

/-- The arm slope base `w = Q₁.a` of the steering run. -/
abbrev wB : ℕ := sp.D.red.Q₁.a

theorem wB_pos : 0 < wB sp := sp.D.red.Q₁.ha

/-- Per-block growth factor of the coefficient potential: `6^{L₁} (1 + |b₀|)`. -/
def Kblk : ℤ := 6 ^ sp.L₁ * (1 + |sp.D.b₀|)

/-- One steering block: exponent bound `+L₁`, potential `R ↦ 6^{L₁} (R + |b₀|)`. -/
theorem oneBlock_bound (J : ℕ) {E : ℕ} {R : ℤ} {st : ArmState}
    (h : ArmBound (wB sp) J E R st) (u : ℕ) :
    ArmBound (wB sp) J (E + sp.L₁) (6 ^ sp.L₁ * (R + |sp.D.b₀|)) (sp.oneBlock J st u) := by
  have hR := h.R_pos (wB_pos sp)
  have hb := abs_nonneg sp.D.b₀
  have hL0 : sp.L₀ ≤ sp.L₁ := le_max_left _ _
  have hLs : sp.L_small ≤ sp.L₁ := le_max_right _ _
  have h6 : (0 : ℤ) ≤ 6 ^ sp.L₁ := by positivity
  unfold SteerParams.oneBlock
  split_ifs
  · -- merged: state unchanged
    have h' := h.lift sp.L₁
    refine h'.mono ?_
    have : (3 : ℤ) ^ sp.L₁ ≤ 6 ^ sp.L₁ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    nlinarith
  · -- small set: `L_small` ordinary steps
    have h1 := runOrd_bound (wB_pos sp) J sp.L_small u h
    have h2 := h1.lift (sp.L₁ - sp.L_small)
    have he : E + sp.L_small + (sp.L₁ - sp.L_small) = E + sp.L₁ := by omega
    rw [he] at h2
    refine h2.mono ?_
    have h3 := three_pow_mul_six_pow_le (sp.L₁ - sp.L_small) sp.L_small
    rw [show sp.L₁ - sp.L_small + sp.L_small = sp.L₁ by omega] at h3
    have : 3 ^ (sp.L₁ - sp.L_small) * (6 ^ sp.L_small * R) =
        (3 ^ (sp.L₁ - sp.L_small) * 6 ^ sp.L_small) * R := by ring
    rw [this]
    nlinarith
  · -- usual block: `L₀` ordinary steps, then a possible division
    have h1 := runOrd_bound (wB_pos sp) J sp.L₀ u h
    have h2 := applyDiv_bound sp.D sp.L₀ (st_entry := st) h1
    have h3 := h2.lift (sp.L₁ - sp.L₀)
    have he : E + sp.L₀ + (sp.L₁ - sp.L₀) = E + sp.L₁ := by omega
    rw [he] at h3
    unfold usualBlock
    refine h3.mono ?_
    have h4 := three_pow_mul_six_pow_le (sp.L₁ - sp.L₀) sp.L₀
    rw [show sp.L₁ - sp.L₀ + sp.L₀ = sp.L₁ by omega] at h4
    have h5 : (3 : ℤ) ^ (sp.L₁ - sp.L₀) ≤ 6 ^ sp.L₁ := by
      have : (3 : ℤ) ^ (sp.L₁ - sp.L₀) ≤ 3 ^ (sp.L₁ - sp.L₀) * 6 ^ sp.L₀ :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      linarith
    have : 3 ^ (sp.L₁ - sp.L₀) * (6 ^ sp.L₀ * R + |sp.D.b₀|) =
        (3 ^ (sp.L₁ - sp.L₀) * 6 ^ sp.L₀) * R + 3 ^ (sp.L₁ - sp.L₀) * |sp.D.b₀| := by ring
    rw [this]
    nlinarith

/-- `k` steering blocks: exponent bound `+L₁ k`, potential `×Kblk^k`. -/
theorem runBlocks_bound (J : ℕ) :
    ∀ (k : ℕ) {E : ℕ} {R : ℤ} {st : ArmState} (a : ℕ), ArmBound (wB sp) J E R st →
      ArmBound (wB sp) J (E + sp.L₁ * k) (Kblk sp ^ k * R) (sp.runBlocks J k st a)
  | 0, E, R, st, a, h => by simpa [SteerParams.runBlocks] using h
  | k + 1, E, R, st, a, h => by
    have hR := h.R_pos (wB_pos sp)
    have hb := abs_nonneg sp.D.b₀
    have h1 := (oneBlock_bound sp J h a).mono (R' := Kblk sp * R) (by
      unfold Kblk
      have h6 : (0 : ℤ) ≤ 6 ^ sp.L₁ := by positivity
      have : R + |sp.D.b₀| ≤ (1 + |sp.D.b₀|) * R := by nlinarith
      nlinarith)
    have ih := runBlocks_bound J k (a / 2 ^ sp.oneBlockLen st) h1
    have he : E + sp.L₁ + sp.L₁ * k = E + sp.L₁ * (k + 1) := by ring
    have hr : Kblk sp ^ k * (Kblk sp * R) = Kblk sp ^ (k + 1) * R := by ring
    rw [he, hr] at ih
    exact ih

theorem slopeZ_initial (J : ℕ) : slopeZ (wB sp) J (sp.D.j * J) = ((sp.D.M ^ J : ℕ) : ℤ) := by
  unfold slopeZ
  rw [sp.D.hM_def, mul_pow, pow_mul, mul_comm]

/-- The initial state of the class `x ≡ r (mod M^J)`, `r < M^J`. -/
theorem initState_bound {J r : ℕ} (hr : r < sp.D.M ^ J) :
    ArmBound (wB sp) J (sp.D.j * J) (3 * ((sp.D.M ^ J : ℕ) : ℤ)) (sp.initState J r) := by
  have hrZ : (r : ℤ) + 1 ≤ ((sp.D.M ^ J : ℕ) : ℤ) := by exact_mod_cast hr
  have hr0 : (0 : ℤ) ≤ r := by positivity
  refine ⟨le_rfl, le_rfl, ?_, ?_⟩ <;> rw [slopeZ_initial] <;> unfold SteerParams.initState <;>
    dsimp only
  · rw [abs_of_nonneg hr0]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

/-- Coefficient bounds for every leaf of the `J`-block steering experiment, explicit form. -/
theorem leaf_bound {J r : ℕ} (hr : r < sp.D.M ^ J) (a : ℕ) :
    ArmBound (wB sp) J (sp.D.j * J + sp.L₁ * J)
      (Kblk sp ^ J * (3 * ((sp.D.M ^ J : ℕ) : ℤ)))
      (sp.runBlocks J J (sp.initState J r) a) :=
  runBlocks_bound sp J J a (initState_bound sp hr)

/-- The natural-number constant `Λ = 3 · 6^{L₁} (1 + |b₀|) · M`. -/
def Lam : ℕ := 3 * (6 ^ sp.L₁ * (1 + sp.D.b₀.natAbs)) * sp.D.M

/-- Hart's constant `C₂` for the leaf forms (13). -/
def C₂ : ℕ := Lam sp + sp.D.j + sp.L₁

theorem Kblk_eq : Kblk sp = ((6 ^ sp.L₁ * (1 + sp.D.b₀.natAbs) : ℕ) : ℤ) := by
  unfold Kblk; simp

theorem potential_le_two_pow (J : ℕ) :
    Kblk sp ^ J * (3 * ((sp.D.M ^ J : ℕ) : ℤ)) ≤ (2 : ℤ) ^ (C₂ sp * (1 + J)) := by
  rw [Kblk_eq]
  set K : ℕ := 6 ^ sp.L₁ * (1 + sp.D.b₀.natAbs)
  have hnat : K ^ J * (3 * sp.D.M ^ J) ≤ 2 ^ (C₂ sp * (1 + J)) := by
    have hM := sp.D.hM_pos
    have hK : 1 ≤ K := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
    have h1 : K ^ J * (3 * sp.D.M ^ J) ≤ Lam sp ^ (1 + J) := by
      have hL : Lam sp = 3 * K * sp.D.M := rfl
      have h3 : 3 ^ J * K ^ J * sp.D.M ^ J ≥ K ^ J * sp.D.M ^ J := by
        have : 1 ≤ 3 ^ J := Nat.one_le_pow _ _ (by norm_num)
        nlinarith [Nat.zero_le (K ^ J * sp.D.M ^ J)]
      have h4 : 3 * K * sp.D.M ≥ 3 := by
        have : 1 ≤ K * sp.D.M := Nat.mul_pos hK hM
        nlinarith
      calc K ^ J * (3 * sp.D.M ^ J) = 3 * (K ^ J * sp.D.M ^ J) := by ring
        _ ≤ (3 * K * sp.D.M) * (3 ^ J * K ^ J * sp.D.M ^ J) := Nat.mul_le_mul h4 h3
        _ = Lam sp ^ (1 + J) := by rw [hL]; ring_nf
    have h2 : Lam sp ^ (1 + J) ≤ 2 ^ (Lam sp * (1 + J)) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have h3 : 2 ^ (Lam sp * (1 + J)) ≤ 2 ^ (C₂ sp * (1 + J)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by unfold C₂; omega))
    exact h1.trans (h2.trans h3)
  exact_mod_cast hnat

/-- **Leaf forms (13), coefficient bounds (Hart Part II §6).** For every `J` and every leaf of the
`J`-block steering run started at a class `x ≡ r (mod M^J)` (`r < M^J`, any bit source `a`), the
final state `st` has arms `w^J 3^{e₀} z + c₀` and `w^J 3^{e₁} z + c₁` (`ArmState.eval₀/eval₁`,
`w = Q₁.a` odd), i.e. `u z + v` and `3^h u z + w'` with `u = w^J 3^{min eᵢ}`, `h = |e₁ - e₀|`,
and every coefficient is at most `2^{C₂ (1+J)}`, with `C₂ = C₂ sp` independent of `J, r, a`. -/
theorem leaf_coeff_bounds (J : ℕ) {r : ℕ} (hr : r < sp.D.M ^ J) (a : ℕ) :
    let st := sp.runBlocks J J (sp.initState J r) a
    st.e₀ ≤ C₂ sp * (1 + J) ∧ st.e₁ ≤ C₂ sp * (1 + J) ∧
    wB sp ^ J * 3 ^ st.e₀ ≤ 2 ^ (C₂ sp * (1 + J)) ∧
    wB sp ^ J * 3 ^ st.e₁ ≤ 2 ^ (C₂ sp * (1 + J)) ∧
    |st.c₀| ≤ (2 : ℤ) ^ (C₂ sp * (1 + J)) ∧ |st.c₁| ≤ (2 : ℤ) ^ (C₂ sp * (1 + J)) := by
  intro st
  obtain ⟨h0, h1, h2, h3⟩ := leaf_bound sp hr a
  have hP := potential_le_two_pow sp J
  have hE : sp.D.j * J + sp.L₁ * J ≤ C₂ sp * (1 + J) := by
    unfold C₂
    nlinarith [Nat.zero_le (Lam sp * (1 + J)), Nat.zero_le (sp.D.j + sp.L₁)]
  have hs0 := slopeZ_mono (wB sp) J h0
  have hs1 := slopeZ_mono (wB sp) J h1
  have ha0 := abs_nonneg st.c₀
  have ha1 := abs_nonneg st.c₁
  have hS0 : 0 ≤ slopeZ (wB sp) J st.e₀ := le_trans zero_le_one (slopeZ_pos (wB_pos sp) J _)
  refine ⟨h0.trans hE, h1.trans hE, ?_, ?_, by linarith, by linarith⟩
  · have : slopeZ (wB sp) J st.e₀ ≤ (2 : ℤ) ^ (C₂ sp * (1 + J)) := by linarith
    unfold slopeZ at this
    exact_mod_cast this
  · have : slopeZ (wB sp) J st.e₁ ≤ (2 : ℤ) ^ (C₂ sp * (1 + J)) := by linarith
    unfold slopeZ at this
    exact_mod_cast this

end Steer

end CollatzConjecture.AffineCriterion.HartLeaf

#print axioms CollatzConjecture.AffineCriterion.HartLeaf.Steer.leaf_coeff_bounds
