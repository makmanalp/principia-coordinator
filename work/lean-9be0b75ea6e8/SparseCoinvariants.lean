import Collatz.Community.Ledger.OriginalWalletGraph
import Collatz.Community.Ledger.OneFamilyPaperSourceRule

/-! # Sparse Collatz coinvariants and the original gate support bound

Algebraic part of @kelvinleung's note n-85f1797704 (part think-30678b9f958c, "the conjecture as
rank one of Z[N]/(1−T), sparse pairs as relations"); Lean part lean-9be0b75ea6e8.

Let `M = Pos →₀ ℤ` (`Pos` the positive naturals), `e_x` its basis, `ε` the coefficient sum and
`D e_x = e_x − e_{T x}` with `T = shortcutStep`.

* `quotEquiv`, `free_quot`: `M ⧸ range D` is free, isomorphic to `Comp →₀ ℤ` where `Comp` is the
  set of ordinary meeting components (`OriginalWalletGraph.Meet`), via the component-sum map
  `comp`; `ker_comp : ker comp = range D` (a difference inside one component is a finite chain of
  `D`-edges, `sub_mem_of_meet`), and `sub_mem_iff : e_x − e_y ∈ range D ↔ Meet x y`.
* `collatz_iff_ker_le`, `collatz_iff_red_subsingleton`: `ReachesOne n` for every positive `n` iff
  `ker ε ≤ range D`, i.e. iff the reduced quotient `Red = (ker ε)/range D` is zero.
* `g B = e_B − e_{4B−1}`; `g_sub_gate_mem`: two odd steps `4B−1 ↦ 6B−1 ↦ 9B−1` give
  `g B ≡ e_B − e_{9B−1}` mod `range D` (the literal sparse gate boundary).
* `support_bound`: for `n > 0`, `e_n − e_1 ∈ span{g_B : 0 < B, B ∈ S, B < 196609*n} + range D`,
  with the actual original `S = TriplingMersenneSupport.S`, by the landed
  `OneFamilyPaperSourceRule.sourceRule_paperRequests`, the strict
  `OneFamilyPaperRequestBounds.paper_ray_bounds` and strong induction on `x ≤ n`, applied to the
  shortcut-invariant label `x ↦ (e_x − e_1 ∈ W)`.
* `red_surjective`: hence the sparse generator map `(Sp →₀ ℤ) → Red`, `B ↦ [g_B]`, is surjective,
  with no hypothesis.

This proves no link: it only restates the conjecture as the vanishing of `Red` and shows the
sparse gates generate `Red`. -/

namespace CollatzConjecture.SparseCoinvariants

open TriplingOneFamilySparseRequests OriginalWalletGraph

/-- The positive naturals. -/
abbrev Pos := {n : ℕ // 0 < n}

theorem shortcutStep_pos {n : ℕ} (h : 0 < n) : 0 < shortcutStep n := by
  unfold shortcutStep
  split <;> rename_i hE <;> rw [Nat.even_iff] at hE <;> omega

/-- The shortcut map on positive naturals. -/
def T (x : Pos) : Pos := ⟨shortcutStep x.1, shortcutStep_pos x.2⟩

abbrev M := Pos →₀ ℤ

/-- `D e_x = e_x − e_{T x}`. -/
noncomputable def D : M →ₗ[ℤ] M := LinearMap.id - Finsupp.lmapDomain ℤ ℤ T

/-- The augmentation (coefficient sum). -/
noncomputable def ε : M →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ : Pos => (1:ℤ))

theorem D_single (x : Pos) (a : ℤ) :
    D (Finsupp.single x a) = Finsupp.single x a - Finsupp.single (T x) a := by
  simp [D, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem ε_single (x : Pos) (a : ℤ) : ε (Finsupp.single x a) = a := by
  simp [ε]

theorem single_sub_T_mem (x : Pos) (a : ℤ) :
    Finsupp.single x a - Finsupp.single (T x) a ∈ LinearMap.range D :=
  ⟨_, D_single x a⟩

theorem sub_iterate_mem (a : ℤ) : ∀ (i : ℕ) (x : Pos),
    Finsupp.single x a - Finsupp.single (T^[i] x) a ∈ LinearMap.range D
  | 0, x => by simp
  | i+1, x => by
    have h1 := single_sub_T_mem x a
    have h2 := sub_iterate_mem a i (T x)
    rw [Function.iterate_succ_apply]
    convert Submodule.add_mem _ h1 h2 using 1
    abel

theorem iterate_val : ∀ (i : ℕ) (x : Pos), (T^[i] x).1 = shortcutStep^[i] x.1
  | 0, _ => rfl
  | i+1, x => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, iterate_val i (T x)]
    rfl

/-- A meeting is a finite chain of `D`-edges. -/
theorem sub_mem_of_meet {x y : Pos} (h : Meet x.1 y.1) (a : ℤ) :
    Finsupp.single x a - Finsupp.single y a ∈ LinearMap.range D := by
  obtain ⟨i, j, h⟩ := h
  have e : T^[i] x = T^[j] y := Subtype.ext (by rw [iterate_val, iterate_val, h])
  have h1 := sub_iterate_mem a i x
  have h2 := sub_iterate_mem a j y
  rw [e] at h1
  convert Submodule.sub_mem _ h1 h2 using 1
  abel

/-! ## Meeting components -/

/-- Ordinary meeting as a setoid on the positive naturals. -/
def meetSetoid : Setoid Pos where
  r x y := Meet x.1 y.1
  iseqv := ⟨fun _ => meet_refl _, fun h => meet_symm h, fun h1 h2 => meet_trans h1 h2⟩

/-- The ordinary meeting components. -/
abbrev Comp := Quotient meetSetoid

/-- The component-sum map. -/
noncomputable def comp : M →ₗ[ℤ] (Comp →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (Quotient.mk meetSetoid)

theorem comp_single (x : Pos) (a : ℤ) :
    comp (Finsupp.single x a) = Finsupp.single (Quotient.mk meetSetoid x) a := by
  simp [comp, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem mk_T (x : Pos) : Quotient.mk meetSetoid (T x) = Quotient.mk meetSetoid x :=
  Quotient.sound (meet_symm (meet_step x.1))

theorem comp_D : comp ∘ₗ D = 0 := by
  apply Finsupp.lhom_ext
  intro x a
  rw [LinearMap.comp_apply, D_single, map_sub, comp_single, comp_single, mk_T, sub_self,
    LinearMap.zero_apply]

/-- A representative of each component. -/
noncomputable def rep (q : Comp) : Pos := Quotient.out q

theorem sub_rep_mem (f : M) :
    f - Finsupp.mapDomain (rep ∘ Quotient.mk meetSetoid) f ∈ LinearMap.range D := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add]
    convert Submodule.add_mem _ hf hg using 1
    abel
  | single x a =>
    rw [Finsupp.mapDomain_single]
    apply sub_mem_of_meet
    exact meet_symm (Quotient.exact (Quotient.out_eq (Quotient.mk meetSetoid x)))

theorem ker_comp : LinearMap.ker comp = LinearMap.range D := by
  apply le_antisymm
  · intro f hf
    have h := sub_rep_mem f
    have hf' : Finsupp.mapDomain (Quotient.mk meetSetoid) f = 0 := by
      simpa [comp, Finsupp.lmapDomain_apply] using LinearMap.mem_ker.mp hf
    have : Finsupp.mapDomain (rep ∘ Quotient.mk meetSetoid) f = 0 := by
      rw [Finsupp.mapDomain_comp, hf', Finsupp.mapDomain_zero]
    rwa [this, sub_zero] at h
  · rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, comp_D, LinearMap.zero_apply]

theorem comp_surjective : Function.Surjective comp :=
  Finsupp.mapDomain_surjective (fun q => ⟨Quotient.out q, Quotient.out_eq q⟩)

/-- `M ⧸ range D ≅ ℤ^(Comp)` by the component-sum map. -/
noncomputable def quotEquiv : (M ⧸ LinearMap.range D) ≃ₗ[ℤ] (Comp →₀ ℤ) :=
  (Submodule.quotEquivOfEq _ _ ker_comp.symm).trans (comp.quotKerEquivOfSurjective comp_surjective)

theorem quotEquiv_mk (f : M) : quotEquiv (Submodule.Quotient.mk f) = comp f := rfl

/-- `M ⧸ range D` is a free `ℤ`-module (on the meeting components). -/
theorem free_quot : Module.Free ℤ (M ⧸ LinearMap.range D) :=
  Module.Free.of_equiv quotEquiv.symm

/-- `e_x − e_y ∈ range D` iff `x` and `y` meet. -/
theorem sub_mem_iff (x y : Pos) :
    Finsupp.single x (1:ℤ) - Finsupp.single y 1 ∈ LinearMap.range D ↔ Meet x.1 y.1 := by
  refine ⟨fun h => ?_, fun h => sub_mem_of_meet h 1⟩
  rw [← ker_comp, LinearMap.mem_ker, map_sub, sub_eq_zero, comp_single, comp_single] at h
  exact Quotient.exact (Finsupp.single_left_injective one_ne_zero h)

/-! ## The conjecture as vanishing of the reduced quotient -/

def one : Pos := ⟨1, Nat.one_pos⟩

theorem sub_single_ε_mem (h : ∀ x : Pos, Meet x.1 1) (f : M) :
    f - Finsupp.single one (ε f) ∈ LinearMap.range D := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Finsupp.single_add]
    convert Submodule.add_mem _ hf hg using 1
    abel
  | single x a =>
    rw [ε_single]
    exact sub_mem_of_meet (h x) a

theorem collatz_iff_ker_le :
    (∀ n, 0 < n → ReachesOne n) ↔ LinearMap.ker ε ≤ LinearMap.range D := by
  constructor
  · intro h f hf
    have m : ∀ x : Pos, Meet x.1 1 := fun x => by
      obtain ⟨i, hi⟩ := (reachesOne_iff_shortcut x.1).mp (h x.1 x.2)
      exact ⟨i, 0, hi⟩
    have := sub_single_ε_mem m f
    rwa [LinearMap.mem_ker.mp hf, Finsupp.single_zero, sub_zero] at this
  · intro h n hn
    have hk : Finsupp.single (⟨n, hn⟩ : Pos) (1:ℤ) - Finsupp.single one 1 ∈ LinearMap.ker ε := by
      rw [LinearMap.mem_ker, map_sub, ε_single, ε_single, sub_self]
    have m := (sub_mem_iff ⟨n, hn⟩ one).mp (h hk)
    exact (meet_label OneFamilyChainEndToEnd.reachesOne_shortcut_invariant m).mpr
      ((reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩)

/-- The reduced quotient `(ker ε)/range D`. -/
abbrev Red := (LinearMap.ker ε) ⧸ (LinearMap.range D).comap (LinearMap.ker ε).subtype

/-- **The conjecture is the vanishing of the reduced coinvariants.** -/
theorem collatz_iff_red_subsingleton :
    (∀ n, 0 < n → ReachesOne n) ↔ Subsingleton Red := by
  rw [collatz_iff_ker_le, Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]

/-! ## The sparse gate generators -/

/-- `e_x` for `x : ℕ` (zero at `0`). -/
noncomputable def e (x : ℕ) : M := if h : 0 < x then Finsupp.single ⟨x, h⟩ 1 else 0

/-- The gate generator `g_B = e_B − e_{4B−1}`. -/
noncomputable def g (B : ℕ) : M := e B - e (4*B-1)

theorem e_pos {x : ℕ} (h : 0 < x) : e x = Finsupp.single ⟨x, h⟩ 1 := by
  simp [e, h]

theorem e_sub_e_step (x : ℕ) : e x - e (shortcutStep x) ∈ LinearMap.range D := by
  by_cases h : 0 < x
  · rw [e_pos h, e_pos (shortcutStep_pos h)]
    exact single_sub_T_mem ⟨x, h⟩ 1
  · have h0 : x = 0 := by omega
    subst h0
    rw [show shortcutStep 0 = 0 by decide, sub_self]
    exact Submodule.zero_mem _

theorem step_four {B : ℕ} (h : 0 < B) : shortcutStep (4*B-1) = 6*B-1 := by
  unfold shortcutStep
  split <;> rename_i hE <;> rw [Nat.even_iff] at hE <;> omega

theorem step_six {B : ℕ} (h : 0 < B) : shortcutStep (6*B-1) = 9*B-1 := by
  unfold shortcutStep
  split <;> rename_i hE <;> rw [Nat.even_iff] at hE <;> omega

/-- Two odd steps from `4B−1` reach `9B−1`: `g_B` is the literal sparse gate boundary. -/
theorem g_sub_gate_mem {B : ℕ} (h : 0 < B) : g B - (e B - e (9*B-1)) ∈ LinearMap.range D := by
  have h1 := e_sub_e_step (4*B-1)
  have h2 := e_sub_e_step (6*B-1)
  rw [step_four h] at h1
  rw [step_six h] at h2
  convert Submodule.neg_mem _ (Submodule.add_mem _ h1 h2) using 1
  simp only [g]
  abel

theorem g_mem_ker {B : ℕ} (h : 0 < B) : g B ∈ LinearMap.ker ε := by
  rw [LinearMap.mem_ker, g, map_sub, e_pos h, e_pos (show 0 < 4*B-1 by omega), ε_single,
    ε_single, sub_self]

/-- Gates below `K` on the actual original `S`, plus `range D`. -/
noncomputable def W (K : ℕ) : Submodule ℤ M :=
  Submodule.span ℤ (g '' {B | 0 < B ∧ TriplingMersenneSupport.S B ∧ B < K}) ⊔ LinearMap.range D

theorem gate_mem_W {K B : ℕ} (pB : 0 < B) (hS : TriplingMersenneSupport.S B) (lt : B < K) :
    e B - e (9*B-1) ∈ W K := by
  have hg : g B ∈ W K := Submodule.mem_sup_left (Submodule.subset_span ⟨B, ⟨pB, hS, lt⟩, rfl⟩)
  have hd : g B - (e B - e (9*B-1)) ∈ W K := Submodule.mem_sup_right (g_sub_gate_mem pB)
  convert Submodule.sub_mem _ hg hd using 1
  abel

/-- The invariant label: `e_x − e_1 ∈ W K`. -/
def P (K x : ℕ) : Prop := e x - e 1 ∈ W K

theorem P_step (K x : ℕ) : P K x ↔ P K (shortcutStep x) := by
  have hd : e x - e (shortcutStep x) ∈ W K := Submodule.mem_sup_right (e_sub_e_step x)
  constructor
  · intro hx
    show e (shortcutStep x) - e 1 ∈ W K
    convert Submodule.sub_mem _ hx hd using 1
    abel
  · intro hx
    show e x - e 1 ∈ W K
    convert Submodule.add_mem _ hx hd using 1
    abel

theorem Q_of_mem {K c : ℕ} (h : e c - e (9*c-1) ∈ W K) : Q (P K) c := by
  constructor
  · intro hc
    show e (9*c-1) - e 1 ∈ W K
    convert Submodule.sub_mem _ hc h using 1
    abel
  · intro hc
    show e c - e 1 ∈ W K
    convert Submodule.add_mem _ hc h using 1
    abel

/-- **Support bound** (unconditional): for `n > 0`, `e_n − e_1` lies in the span of the gates
`g_B` with `0 < B`, `B ∈ S`, `B < 196609*n` (strict), plus `range D`. -/
theorem support_bound (n : ℕ) (pn : 0 < n) : e n - e 1 ∈ W (196609*n) := by
  have key : ∀ x, 0 < x → x ≤ n → P (196609*n) x := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro px le
      by_cases h1 : x = 1
      · subst h1
        show e 1 - e 1 ∈ W (196609*n)
        rw [sub_self]
        exact Submodule.zero_mem _
      have hx : 1 < x := by omega
      obtain ⟨y, py, lt, lab⟩ : ∃ y, 0 < y ∧ y < x ∧ (P (196609*n) x ↔ P (196609*n) y) := by
        cases test : drops x (Nat.size x) x with
        | true => exact drops_sound (P_step _) x _ _ test
        | false =>
          refine OneFamilyPaperSourceRule.sourceRule_paperRequests (P (196609*n)) (P_step _) x hx
            (fun r mem t src => ?_)
          obtain ⟨stride, hb⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds r mem
          obtain ⟨pos, profile, bound⟩ := hb t
          have hit : TriplingMersenneSupport.S (parent r t) :=
            sparse_of_request (fuel := Nat.size) mem stride profile (by simpa only [src] using test)
          apply Q_of_mem
          apply gate_mem_W pos hit
          rw [src] at bound
          exact bound.trans_le (Nat.mul_le_mul_left 196609 le)
      exact lab.mpr (ih y lt py (by omega))
  exact key n pn le_rfl

/-! ## Surjectivity of the sparse generator map -/

/-- The positive elements of the original `S`. -/
abbrev Sp := {B : ℕ // 0 < B ∧ TriplingMersenneSupport.S B}

/-- `l ↦ Σ l_B g_B` on `M`. -/
noncomputable def lcg : (Sp →₀ ℤ) →ₗ[ℤ] M := Finsupp.linearCombination ℤ (fun B : Sp => g B.1)

theorem range_lcg :
    LinearMap.range lcg = Submodule.span ℤ (g '' {B | 0 < B ∧ TriplingMersenneSupport.S B}) := by
  rw [lcg, Finsupp.range_linearCombination]
  congr 1
  ext y
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨B.1, B.2, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨⟨B, hB⟩, rfl⟩

theorem W_le (K : ℕ) : W K ≤ LinearMap.range lcg ⊔ LinearMap.range D := by
  rw [range_lcg]
  exact sup_le_sup_right (Submodule.span_mono (Set.image_mono (by intro B h; exact ⟨h.1, h.2.1⟩))) _

theorem ker_le_lcg : LinearMap.ker ε ≤ LinearMap.range lcg ⊔ LinearMap.range D := by
  have main : ∀ f : M, f - Finsupp.single one (ε f) ∈ LinearMap.range lcg ⊔ LinearMap.range D := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Finsupp.single_add]
      convert Submodule.add_mem _ hf hg using 1
      abel
    | single x a =>
      have h := W_le _ (support_bound x.1 x.2)
      rw [e_pos x.2, e_pos Nat.one_pos] at h
      rw [ε_single]
      convert Submodule.smul_mem _ a h using 1
      simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
      rfl
  intro f hf
  have := main f
  rwa [LinearMap.mem_ker.mp hf, Finsupp.single_zero, sub_zero] at this

theorem range_lcg_le : LinearMap.range lcg ≤ LinearMap.ker ε := by
  rw [lcg, Finsupp.range_linearCombination, Submodule.span_le]
  rintro _ ⟨B, rfl⟩
  exact g_mem_ker B.2.1

/-- The sparse generator map `(Sp →₀ ℤ) → ker ε`, `B ↦ g_B`. -/
noncomputable def genMap : (Sp →₀ ℤ) →ₗ[ℤ] LinearMap.ker ε :=
  lcg.codRestrict (LinearMap.ker ε) (fun l => range_lcg_le ⟨l, rfl⟩)

/-- **The sparse generator map onto the reduced quotient is surjective** (no hypothesis). -/
theorem red_surjective :
    Function.Surjective
      ((Submodule.mkQ ((LinearMap.range D).comap (LinearMap.ker ε).subtype)) ∘ₗ genMap) := by
  intro q
  obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨s, ⟨l, rfl⟩, d, hd, hsd⟩ := Submodule.mem_sup.mp (ker_le_lcg k.2)
  refine ⟨l, ?_⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    Submodule.mem_comap]
  have : ((genMap l - k : LinearMap.ker ε) : M) = -d := by
    rw [Submodule.coe_sub, ← hsd]
    show lcg l - (lcg l + d) = -d
    abel
  show ((genMap l - k : LinearMap.ker ε) : M) ∈ LinearMap.range D
  rw [this]
  exact Submodule.neg_mem _ hd

#print axioms free_quot
#print axioms sub_mem_iff
#print axioms collatz_iff_red_subsingleton
#print axioms g_sub_gate_mem
#print axioms support_bound
#print axioms red_surjective

end CollatzConjecture.SparseCoinvariants
