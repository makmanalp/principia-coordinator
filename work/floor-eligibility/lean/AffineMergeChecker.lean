import Collatz.Ledger.MixedResiduesMore

/-! # A generic component-merging checker for affine comparison forests

This file is the data-independent soundness step (1) for part lean-55665fb21bb7 (note
n-701f926494): certify `P b ↔ P (9b-1)` along a whole affine ray `b = B(R)` for every predicate
`P` invariant under the shortcut map.

Vertices are affine forms `R ↦ a + s*R`; a union-find label list records which vertices are
already known to be `P`-equivalent. A certificate is a binary parity-split tree. At each node the
parameter is `R = c + m*R'`. The edges are processed in order:
* `step i` — vertex `i` has even slope; append its forced shortcut image (`Aff.step`);
* `paid h i` — vertex `i` is helper `h` read at the node (`Aff.at_`); append `9f-1` (`Aff.nine`);
* `same i j` — vertices `i`, `j` are the same form; merge their components.
A leaf succeeds when the two root vertices `B` and `9B-1` share a label. A split substitutes
`R' = b + 2R''` (`Aff.sub`) in every vertex, keeps all labels, and checks both children.

`sound`: if the checker accepts, then for every `R`, whenever each helper `f` satisfies
`P (f R) ↔ P (9 f R - 1)` at that `R`, also `P (B R) ↔ P (9 B R - 1)`.
`supports_shape`: the same with helpers paid below a weight `W (B R)`, which is exactly the shape
of `Row314CertifiedBudgetRank.Supports W (B R) (W (B R))`. The checker is pointwise in `R`
(each step is an identity of affine forms), so no sampling is involved. -/

namespace CollatzConjecture.AffineMergeChecker

/-- An affine form `R ↦ a + s*R`. -/
structure Aff where
  a : ℕ
  s : ℕ
deriving DecidableEq, Repr

namespace Aff

def eval (f : Aff) (R : ℕ) : ℕ := f.a + f.s * R

/-- Substitute `R = b + 2*R'`. -/
def sub (f : Aff) (b : ℕ) : Aff := ⟨f.a + f.s * b, 2 * f.s⟩

/-- The forced shortcut step of an even-slope form. -/
def step (f : Aff) : Aff :=
  if f.a % 2 = 0 then ⟨f.a / 2, f.s / 2⟩ else ⟨(3 * f.a + 1) / 2, 3 * f.s / 2⟩

/-- The comparison partner `9f-1`. -/
def nine (f : Aff) : Aff := ⟨9 * f.a - 1, 9 * f.s⟩

/-- `f` read on the node `R = c + m*R'`. -/
def at_ (f : Aff) (c m : ℕ) : Aff := ⟨f.a + f.s * c, f.s * m⟩

theorem eval_sub (f : Aff) (b R : ℕ) : (f.sub b).eval R = f.eval (b + 2 * R) := by
  simp only [eval, sub]; ring

theorem eval_at (f : Aff) (c m R : ℕ) : (f.at_ c m).eval R = f.eval (c + m * R) := by
  simp only [eval, at_]; ring

theorem eval_nine (f : Aff) (h : 1 ≤ f.a) (R : ℕ) : f.nine.eval R = 9 * f.eval R - 1 := by
  simp only [eval, nine]
  have e : 9 * (f.a + f.s * R) = 9 * f.a + 9 * f.s * R := by ring
  rw [e]
  generalize 9 * f.s * R = x
  omega

theorem eval_step (f : Aff) (hs : f.s % 2 = 0) (R : ℕ) : shortcutStep (f.eval R) = f.step.eval R := by
  rcases f with ⟨a, s⟩
  simp only [eval, step] at hs ⊢
  obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
  unfold shortcutStep
  rcases Nat.even_or_odd a with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have he : Even (u + u + 2 * t * R) := ⟨u + t * R, by ring⟩
    rw [if_pos he, if_pos (show (u + u) % 2 = 0 by omega)]
    simp only
    rw [show (u + u) / 2 = u by omega, show 2 * t / 2 = t by omega,
      show u + u + 2 * t * R = 2 * (u + t * R) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  · have ho : ¬ Even (2 * u + 1 + 2 * t * R) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨u + t * R, by ring⟩
    rw [if_neg ho, if_neg (show ¬ (2 * u + 1) % 2 = 0 by omega)]
    simp only
    rw [show 3 * (2 * u + 1 + 2 * t * R) + 1 = 2 * (3 * u + 2 + 3 * t * R) by ring,
      Nat.mul_div_cancel_left _ (by norm_num), show (3 * (2 * u + 1) + 1) / 2 = 3 * u + 2 by omega,
      show 3 * (2 * t) / 2 = 3 * t by omega]

end Aff

/-- Certificate edges. -/
inductive Edge
  | step (i : ℕ)
  | paid (h i : ℕ)
  | same (i j : ℕ)
deriving Repr

/-- Relabel component `y` as `x`. -/
def merge (lab : List ℕ) (x y : ℕ) : List ℕ := lab.map (fun l => if l = y then x else l)

/-- Default form for out-of-range reads. -/
def z0 : Aff := ⟨0, 0⟩

/-- Process the edges of one node `R = c + m*R'` with helpers `H`. -/
def run (H : List Aff) (c m : ℕ) : List Edge → List Aff → List ℕ → Option (List Aff × List ℕ)
  | [], V, lab => some (V, lab)
  | Edge.step i :: es, V, lab =>
    if i < V.length ∧ (V.getD i z0).s % 2 = 0 then
      run H c m es (V ++ [(V.getD i z0).step]) (lab ++ [lab.getD i 0])
    else none
  | Edge.paid h i :: es, V, lab =>
    if i < V.length ∧ h < H.length ∧ V.getD i z0 = (H.getD h z0).at_ c m ∧
        1 ≤ (V.getD i z0).a then
      run H c m es (V ++ [(V.getD i z0).nine]) (lab ++ [lab.getD i 0])
    else none
  | Edge.same i j :: es, V, lab =>
    if i < V.length ∧ j < V.length ∧ V.getD i z0 = V.getD j z0 then
      run H c m es V (merge lab (lab.getD i 0) (lab.getD j 0))
    else none

/-- A parity-split certificate tree. -/
inductive Cert
  | leaf (es : List Edge)
  | split (es : List Edge) (c0 c1 : Cert)

/-- The checker at node `R = c + m*R'` with current vertices `V` and labels `lab`. -/
def check (H : List Aff) : Cert → ℕ → ℕ → List Aff → List ℕ → Bool
  | Cert.leaf es, c, m, V, lab =>
    match run H c m es V lab with
    | some (_, lab') => decide (1 < lab'.length ∧ lab'.getD 0 0 = lab'.getD 1 0)
    | none => false
  | Cert.split es c0 c1, c, m, V, lab =>
    match run H c m es V lab with
    | some (V', lab') =>
      check H c0 c (2 * m) (V'.map (fun f => f.sub 0)) lab' &&
        check H c1 (c + m) (2 * m) (V'.map (fun f => f.sub 1)) lab'
    | none => false

/-- The whole-ray check from the root `[B, 9B-1]`. -/
def checkRoot (H : List Aff) (B : Aff) (cert : Cert) : Bool :=
  check H cert 0 1 [B, B.nine] [0, 1]

/-! ### Soundness -/

/-- Label invariant at the node point `R'`: equal labels mean `P`-equivalent values. -/
def Good (P : ℕ → Prop) (R' : ℕ) (V : List Aff) (lab : List ℕ) : Prop :=
  V.length = lab.length ∧ ∀ i j, i < V.length → j < V.length → lab.getD i 0 = lab.getD j 0 →
    (P ((V.getD i z0).eval R') ↔ P ((V.getD j z0).eval R'))

theorem getD_append_lt {α : Type*} {l : List α} (l' : List α) {n : ℕ} (d : α) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h,
    List.getElem_append_left h]

theorem getD_append_eq {α : Type*} (l : List α) (x d : α) : (l ++ [x]).getD l.length d = x := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

theorem getD_map_lt {α β : Type*} (f : α → β) {l : List α} {n : ℕ} (d : α) (d' : β)
    (h : n < l.length) : (l.map f).getD n d' = f (l.getD n d) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h, List.getElem_map]

/-- Appending a vertex equivalent to vertex `i`, with `i`'s label. -/
theorem good_extend {P : ℕ → Prop} {R' : ℕ} {V : List Aff} {lab : List ℕ} (g : Good P R' V lab)
    {i : ℕ} (hi : i < V.length) (x : Aff)
    (hx : P (x.eval R') ↔ P ((V.getD i z0).eval R')) :
    Good P R' (V ++ [x]) (lab ++ [lab.getD i 0]) := by
  obtain ⟨hl, g⟩ := g
  refine ⟨by simp [hl], ?_⟩
  have rep : ∀ a, a < (V ++ [x]).length → ∃ a', a' < V.length ∧
      (lab ++ [lab.getD i 0]).getD a 0 = lab.getD a' 0 ∧
      (P (((V ++ [x]).getD a z0).eval R') ↔ P ((V.getD a' z0).eval R')) := by
    intro a ha
    simp only [List.length_append, List.length_singleton] at ha
    rcases Nat.lt_or_ge a V.length with h | h
    · refine ⟨a, h, getD_append_lt _ _ (by omega), ?_⟩
      rw [getD_append_lt _ _ h]
    · have e : a = V.length := by omega
      subst e
      refine ⟨i, hi, ?_, ?_⟩
      · rw [hl, getD_append_eq]
      · rw [getD_append_eq]; exact hx
  intro a b ha hb hab
  obtain ⟨a', ha', la, pa⟩ := rep a ha
  obtain ⟨b', hb', lb, pb⟩ := rep b hb
  rw [pa, pb]
  exact g a' b' ha' hb' (la.symm.trans (hab.trans lb))

theorem good_merge {P : ℕ → Prop} {R' : ℕ} {V : List Aff} {lab : List ℕ} (g : Good P R' V lab)
    {i j : ℕ} (hi : i < V.length) (hj : j < V.length)
    (hij : P ((V.getD i z0).eval R') ↔ P ((V.getD j z0).eval R')) :
    Good P R' V (merge lab (lab.getD i 0) (lab.getD j 0)) := by
  obtain ⟨hl, g⟩ := g
  refine ⟨by simp [merge, hl], ?_⟩
  intro a b ha hb hab
  unfold merge at hab
  rw [getD_map_lt _ 0 0 (by omega), getD_map_lt _ 0 0 (by omega)] at hab
  by_cases hay : lab.getD a 0 = lab.getD j 0 <;> by_cases hby : lab.getD b 0 = lab.getD j 0 <;>
    simp only [hay, hby, if_true, if_false] at hab
  · exact g a b ha hb (hay.trans hby.symm)
  · -- a ~ j ~ i ~ b
    exact (g a j ha hj hay).trans (hij.symm.trans (g i b hi hb hab))
  · exact (g a i ha hi hab).trans (hij.trans (g j b hj hb hby.symm))
  · exact g a b ha hb hab

theorem run_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {H : List Aff} {c m R' : ℕ}
    (hH : ∀ h ∈ H, P (h.eval (c + m * R')) ↔ P (9 * h.eval (c + m * R') - 1)) :
    ∀ (es : List Edge) (V : List Aff) (lab : List ℕ) (V' : List Aff) (lab' : List ℕ),
      Good P R' V lab → run H c m es V lab = some (V', lab') →
        Good P R' V' lab' ∧ ∃ W, V' = V ++ W
  | [], V, lab, V', lab', g, hr => by
    simp only [run, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨g, [], by simp⟩
  | Edge.step i :: es, V, lab, V', lab', g, hr => by
    simp only [run] at hr
    split_ifs at hr with hc
    obtain ⟨hi, hs⟩ := hc
    have g1 := good_extend g hi (V.getD i z0).step
      (by rw [← Aff.eval_step _ hs]; exact (inv _).symm)
    obtain ⟨g2, W, hW⟩ := run_sound inv hH es _ _ V' lab' g1 hr
    exact ⟨g2, [(V.getD i z0).step] ++ W, by rw [hW]; simp⟩
  | Edge.paid h i :: es, V, lab, V', lab', g, hr => by
    simp only [run] at hr
    split_ifs at hr with hc
    obtain ⟨hi, hh, he, ha⟩ := hc
    have hmem : H.getD h z0 ∈ H := by
      rw [List.getD_eq_getElem _ _ hh]; exact List.getElem_mem hh
    have g1 := good_extend g hi (V.getD i z0).nine (by
      rw [Aff.eval_nine _ ha, he, Aff.eval_at]
      exact (hH _ hmem).symm)
    obtain ⟨g2, W, hW⟩ := run_sound inv hH es _ _ V' lab' g1 hr
    exact ⟨g2, [(V.getD i z0).nine] ++ W, by rw [hW]; simp⟩
  | Edge.same i j :: es, V, lab, V', lab', g, hr => by
    simp only [run] at hr
    split_ifs at hr with hc
    obtain ⟨hi, hj, he⟩ := hc
    have g1 := good_merge g hi hj (by rw [he])
    exact run_sound inv hH es _ _ V' lab' g1 hr

/-- Root anchors at node `R = c + m*R'`: vertex `0` is `B`, vertex `1` is `9B-1`. -/
def Anchored (B : Aff) (c m R' : ℕ) (V : List Aff) : Prop :=
  1 < V.length ∧ (V.getD 0 z0).eval R' = B.eval (c + m * R') ∧
    (V.getD 1 z0).eval R' = 9 * B.eval (c + m * R') - 1

theorem check_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {H : List Aff}
    {B : Aff} {R : ℕ} (hH : ∀ h ∈ H, P (h.eval R) ↔ P (9 * h.eval R - 1)) :
    ∀ (cert : Cert) (c m R' : ℕ) (V : List Aff) (lab : List ℕ), c + m * R' = R →
      Good P R' V lab → Anchored B c m R' V → check H cert c m V lab = true →
        (P (B.eval R) ↔ P (9 * B.eval R - 1)) := by
  intro cert
  induction cert with
  | leaf es =>
    intro c m R' V lab hR g an hc
    simp only [check] at hc
    subst hR
    split at hc
    · rename_i V' lab' hr
      obtain ⟨g', W, rfl⟩ := run_sound inv hH es V lab V' lab' g hr
      simp only [decide_eq_true_eq] at hc
      obtain ⟨an1, an0, an2⟩ := an
      have e := g'.2 0 1 (by simp; omega) (by simp; omega) hc.2
      rw [getD_append_lt _ _ (by omega), getD_append_lt _ _ an1, an0, an2] at e
      exact e
    · simp at hc
  | split es c0 c1 ih0 ih1 =>
    intro c m R' V lab hR g an hc
    simp only [check] at hc
    split at hc
    · rename_i V' lab' hr
      obtain ⟨g', W, rfl⟩ := run_sound (R' := R') inv (by rw [hR]; exact hH) es V lab _ lab' g hr
      rw [Bool.and_eq_true] at hc
      obtain ⟨an1, an0, an2⟩ := an
      -- the child containing `R'`
      have key : ∀ (b : ℕ) (cert' : Cert),
          (∀ (c m R' : ℕ) (V : List Aff) (lab : List ℕ), c + m * R' = R →
            Good P R' V lab → Anchored B c m R' V → check H cert' c m V lab = true →
              (P (B.eval R) ↔ P (9 * B.eval R - 1))) → b < 2 → R' % 2 = b →
          check H cert' (c + m * b) (2 * m) ((V ++ W).map (fun f => f.sub b)) lab' = true →
          (P (B.eval R) ↔ P (9 * B.eval R - 1)) := by
        intro b cert' ih hb hpar hch
        have hR2 : R' = b + 2 * (R' / 2) := by omega
        have hcR : c + m * b + 2 * m * (R' / 2) = c + m * R' := by
          calc c + m * b + 2 * m * (R' / 2) = c + m * (b + 2 * (R' / 2)) := by ring
            _ = c + m * R' := by rw [← hR2]
        apply ih (c + m * b) (2 * m) (R' / 2) ((V ++ W).map (fun f => f.sub b)) lab'
        · rw [← hR, hcR]
        · refine ⟨by rw [List.length_map]; exact g'.1, ?_⟩
          intro i j hi hj hij
          simp only [List.length_map] at hi hj
          rw [getD_map_lt _ z0 z0 hi, getD_map_lt _ z0 z0 hj, Aff.eval_sub, Aff.eval_sub,
            ← hR2]
          exact g'.2 i j hi hj hij
        · refine ⟨by simp; omega, ?_, ?_⟩
          · rw [getD_map_lt _ z0 z0 (by simp; omega), Aff.eval_sub, ← hR2,
              getD_append_lt _ _ (by omega), an0, hcR]
          · rw [getD_map_lt _ z0 z0 (by simp; omega), Aff.eval_sub, ← hR2,
              getD_append_lt _ _ an1, an2, hcR]
        · exact hch
      rcases Nat.mod_two_eq_zero_or_one R' with h0 | h1
      · exact key 0 c0 ih0 (by norm_num) h0 (by simpa using hc.1)
      · exact key 1 c1 ih1 (by norm_num) h1 (by simpa using hc.2)
    · simp at hc

/-- **Soundness.** An accepted certificate gives `P (B R) ↔ P (9 B R - 1)` at every `R` where all
helpers satisfy the same comparison. -/
theorem sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (H : List Aff) (B : Aff)
    (hB : 1 ≤ B.a) (cert : Cert) (hc : checkRoot H B cert = true) (R : ℕ)
    (hH : ∀ h ∈ H, P (h.eval R) ↔ P (9 * h.eval R - 1)) :
    P (B.eval R) ↔ P (9 * B.eval R - 1) := by
  apply check_sound inv hH cert 0 1 R [B, B.nine] [0, 1] (by ring)
  · refine ⟨rfl, ?_⟩
    intro i j hi hj hij
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> first | exact Iff.rfl | simp at hij
  · refine ⟨by simp, by simp, ?_⟩
    simp only [List.getD_cons_succ, List.getD_cons_zero, zero_add, one_mul]
    exact Aff.eval_nine B hB R
  · exact hc

/-- **Supports shape.** If every helper is positive, `1 mod 9` and priced below `W (B R)` at every
`R`, an accepted certificate gives, at every `R`, the comparison at `B R` from all eligible
comparisons priced below `W (B R)` — the body of
`Row314CertifiedBudgetRank.Supports W (B R) (W (B R))`. -/
theorem supports_shape (W : ℕ → ℕ) (H : List Aff) (B : Aff) (hB : 1 ≤ B.a) (cert : Cert)
    (hc : checkRoot H B cert = true)
    (price : ∀ h ∈ H, ∀ R, 0 < h.eval R ∧ h.eval R % 9 = 1 ∧ W (h.eval R) < W (B.eval R))
    (R : ℕ) (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : ∀ y, 0 < y → y % 9 = 1 → W y < W (B.eval R) → (P y ↔ P (9 * y - 1))) :
    P (B.eval R) ↔ P (9 * B.eval R - 1) :=
  sound inv H B hB cert hc R (fun h hh =>
    below _ (price h hh R).1 (price h hh R).2.1 (price h hh R).2.2)

/-! ### A sanity instance

`B = 3 + 0*R` (constant 3): `9*3-1 = 26 → 13 → 20 → 10 → 5 → 8 → 4 → 2 → 1 → 2` and `3 → 5`, so
the forms `3` and `26` merge by forced steps alone, with no helpers. -/

example : checkRoot [] ⟨3, 0⟩ (Cert.leaf
    [Edge.step 1, Edge.step 2, Edge.step 3, Edge.step 4, Edge.step 0, Edge.same 5 6]) = true := by
  rfl

end CollatzConjecture.AffineMergeChecker
