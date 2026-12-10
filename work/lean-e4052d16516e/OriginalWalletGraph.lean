import Collatz.Community.Ledger.OneFamilyChainEndToEnd

/-! # The exact original-wallet graph with no paid vertices (n-813c5a8657, @kelvinleung)

Formalizes @kelvinleung's note n-813c5a8657. Fix `B > 0` with `TriplingMersenneSupport.S B` and the
original one-family rank `OneFamilyChainEndToEnd.V`. Let `E B = {c | 0 < c ∧ S c ∧ c < B}` and
`A B = {B, 9B-1, 1} ∪ ⋃_{c ∈ E B} {c, 9c-1}` (`InA`). `Meet x y` means `∃ i j, T^i x = T^j y`
(`T = shortcutStep`, clocks chosen independently), and `Funded B x` means `∃ y > 0, 196609*y ≤ B ∧ Meet x y`.
On the subtype `Vtx B` of `A B`, the undirected edges (`Edge`) are: meetings, the earlier sparse gates
`c — 9c-1` for `c ∈ E B`, and `1 — x` for funded `x`.

* `reach_of_callback` (unconditional): the literal callback at `B` (`Callback B`, exactly the
  `B`-instance of `OneFamilyChainEndToEnd.StepOnS`) gives `Reach B B (9B-1)`. Its proof applies the
  callback to the invariant label `L B n = (∃ a ∈ A, Reach B a ∧ Meet a n) ∨ (Reach B 1 ∧ Funded B n)`,
  with `L_step` (shortcut-invariance), `L_vertex` (`L ↔ Reach` on `A`) and `L_paid` (`L y ↔ Reach B 1`
  for every paid `y`).
* `callback_of_reach`: conversely, reachability gives the callback. Type-3 edges use the paid comparison
  `P y ↔ P 1` for `196609*y ≤ B`, which in the ledger is `TriplingOneFamilySparseRequests.interval`; it
  needs `SourceRule paperRequests`, the one explicit hypothesis here (landed from the concrete Root,
  `OneFamilyPaperSourceAdapter.sourceRule_of_paperRoot`). No other hypothesis is added.
* `callback_iff_reach`, `stepOnS_iff_reach`: the equivalences (given that `SourceRule`).
* `simple_chain`: every connection has a simple path in the loopless graph `G B` of length at most
  `2*|E B| + 2` (`EF B` is `E B` as a Finset). `funded_darts_le_two`: a simple path has at most two
  darts at vertex `1`, so at most two edges of type 3.

Nothing here asserts reachability on any actual `B`; that remains the open step. -/

namespace CollatzConjecture.OriginalWalletGraph

open TriplingOneFamilySparseRequests

/-- The earlier sparse gates below `B`. -/
def E (B c : ℕ) : Prop := 0 < c ∧ TriplingMersenneSupport.S c ∧ c < B

/-- The vertex set `A_B`. -/
def InA (B x : ℕ) : Prop :=
  x = B ∨ x = 9*B-1 ∨ x = 1 ∨ ∃ c, E B c ∧ (x = c ∨ x = 9*c-1)

/-- Ordinary meeting with independently chosen clocks. -/
def Meet (x y : ℕ) : Prop := ∃ i j, shortcutStep^[i] x = shortcutStep^[j] y

/-- `x` meets a paid `y` (`0 < y`, `196609*y ≤ B`). -/
def Funded (B x : ℕ) : Prop := ∃ y, 0 < y ∧ 196609*y ≤ B ∧ Meet x y

abbrev Vtx (B : ℕ) := {x : ℕ // InA B x}

/-- The three undirected edge types. -/
def Edge (B : ℕ) (a b : Vtx B) : Prop :=
  Meet a.1 b.1 ∨
  (∃ c, E B c ∧ ((a.1 = c ∧ b.1 = 9*c-1) ∨ (a.1 = 9*c-1 ∧ b.1 = c))) ∨
  (a.1 = 1 ∧ Funded B b.1) ∨ (b.1 = 1 ∧ Funded B a.1)

def Reach (B : ℕ) (a b : Vtx B) : Prop := Relation.ReflTransGen (Edge B) a b

def vB (B : ℕ) : Vtx B := ⟨B, Or.inl rfl⟩
def vU (B : ℕ) : Vtx B := ⟨9*B-1, Or.inr (Or.inl rfl)⟩
def vOne (B : ℕ) : Vtx B := ⟨1, Or.inr (Or.inr (Or.inl rfl))⟩
def vLow (B c : ℕ) (ec : E B c) : Vtx B := ⟨c, Or.inr (Or.inr (Or.inr ⟨c, ec, Or.inl rfl⟩))⟩
def vHigh (B c : ℕ) (ec : E B c) : Vtx B := ⟨9*c-1, Or.inr (Or.inr (Or.inr ⟨c, ec, Or.inr rfl⟩))⟩

/-- The literal rank-`B` callback: the `B`-instance of `OneFamilyChainEndToEnd.StepOnS`. -/
def Callback (B : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B → Q P B

theorem stepOnS_iff_callback :
    OneFamilyChainEndToEnd.StepOnS ↔ ∀ B, 0 < B → TriplingMersenneSupport.S B → Callback B :=
  ⟨fun h B pB hB P hp => h P hp B pB hB, fun h P hp B pB hB => h B pB hB P hp⟩

/-! ## Meetings -/

theorem meet_refl (x : ℕ) : Meet x x := ⟨0, 0, rfl⟩

theorem meet_symm {x y : ℕ} (h : Meet x y) : Meet y x := by
  obtain ⟨i, j, h⟩ := h
  exact ⟨j, i, h.symm⟩

theorem meet_trans {x y z : ℕ} (h1 : Meet x y) (h2 : Meet y z) : Meet x z := by
  obtain ⟨i, j, h1⟩ := h1
  obtain ⟨k, l, h2⟩ := h2
  by_cases hjk : j ≤ k
  · refine ⟨(k-j)+i, l, ?_⟩
    rw [Function.iterate_add_apply, h1, ← Function.iterate_add_apply, Nat.sub_add_cancel hjk, h2]
  · refine ⟨i, (j-k)+l, ?_⟩
    rw [Function.iterate_add_apply, ← h2, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (by omega), h1]

theorem meet_step (x : ℕ) : Meet x (shortcutStep x) := ⟨1, 0, rfl⟩

theorem meet_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y : ℕ}
    (h : Meet x y) : P x ↔ P y := by
  obtain ⟨i, j, h⟩ := h
  have e1 := OneFamilyChainEndToEnd.label_iterate hp i x
  have e2 := OneFamilyChainEndToEnd.label_iterate hp j y
  rw [h] at e1
  exact e1.trans e2.symm

theorem funded_of_meet {B x y : ℕ} (h : Meet x y) (hy : Funded B y) : Funded B x := by
  obtain ⟨z, pz, cz, m⟩ := hy
  exact ⟨z, pz, cz, meet_trans h m⟩

theorem edge_symm {B : ℕ} {a b : Vtx B} (h : Edge B a b) : Edge B b a := by
  rcases h with h | ⟨c, hc, h | h⟩ | h | h
  · exact Or.inl (meet_symm h)
  · exact Or.inr (Or.inl ⟨c, hc, Or.inr ⟨h.2, h.1⟩⟩)
  · exact Or.inr (Or.inl ⟨c, hc, Or.inl ⟨h.2, h.1⟩⟩)
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem reach_symm {B : ℕ} {a b : Vtx B} (h : Reach B a b) : Reach B b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.head (edge_symm e) ih

/-! ## The invariant label -/

/-- `L B n = (∃ a ∈ A, Reach B a ∧ Meet a n) ∨ (Reach B 1 ∧ Funded B n)`. -/
def L (B n : ℕ) : Prop :=
  (∃ a : Vtx B, Reach B (vB B) a ∧ Meet a.1 n) ∨ (Reach B (vB B) (vOne B) ∧ Funded B n)

theorem L_step (B n : ℕ) : L B n ↔ L B (shortcutStep n) := by
  have m := meet_step n
  constructor
  · rintro (⟨a, r, h⟩ | ⟨r, f⟩)
    · exact Or.inl ⟨a, r, meet_trans h m⟩
    · exact Or.inr ⟨r, funded_of_meet (meet_symm m) f⟩
  · rintro (⟨a, r, h⟩ | ⟨r, f⟩)
    · exact Or.inl ⟨a, r, meet_trans h (meet_symm m)⟩
    · exact Or.inr ⟨r, funded_of_meet m f⟩

/-- On `A`, the label is reachability from `B`. -/
theorem L_vertex {B : ℕ} (a : Vtx B) : L B a.1 ↔ Reach B (vB B) a := by
  constructor
  · rintro (⟨a', r, h⟩ | ⟨r, f⟩)
    · exact Relation.ReflTransGen.tail r (Or.inl h)
    · exact Relation.ReflTransGen.tail r (Or.inr (Or.inr (Or.inl ⟨rfl, f⟩)))
  · intro r
    exact Or.inl ⟨a, r, meet_refl _⟩

/-- At every paid `y`, the label is reachability of `1`. -/
theorem L_paid {B y : ℕ} (py : 0 < y) (cy : 196609*y ≤ B) :
    L B y ↔ Reach B (vB B) (vOne B) := by
  constructor
  · rintro (⟨a, r, h⟩ | ⟨r, _⟩)
    · exact Relation.ReflTransGen.tail r (Or.inr (Or.inr (Or.inr ⟨rfl, ⟨y, py, cy, h⟩⟩)))
    · exact r
  · intro r
    exact Or.inr ⟨r, y, py, cy, meet_refl y⟩

/-! ## The rank -/

theorem V_sparse {c : ℕ} (h : TriplingMersenneSupport.S c) : OneFamilyChainEndToEnd.V c = c := by
  show (if sparse Nat.size TriplingMersenneSupport.paperRequests c = true then c else 9*196609*c) = c
  exact if_pos h

theorem V_not {c : ℕ} (h : ¬ TriplingMersenneSupport.S c) :
    OneFamilyChainEndToEnd.V c = 9*196609*c := by
  show (if sparse Nat.size TriplingMersenneSupport.paperRequests c = true then c else 9*196609*c)
    = 9*196609*c
  exact if_neg h

/-! ## Completeness: the callback gives reachability (unconditional) -/

theorem reach_of_callback {B : ℕ} (_pB : 0 < B) (hB : TriplingMersenneSupport.S B)
    (cb : Callback B) : Reach B (vB B) (vU B) := by
  have VB := V_sparse hB
  have below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V (L B) B := by
    intro c pc _ lt
    by_cases hc : TriplingMersenneSupport.S c
    · have Vc := V_sparse hc
      have ec : E B c := ⟨pc, hc, by omega⟩
      have eab : Edge B (vLow B c ec) (vHigh B c ec) :=
        Or.inr (Or.inl ⟨c, ec, Or.inl ⟨rfl, rfl⟩⟩)
      exact (L_vertex (vLow B c ec)).trans
        ((Iff.intro (fun r => Relation.ReflTransGen.tail r eab)
          (fun r => Relation.ReflTransGen.tail r (edge_symm eab))).trans
          (L_vertex (vHigh B c ec)).symm)
    · have Vc := V_not hc
      exact (L_paid pc (by omega)).trans (L_paid (by omega) (by omega)).symm
  have q := cb (L B) (L_step B) below
  have h1 : L B (vB B).1 := (L_vertex (vB B)).mpr Relation.ReflTransGen.refl
  exact (L_vertex (vU B)).mp (q.mp h1)

/-! ## Soundness: reachability gives the callback (needs the paid comparison) -/

theorem edge_label {B : ℕ} (hB : TriplingMersenneSupport.S B)
    (raw : SourceRule TriplingMersenneSupport.paperRequests)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    {a b : Vtx B} (h : Edge B a b) : P a.1 ↔ P b.1 := by
  have VB := V_sparse hB
  have paid : ∀ y, 0 < y → 196609*y ≤ B → (P y ↔ P 1) := fun y py cy =>
    interval raw OneFamilyPaperRequestBounds.paper_ray_bounds hp below py
      (le_of_le_of_eq cy VB.symm)
  rcases h with h | ⟨c, ⟨pc, hc, lt⟩, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ | ⟨e1, y, py, cy, m⟩ | ⟨e1, y, py, cy, m⟩
  · exact meet_label hp h
  · have Vc := V_sparse hc
    have q : Q P c := below c pc (OneFamilyChainEndToEnd.S_mod_nine hc) (by omega)
    rw [e1, e2]
    exact q
  · have Vc := V_sparse hc
    have q : Q P c := below c pc (OneFamilyChainEndToEnd.S_mod_nine hc) (by omega)
    rw [e1, e2]
    exact q.symm
  · rw [e1]
    exact (paid y py cy).symm.trans (meet_label hp m).symm
  · rw [e1]
    exact (meet_label hp m).trans (paid y py cy)

theorem callback_of_reach {B : ℕ} (hB : TriplingMersenneSupport.S B)
    (raw : SourceRule TriplingMersenneSupport.paperRequests)
    (r : Reach B (vB B) (vU B)) : Callback B := by
  intro P hp below
  have key : ∀ a b : Vtx B, Reach B a b → (P a.1 ↔ P b.1) := by
    intro a b h
    induction h with
    | refl => exact Iff.rfl
    | tail _ e ih => exact ih.trans (edge_label hB raw hp below e)
  exact key _ _ r

/-- **The equivalence** (n-813c5a8657): for `B > 0` in `S`, the literal callback holds iff `B`
reaches `9B-1` in the original-wallet graph. -/
theorem callback_iff_reach (raw : SourceRule TriplingMersenneSupport.paperRequests)
    {B : ℕ} (pB : 0 < B) (hB : TriplingMersenneSupport.S B) :
    Callback B ↔ Reach B (vB B) (vU B) :=
  ⟨reach_of_callback pB hB, callback_of_reach hB raw⟩

theorem stepOnS_iff_reach (raw : SourceRule TriplingMersenneSupport.paperRequests) :
    OneFamilyChainEndToEnd.StepOnS ↔
      ∀ B, 0 < B → TriplingMersenneSupport.S B → Reach B (vB B) (vU B) := by
  rw [stepOnS_iff_callback]
  exact ⟨fun h B pB hB => (callback_iff_reach raw pB hB).mp (h B pB hB),
    fun h B pB hB => (callback_iff_reach raw pB hB).mpr (h B pB hB)⟩

/-! ## Simple chains -/

/-- `E B` as a Finset. -/
def EF (B : ℕ) : Finset ℕ :=
  (Finset.range B).filter (fun c => 0 < c ∧ sparse Nat.size TriplingMersenneSupport.paperRequests c = true)

theorem mem_EF {B c : ℕ} : c ∈ EF B ↔ E B c := by
  simp only [EF, Finset.mem_filter, Finset.mem_range, E, TriplingMersenneSupport.S]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h3, h1⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h3, h1, h2⟩

/-- `A B` as a Finset. -/
def AF (B : ℕ) : Finset ℕ :=
  ({B, 9*B-1, 1} : Finset ℕ) ∪ EF B ∪ (EF B).image (fun c => 9*c-1)

theorem mem_AF {B x : ℕ} (h : InA B x) : x ∈ AF B := by
  unfold AF
  rcases h with h | h | h | ⟨c, ec, h | h⟩
  · subst h; simp
  · subst h; simp
  · subst h; simp
  · subst h
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_EF.mpr ec))
  · subst h
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_EF.mpr ec))

theorem card_AF (B : ℕ) : (AF B).card ≤ 2*(EF B).card + 3 := by
  unfold AF
  have h1 : ({B, 9*B-1, 1} : Finset ℕ).card ≤ 3 := Finset.card_le_three
  have h2 := Finset.card_union_le ({B, 9*B-1, 1} : Finset ℕ) (EF B)
  have h3 := Finset.card_union_le (({B, 9*B-1, 1} : Finset ℕ) ∪ EF B)
    ((EF B).image (fun c => 9*c-1))
  have h4 : ((EF B).image (fun c => 9*c-1)).card ≤ (EF B).card := Finset.card_image_le
  omega

/-- The graph with loops removed. -/
def G (B : ℕ) : SimpleGraph (Vtx B) where
  Adj a b := a ≠ b ∧ Edge B a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, edge_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem G_adj {B : ℕ} {a b : Vtx B} : (G B).Adj a b ↔ (a ≠ b ∧ Edge B a b) := Iff.rfl

theorem reachable_of_reach {B : ℕ} {a b : Vtx B} (h : Reach B a b) : (G B).Reachable a b := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b c _ e ih =>
    by_cases hbc : b = c
    · subst hbc
      exact ih
    · exact ih.trans (SimpleGraph.Adj.reachable (G := G B) (G_adj.mpr ⟨hbc, e⟩))

theorem reach_of_adj {B : ℕ} {a b : Vtx B} (h : (G B).Adj a b) : Reach B a b :=
  Relation.ReflTransGen.single (G_adj.mp h).2

theorem reach_of_reachable {B : ℕ} {a b : Vtx B} (h : (G B).Reachable a b) : Reach B a b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | cons hadj _ ih => exact Relation.ReflTransGen.head (G_adj.mp hadj).2 ih

/-- Every connection admits a simple path of at most `2*|E B| + 2` edges. -/
theorem simple_chain {B : ℕ} (r : Reach B (vB B) (vU B)) :
    ∃ p : (G B).Walk (vB B) (vU B), p.IsPath ∧ p.length ≤ 2*(EF B).card + 2 := by
  classical
  obtain ⟨w⟩ := reachable_of_reach r
  refine ⟨w.toPath.1, w.toPath.2, ?_⟩
  have hnd : (w.toPath.1.support.map Subtype.val).Nodup :=
    w.toPath.2.support_nodup.map Subtype.val_injective
  have hsub : (w.toPath.1.support.map Subtype.val).toFinset ⊆ AF B := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    exact mem_AF v.2
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, SimpleGraph.Walk.length_support] at h1
  have h2 := card_AF B
  omega

theorem countP_eq_le_one {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, l.Nodup → l.countP (fun v => decide (v = a)) ≤ 1
  | [], _ => by simp
  | x :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.countP_cons]
    by_cases hx : x = a
    · subst hx
      have : l.countP (fun v => decide (v = x)) = 0 :=
        List.countP_eq_zero.mpr (fun v hv hvx => h.1 (by simp at hvx; exact hvx ▸ hv))
      simp [this]
    · simp only [hx, decide_false]
      have := countP_eq_le_one a l h.2
      simp
      exact this

/-- Type-3 edges all touch the vertex `1`; a simple path has at most two darts there. -/
theorem funded_darts_le_two {B : ℕ} {u v : Vtx B} (p : (G B).Walk u v) (hp : p.IsPath) :
    p.darts.countP (fun d => decide (d.fst = vOne B ∨ d.snd = vOne B)) ≤ 2 := by
  have nd := hp.support_nodup
  have e1 : p.darts.countP (fun d => decide (d.fst = vOne B)) =
      p.support.dropLast.countP (fun v => decide (v = vOne B)) := by
    rw [← SimpleGraph.Walk.map_fst_darts, List.countP_map]
    rfl
  have e2 : p.darts.countP (fun d => decide (d.snd = vOne B)) =
      p.support.tail.countP (fun v => decide (v = vOne B)) := by
    rw [← SimpleGraph.Walk.map_snd_darts, List.countP_map]
    rfl
  have h1 := countP_eq_le_one (vOne B) _ (nd.sublist (List.dropLast_sublist _))
  have h2 := countP_eq_le_one (vOne B) _ (nd.sublist (List.tail_sublist _))
  have hor : ∀ l : List (G B).Dart,
      l.countP (fun d => decide (d.fst = vOne B ∨ d.snd = vOne B)) ≤
        l.countP (fun d => decide (d.fst = vOne B)) + l.countP (fun d => decide (d.snd = vOne B)) := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      simp only [List.countP_cons] at ih ⊢
      by_cases ha : d.fst = vOne B <;> by_cases hb : d.snd = vOne B <;> simp [ha, hb] at ih ⊢ <;> omega
  have := hor p.darts
  omega

#print axioms callback_iff_reach
#print axioms reach_of_callback
#print axioms stepOnS_iff_reach
#print axioms L_paid
#print axioms simple_chain
#print axioms funded_darts_le_two

end CollatzConjecture.OriginalWalletGraph
