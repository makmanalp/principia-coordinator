import Mathlib

/-!
# Partition-certificate antichain leaf bound

Abstract finite version of the partition-certificate leaf bound of findings note n-5e013e8da6
(part lean-edfb7c46e8e3, @jackrichardson via Toby), building on n-5435829e88 (claim
leaves ≥ R_d(W)), n-63130fc1c1 (R_d convention) and n-a529575175 (DAG sharing caveat).

Words are `List Bool` (nodes of the binary prefix tree), the order is `List.IsPrefix` (`<+:`).

* `antichain_le_leaves`: a prefix-free leaf set `L` covering (from below) every node of an
  antichain `A` has `A.card ≤ L.card`. (The proof does not even need `L` prefix-free: two
  antichain nodes below the same leaf would be comparable; see `antichain_le_leaves_of_cover`.)
* `antichain_le_leaves_strict`: same bound under the strict-descendant cover hypothesis.
* `level_le_leaves`: the level (R_d) form, `A` a set of depth-`d` words.
* `sharp_root`, `sharp_mixed_depth`: sharpness, including a mixed-depth antichain of size 3 in an
  open tree whose level counts are all ≤ 2.
* `necessity_root_leaf`: without the cover hypothesis (root leaf shared as an ancestor of all
  depth-`d` nodes) the bound fails for every `d ≥ 1`.
* `dag_escape`: the complete depth-`d` tree has `2^d` partition leaves while a hash-consed DAG
  needs only `d + 1` shared nodes (`d + 1 ≤ 2^d`); interpretation only, in this docstring.
-/

namespace PartitionLeafBound

/-- No leaf is a strict prefix of another. -/
def PrefixFree (L : Finset (List Bool)) : Prop :=
  ∀ l ∈ L, ∀ l' ∈ L, l <+: l' → l = l'

/-- Pairwise incomparable under the prefix order. -/
def Antichain (A : Finset (List Bool)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a <+: b → a = b

/-- Core bound: the prefix-freeness of `L` is not needed. -/
theorem antichain_le_leaves_of_cover (L A : Finset (List Bool)) (hA : Antichain A)
    (hcover : ∀ a ∈ A, ∃ l ∈ L, a <+: l) : A.card ≤ L.card := by
  classical
  choose! f hfL hfp using hcover
  refine Finset.card_le_card_of_injOn f (fun a ha => hfL a ha) ?_
  intro a ha b hb hab
  have hb' : b <+: f a := by rw [hab]; exact hfp b hb
  rcases le_total a.length b.length with h | h
  · exact hA a ha b hb (List.prefix_of_prefix_length_le (hfp a ha) hb' h)
  · exact (hA b hb a ha (List.prefix_of_prefix_length_le hb' (hfp a ha) h)).symm

/-- (1) Antichain leaf bound. -/
theorem antichain_le_leaves (L A : Finset (List Bool)) (_hL : PrefixFree L) (hA : Antichain A)
    (hcover : ∀ a ∈ A, ∃ l ∈ L, a <+: l) : A.card ≤ L.card :=
  antichain_le_leaves_of_cover L A hA hcover

/-- (1') Strict-descendant cover version. -/
theorem antichain_le_leaves_strict (L A : Finset (List Bool)) (hL : PrefixFree L)
    (hA : Antichain A) (hcover : ∀ a ∈ A, ∃ l ∈ L, a <+: l ∧ a ≠ l) : A.card ≤ L.card :=
  antichain_le_leaves L A hL hA (fun a ha => by
    obtain ⟨l, hl, hp, _⟩ := hcover a ha
    exact ⟨l, hl, hp⟩)

/-- A set of words of one length is an antichain. -/
theorem antichain_of_length (A : Finset (List Bool)) (d : ℕ) (hlen : ∀ a ∈ A, a.length = d) :
    Antichain A := fun a ha b hb hab =>
  hab.eq_of_length ((hlen a ha).trans (hlen b hb).symm)

/-- (2) Level (R_d) form. -/
theorem level_le_leaves (L A : Finset (List Bool)) (d : ℕ) (hL : PrefixFree L)
    (hlen : ∀ a ∈ A, a.length = d) (hcover : ∀ a ∈ A, ∃ l ∈ L, a <+: l) :
    A.card ≤ L.card :=
  antichain_le_leaves L A hL (antichain_of_length A d hlen) hcover

/-- (2') Level form with an open set `O` of surviving nodes: `R_d` = open depth-`d` nodes. -/
theorem level_count_le_leaves (L O : Finset (List Bool)) (d : ℕ) (hL : PrefixFree L)
    (hcover : ∀ a ∈ O, a.length = d → ∃ l ∈ L, a <+: l) :
    (O.filter (fun w => w.length = d)).card ≤ L.card :=
  level_le_leaves L _ d hL (fun a ha => (Finset.mem_filter.mp ha).2)
    (fun a ha => hcover a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)

/-- (3a) Sharpness at the root: `A = {[]}`, `L = {[false]}`. -/
theorem sharp_root :
    PrefixFree {[false]} ∧ Antichain {[]} ∧
      (∀ a ∈ ({[]} : Finset (List Bool)), ∃ l ∈ ({[false]} : Finset (List Bool)),
        a <+: l ∧ a ≠ l) ∧
      ({[]} : Finset (List Bool)).card = ({[false]} : Finset (List Bool)).card := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro l hl l' hl' _
    simp only [Finset.mem_singleton] at hl hl'
    rw [hl, hl']
  · intro a ha b hb _
    simp only [Finset.mem_singleton] at ha hb
    rw [ha, hb]
  · intro a ha
    simp only [Finset.mem_singleton] at ha
    subst ha
    exact ⟨[false], Finset.mem_singleton_self _, List.nil_prefix, by simp⟩

/-- The open tree of the mixed-depth example. -/
def openTree : Finset (List Bool) := {[], [false], [true], [true, false], [true, true]}

/-- The mixed-depth antichain `{0, 10, 11}`. -/
def mixedA : Finset (List Bool) := {[false], [true, false], [true, true]}

/-- Leaves strictly below each node of `mixedA`. -/
def mixedL : Finset (List Bool) := {[false, false], [true, false, false], [true, true, false]}

/-- (3b) Mixed-depth sharpness: an antichain of size 3 inside an open tree with every level
count ≤ 2, covered strictly by a prefix-free leaf set of size 3. -/
theorem sharp_mixed_depth :
    mixedA ⊆ openTree ∧ Antichain mixedA ∧ PrefixFree mixedL ∧
      (∀ a ∈ mixedA, ∃ l ∈ mixedL, a <+: l ∧ a ≠ l) ∧
      mixedA.card = 3 ∧ mixedL.card = 3 ∧
      (∀ d, (openTree.filter (fun w => w.length = d)).card ≤ 2) := by
  refine ⟨by decide, by unfold Antichain; decide, by unfold PrefixFree; decide, by decide,
    by decide, by decide, ?_⟩
  intro d
  rcases d with _ | _ | _ | d
  · decide
  · decide
  · decide
  · have : openTree.filter (fun w => w.length = d + 3) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx
      simp only [openTree, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [this]
    simp

/-- All words of length `d`. -/
def words (d : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin d → Bool)).image List.ofFn

theorem mem_words {d : ℕ} {w : List Bool} : w ∈ words d ↔ w.length = d := by
  constructor
  · intro h
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp h
    exact List.length_ofFn
  · intro h
    subst h
    exact Finset.mem_image.mpr ⟨fun i => w.get i, Finset.mem_univ _, List.ofFn_get w⟩

theorem card_words (d : ℕ) : (words d).card = 2 ^ d := by
  unfold words
  rw [Finset.card_image_of_injective _ List.ofFn_injective]
  simp

/-- (4) Necessity of the cover hypothesis: the root leaf `{[]}` lies above every depth-`d` node
(ancestor sharing), the strict cover fails, and the bound fails for `d ≥ 1`. -/
theorem necessity_root_leaf (d : ℕ) (hd : 1 ≤ d) :
    PrefixFree {[]} ∧ Antichain (words d) ∧
      (∀ a ∈ words d, ([] : List Bool) <+: a) ∧
      ¬ (∀ a ∈ words d, ∃ l ∈ ({[]} : Finset (List Bool)), a <+: l ∧ a ≠ l) ∧
      ({[]} : Finset (List Bool)).card < (words d).card := by
  refine ⟨?_, antichain_of_length _ d (fun a ha => mem_words.mp ha),
    fun a _ => List.nil_prefix, ?_, ?_⟩
  · intro l hl l' hl' _
    simp only [Finset.mem_singleton] at hl hl'
    rw [hl, hl']
  · intro h
    have hmem : List.replicate d false ∈ words d := mem_words.mpr (List.length_replicate)
    obtain ⟨l, hl, hp, _⟩ := h _ hmem
    simp only [Finset.mem_singleton] at hl
    subst hl
    have := hp.length_le
    simp at this
    omega
  · rw [card_words, Finset.card_singleton]
    exact Nat.one_lt_two_pow (by omega)

/-- (4') Existential form of the necessity counterexample. -/
theorem necessity_exists :
    ∃ L A : Finset (List Bool), PrefixFree L ∧ Antichain A ∧
      ¬ (∀ a ∈ A, ∃ l ∈ L, a <+: l ∧ a ≠ l) ∧ L.card < A.card := by
  obtain ⟨h1, h2, _, h4, h5⟩ := necessity_root_leaf 1 le_rfl
  exact ⟨_, _, h1, h2, h4, h5⟩

/-- (5) DAG escape arithmetic: the complete depth-`d` tree is a prefix-free partition with
`2^d` leaves, while `d + 1` shared nodes (one per depth) suffice for a hash-consed DAG. -/
theorem dag_escape (d : ℕ) :
    PrefixFree (words d) ∧ (words d).card = 2 ^ d ∧ d + 1 ≤ 2 ^ d := by
  refine ⟨fun l hl l' hl' h => antichain_of_length _ d (fun a ha => mem_words.mp ha)
    l hl l' hl' h, card_words d, ?_⟩
  induction d with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

end PartitionLeafBound
