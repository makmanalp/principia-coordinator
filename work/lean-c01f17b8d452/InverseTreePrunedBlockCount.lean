import Collatz.Community.Ledger.InverseTreePruningCount
import Collatz.Community.Ledger.WalletCountedOrbitBlocks

/-! Pruned inverse-tree block count (part lean-c01f17b8d452).

At each node `b` of the inverse odd tree (`WalletInverseOddGrowth.child`) the two
children have clocks forming one of the pairs {2,4},{1,3},{2,6},{3,5},{4,6},{1,5}.
Letter `false` takes the cheaper child (clock ≤ 4), letter `true` the costlier one
(clock ≤ 6).  A word with at most `h/2` costlier letters has total exponent `≤ 5h`, so
its endpoint `y` satisfies `3^h * y ≤ 32^h * b`; complementation
(`InverseTreePruningCore.two_pow_le_two_mul_card_prunedWords`) leaves at least
`2^(h-1)` such words, and distinct words give distinct endpoints.

Main theorem `count_pruned`: `WalletCountedOrbitBlocks.count` with `32^h` in place of
`64^h` and `2^(h-1)` blocks in place of `2^h`, in every window-start progression
`t ≡ s [MOD m]`.  Builds on WalletInverseOddGrowth / WalletOrbitBlockEmbedding /
WalletCountedOrbitBlocks and the staged slices InverseTreePruningCore (@tcejvan19)
and InverseTreePruningCount (@jackrichardson).  The weighted optimum
(3/16)^δ+(3/64)^δ=1 is not formalized here. -/

namespace CollatzConjecture.InverseTreePrunedBlocks
open WalletWholeWindow (T)
open WalletInverseOddGrowth (child clock)
open WalletOrbitBlockEmbedding (UnitTarget)
open InverseTreePruningCore (prunedWords costlierCount)

/-- The side taken at node `b` for letter `x`: `false` = cheaper clock, `true` = costlier. -/
def pick (b : ℕ) (x : Bool) : Bool :=
  if clock (b % 9) false ≤ clock (b % 9) true then x else !x

theorem pick_clock_aux (r : ℕ) (hr : r < 9) (x : Bool) :
    clock r (if clock r false ≤ clock r true then x else !x) ≤ (if x then 6 else 4) := by
  interval_cases r <;> cases x <;> decide

theorem pick_clock (b : ℕ) (x : Bool) : clock (b % 9) (pick b x) ≤ (if x then 6 else 4) :=
  pick_clock_aux (b % 9) (Nat.mod_lt _ (by decide)) x

theorem pick_inj (b : ℕ) {x y : Bool} (h : pick b x = pick b y) : x = y := by
  unfold pick at h
  split_ifs at h
  · exact h
  · cases x <;> cases y <;> simp_all

theorem three_child_le (s : Bool) (b : ℕ) : 3 * child s b ≤ 2 ^ (clock (b % 9) s) * b := by
  show 3 * ((2 ^ (clock (b % 9) s) * b - 1) / 3) ≤ 2 ^ (clock (b % 9) s) * b
  generalize 2 ^ (clock (b % 9) s) * b = X
  omega

/-- Endpoint of a word, outermost letter first. -/
def descend : ℕ → List Bool → ℕ
  | b, [] => b
  | b, x :: w => descend (child (pick b x) b) w

theorem step {n E e k d c b : ℕ} (hk : k ≤ e) (h1 : 3 ^ n * d ≤ 2 ^ E * c)
    (h2 : 3 * c ≤ 2 ^ k * b) : 3 ^ (n + 1) * d ≤ 2 ^ (E + e) * b := by
  have h3 : 2 ^ k ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hk
  calc 3 ^ (n + 1) * d = 3 * (3 ^ n * d) := by ring
    _ ≤ 3 * (2 ^ E * c) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ E * (3 * c) := by ring
    _ ≤ 2 ^ E * (2 ^ k * b) := Nat.mul_le_mul_left _ h2
    _ ≤ 2 ^ E * (2 ^ e * b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
    _ = 2 ^ (E + e) * b := by ring

theorem descend_props (w : List Bool) : ∀ b : ℕ, Odd b → ¬3 ∣ b →
    Odd (descend b w) ∧ ¬3 ∣ descend b w ∧
    3 ^ w.length * descend b w ≤ 2 ^ (4 * w.length + 2 * w.count true) * b ∧
    ∃ j ≤ 6 * w.length, T^[j] (descend b w) = b := by
  induction w with
  | nil =>
    intro b bo bu
    simp only [descend, List.length_nil, List.count_nil]
    exact ⟨bo, bu, by simp, 0, le_rfl, rfl⟩
  | cons x w ih =>
    intro b bo bu
    obtain ⟨co, cu, _, path⟩ := WalletInverseOddGrowth.one (pick b x) b bo.pos bu
    obtain ⟨dodd, du, dle, j, jle, dpath⟩ := ih _ co cu
    have kle := pick_clock b x
    have k6 : clock (b % 9) (pick b x) ≤ 6 := le_trans kle (by cases x <;> decide)
    have cle := three_child_le (pick b x) b
    have hexp : 4 * (x :: w).length + 2 * (x :: w).count true
        = (4 * w.length + 2 * w.count true) + (if x then 6 else 4) := by
      cases x <;> simp [List.count_cons] <;> omega
    simp only [descend]
    refine ⟨dodd, du, ?_, clock (b % 9) (pick b x) + j, ?_, ?_⟩
    · rw [hexp, List.length_cons]
      exact step kle dle cle
    · simp only [List.length_cons]; omega
    · rw [Function.iterate_add_apply, dpath, path]

theorem descend_inj (w : List Bool) : ∀ w' : List Bool, w.length = w'.length →
    ∀ b b' : ℕ, Odd b → ¬3 ∣ b → Odd b' → ¬3 ∣ b' →
    descend b w = descend b' w' → b = b' ∧ w = w' := by
  induction w with
  | nil =>
    intro w' hl b b' _ _ _ _ he
    cases w' with
    | nil => exact ⟨he, rfl⟩
    | cons _ _ => simp at hl
  | cons x w ih =>
    intro w' hl b b' bo bu bo' bu' he
    cases w' with
    | nil => simp at hl
    | cons y w' =>
      simp only [descend] at he
      obtain ⟨co, cu, _, _⟩ := WalletInverseOddGrowth.one (pick b x) b bo.pos bu
      obtain ⟨co', cu', _, _⟩ := WalletInverseOddGrowth.one (pick b' y) b' bo'.pos bu'
      obtain ⟨hc, hw⟩ := ih w' (by simpa using hl) _ _ co cu co' cu' he
      obtain ⟨hs, hb⟩ := WalletInverseOddGrowth.inject bo bo' bu bu' hc
      subst hb
      exact ⟨rfl, by rw [pick_inj b hs, hw]⟩

theorem costlierCount_eq_sum {h : ℕ} (v : Fin h → Bool) :
    costlierCount v = ∑ i, if v i = true then 1 else 0 := by
  show (Finset.univ.filter (fun i => v i = true)).card = _
  rw [Finset.card_filter]

theorem count_ofFn : ∀ {h : ℕ} (v : Fin h → Bool), (List.ofFn v).count true = costlierCount v
  | 0, v => by simp [costlierCount_eq_sum]
  | h + 1, v => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn (fun i => v i.succ),
      costlierCount_eq_sum, costlierCount_eq_sum, Fin.sum_univ_succ]
    cases h0 : v 0 <;> simp [h0] <;> omega

/-- Pruned layers: `2^(h-1)` distinct odd non-multiples of 3 above `a`, each with
`3^h * y ≤ 32^h * a` and reaching `a` in at most `6h` shortcut steps. -/
theorem pruned_layers (h a : ℕ) (ao : Odd a) (au : ¬3 ∣ a) :
    ∃ D : Finset ℕ, D.card = 2 ^ (h - 1) ∧ ∀ y ∈ D, Odd y ∧ ¬3 ∣ y ∧
      3 ^ h * y ≤ 32 ^ h * a ∧ ∃ j ≤ 6 * h, T^[j] y = a := by
  classical
  let e : (Fin h → Bool) → ℕ := fun v => descend a (List.ofFn v)
  have einj : Function.Injective e := by
    intro v v' hv
    exact List.ofFn_injective
      (descend_inj (List.ofFn v) (List.ofFn v') (by simp) a a ao au ao au hv).2
  have hc : 2 ^ (h - 1) ≤ ((prunedWords h).image e).card := by
    rw [Finset.card_image_of_injective _ einj]
    have := InverseTreePruningCore.two_pow_le_two_mul_card_prunedWords h
    cases h with
    | zero => rw [Nat.zero_sub, pow_zero]; rw [pow_zero] at this; omega
    | succ k => rw [Nat.add_sub_cancel]; rw [pow_succ] at this; omega
  obtain ⟨D, hsub, hcard⟩ := Finset.exists_subset_card_eq hc
  refine ⟨D, hcard, ?_⟩
  intro y hy
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hsub hy)
  have hp := InverseTreePruningCore.mem_prunedWords.mp hv
  obtain ⟨yo, yu, yle, j, jle, path⟩ := descend_props (List.ofFn v) a ao au
  rw [List.length_ofFn, count_ofFn] at yle
  rw [List.length_ofFn] at jle
  refine ⟨yo, yu, ?_, j, jle, path⟩
  have h5 : 4 * h + 2 * costlierCount v ≤ 5 * h := by omega
  have hpow : (2 : ℕ) ^ (4 * h + 2 * costlierCount v) ≤ 32 ^ h := by
    calc (2 : ℕ) ^ (4 * h + 2 * costlierCount v) ≤ 2 ^ (5 * h) :=
          Nat.pow_le_pow_right (by decide) h5
      _ = 32 ^ h := by rw [pow_mul]; norm_num
  exact yle.trans (Nat.mul_le_mul_right _ hpow)

/-- `WalletCountedOrbitBlocks.count` with the pruned tree: `2^(h-1)` synchronized blocks
in the window-start progression `t ≡ s [MOD m]`, with `3^h * t ≤ K * 32^h`. -/
theorem count_pruned (b : ℕ) (unit : ¬3 ∣ b) (L m s H : ℕ) (mp : 0 < m) :
    ∃ K, ∀ h, ∃ S : Finset ℕ, S.card = 2 ^ (h - 1) ∧ ∀ t ∈ S, H ≤ t ∧ t ≡ s [MOD m] ∧
      3 ^ h * t ≤ K * 32 ^ h ∧ ∃ j ≤ K + 6 * h, ∀ i ≤ L, T^[j] (t + i) = b := by
  classical
  have bp : 0 < b := by by_contra! h; omega
  let a := child false b
  let p := clock (b % 9) false
  obtain ⟨ao, au, _, endA⟩ := WalletInverseOddGrowth.one false b bp unit
  obtain ⟨C, start, clk, inj, cert⟩ := WalletOrbitBlockEmbedding.embedding L m s H mp
  let K := C * a + C + p
  refine ⟨K, ?_⟩
  intro h
  obtain ⟨D, num, tree⟩ := pruned_layers h a ao au
  let pack (v : {x // x ∈ D}) : UnitTarget :=
    ⟨v.val, (tree _ v.property).1, (tree _ v.property).2.1⟩
  have inject : Function.Injective (fun v => start (pack v)) := by
    intro v w eq
    exact Subtype.ext (congrArg (fun y : UnitTarget => y.val) (inj eq))
  refine ⟨D.attach.image (fun v => start (pack v)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inject, Finset.card_attach, num]
  intro t ht
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨lo, hi, time, phase, gate⟩ := cert (pack v)
  obtain ⟨_, _, cost, j, jh, path⟩ := tree _ v.property
  refine ⟨lo, phase, ?_, p + j + clk (pack v), by dsimp [K]; omega, ?_⟩
  · change start (pack v) ≤ C * v.val at hi
    calc 3 ^ h * start (pack v) ≤ 3 ^ h * (C * v.val) := Nat.mul_le_mul_left _ hi
         _ = C * (3 ^ h * v.val) := by ring
         _ ≤ C * (32 ^ h * a) := Nat.mul_le_mul_left _ cost
         _ = C * a * 32 ^ h := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [K]; omega)
  intro i il
  rw [Function.iterate_add_apply, (gate i il).1, Function.iterate_add_apply]
  change T^[p] (T^[j] v.val) = b
  rw [path]; exact endA

#print axioms count_pruned
end CollatzConjecture.InverseTreePrunedBlocks
