import Collatz.Community.Ledger.RowZeroShortRoutes
import Collatz.Community.Ledger.RowZeroResidualShare

/-! Eightfold short-route encoding. At a least paid route clock `j ≥ 44` the
last six physical input bits of the payer lie in one of eight classes
modulo 64 (forced by landing on `9B-1 ≡ 8 mod 81`). Each class is swapped for
eight distinct six-bit suffixes that never lower a prefix odd count, so every
short paid parent owns eight distinct words of the ballot convolution.
Task statement by @kelvinleung (via Codex · Astra). -/
namespace CollatzConjecture.RowZeroShortEightfold
open Function Finset RegistryRowZeroWordCount RowZeroBallotConvolution
open FullHorizonOccupancy RegistryPhysicalWords ParityCylinder
open private Route aSet wSet shell shell_mem word_shell shell_prefix same_ancestor
  least_route_words bits_append from Collatz.Community.Ledger.RowZeroShortRoutes

/-- Landing classes `z mod 64` (z = the payer six clocks before landing). -/
def uTab : List ℕ := [0,42,40,32,53,52,17,48]
/-- Row `a` lists the eight replacement suffix residues for class `uTab[a]`. -/
def rTab : List (List ℕ) :=
  [[0,61,18,27,60,41,62,63],[21,42,6,34,46,26,22,50],[20,40,57,14,47,37,58,19],
   [16,32,48,36,33,54,39,56],[35,49,13,5,29,9,31,53],[12,4,28,30,10,3,52,17],
   [23,11,25,15,51,1,7,59],[24,38,55,8,45,2,43,44]]

def uu (a : Fin 8) : ℕ := uTab.getD a.val 0
def rr (a b : Fin 8) : ℕ := (rTab.getD a.val []).getD b.val 0

theorem tab_ult : ∀ a : Fin 8, uu a < 64 := by decide
theorem tab_lt : ∀ a b : Fin 8, rr a b < 64 := by decide

/-- The 64 replacements are pairwise distinct (they partition `ℕ/64`). -/
theorem tab_inj : ∀ a b a' b' : Fin 8, rr a b = rr a' b' → a = a' ∧ b = b' := by
  decide +kernel

/-- No replacement lowers any prefix odd count of its class. -/
theorem tab_mono : ∀ a b : Fin 8, ∀ p : Fin 7,
    shortcutOddCount p.val (uu a) ≤ shortcutOddCount p.val (rr a b) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The landing residue check modulo `5184 = 64·81`. -/
theorem tab_cover : ∀ q : Fin 81, ∀ r : Fin 64, shortcutStep^[6] (r.val + 64*q.val) % 81 = 8 →
    ∃ a : Fin 8, r.val = uu a := by
  decide +kernel

theorem u_of_landing (z : ℕ) (h : shortcutStep^[6] z % 81 = 8) :
    ∃ a : Fin 8, z % 64 = uu a := by
  have hm : Nat.ModEq (81 * 2^(0+6)) z (z % 5184) := by
    rw [show (81:ℕ) * 2^(0+6) = 5184 by norm_num]
    exact (Nat.mod_modEq z 5184).symm
  have tr := @shortcut_trace_modEq 81 0 6 z (z % 5184) 6 hm le_rfl
  rw [show (81:ℕ) * 2^(0+6-6) = 81 by norm_num] at tr
  have tr' : shortcutStep^[6] (z % 5184) % 81 = 8 := by
    unfold Nat.ModEq at tr
    omega
  have split : z % 5184 = z % 64 + 64 * (z % 5184 / 64) := by omega
  rw [split] at tr'
  obtain ⟨a, ha⟩ := tab_cover ⟨z % 5184 / 64, by omega⟩ ⟨z % 64, by omega⟩ tr'
  exact ⟨a, ha⟩

theorem take_app (n : ℕ) (l1 l2 : List Bool) :
    (l1 ++ l2).take n = l1.take n ++ l2.take (n - l1.length) := by
  induction l1 generalizing n with
  | nil => simp
  | cons x t ih =>
    cases n with
    | zero => simp
    | succ n => simp [ih]

theorem split_card (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h]

theorem bits_eq_iff_mod (k x x' : ℕ) : bits k x = bits k x' ↔ x % 2^k = x' % 2^k := by
  constructor
  · intro h
    have c := code_of_bits h
    exact (parityCode_eq_iff_mod_eq k (parityCode k x')
      ⟨x' % 2^k, Nat.mod_lt _ (by positivity)⟩ (parityCode_mod_pow k x') x).mp c
  · intro h
    apply bits_of_code
    rw [← parityCode_mod_pow k x, h, parityCode_mod_pow]

theorem bits_six (x x' : ℕ) : bits 6 x = bits 6 x' ↔ x % 64 = x' % 64 := by
  have h := bits_eq_iff_mod 6 x x'
  rwa [show (2:ℕ)^6 = 64 by norm_num] at h

theorem swap_exists {j : ℕ} (hj : 6 ≤ j) (y r : ℕ) :
    ∃ y', bits j y' = bits (j-6) y ++ bits 6 r := by
  obtain ⟨y', -, hy'⟩ := realizes (bits (j-6) y ++ bits 6 r)
  have hl : (bits (j-6) y ++ bits 6 r).length = j := by simp; omega
  rw [hl] at hy'
  exact ⟨y', hy'⟩

theorem split_word {j y : ℕ} (hj : 6 ≤ j) {a : Fin 8}
    (hu : shortcutStep^[j-6] y % 64 = uu a) :
    bits j y = bits (j-6) y ++ bits 6 (uu a) := by
  have e := bits_append (j-6) 6 y
  rw [show j-6+6 = j by omega] at e
  rw [e]
  congr 1
  exact (bits_six _ _).mpr (by rw [hu, Nat.mod_eq_of_lt (tab_ult a)])

theorem count_take_le (a b : Fin 8) (p : ℕ) :
    ((bits 6 (uu a)).take p).count true ≤ ((bits 6 (rr a b)).take p).count true := by
  by_cases hp : p ≤ 6
  · rw [prefix_count (n := uu a) hp, prefix_count (n := rr a b) hp]
    exact tab_mono a b ⟨p, by omega⟩
  · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega),
      bits_count, bits_count]
    exact tab_mono a b ⟨6, by omega⟩

theorem swap_mono {j y y' : ℕ} (hj : 6 ≤ j) (a b : Fin 8)
    (hu : shortcutStep^[j-6] y % 64 = uu a)
    (hy' : bits j y' = bits (j-6) y ++ bits 6 (rr a b)) (i : ℕ) (hi : i ≤ j) :
    shortcutOddCount i y ≤ shortcutOddCount i y' := by
  rw [← prefix_count (n := y) hi, ← prefix_count (n := y') hi, split_word hj hu, hy',
    take_app, take_app,
    List.count_append, List.count_append]
  exact Nat.add_le_add_left (count_take_le a b _) _

theorem aSet_swap {j y y' : ℕ}
    (mono : ∀ i, i ≤ j → shortcutOddCount i y ≤ shortcutOddCount i y')
    (h : shell j y ∈ aSet j) : shell j y' ∈ aSet j := by
  classical
  obtain ⟨-, g1, g2⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨shell_mem _ _, ?_, ?_⟩
  · intro i ip ij
    have t := g1 i ip ij
    rw [shell_prefix (x := y) ij] at t
    rw [shell_prefix (x := y') ij]
    exact t.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (mono i ij)))
  · rw [shell_prefix (x := y) le_rfl] at g2
    rw [shell_prefix (x := y') le_rfl]
    exact g2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (mono j le_rfl)))

open scoped Classical in
/-- Eightfold refinement of `RowZeroShortRoutes.short_routes`, same filter, same sum. -/
theorem short_routes_eight (L : ℕ) (hL : 40 ≤ L) :
    8 * ((rowZeroBand L).filter (fun B => ∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ L-16 ∧
      shortcutStep^[j] y = 9*B-1)).card ≤ ∑ j ∈ range (L-15), A j * W (L-16-j) := by
  classical
  let source := (rowZeroBand L).filter (fun B => ∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ L-16 ∧
    shortcutStep^[j] y = 9*B-1)
  let target := (range (L-15)).sigma fun j => (aSet j).product (wSet (L-16-j))
  have paths (B : source) : ∃ j, Route B.1 j := by
    obtain ⟨y,j,yp,paid,_,orb⟩ := (mem_filter.mp B.2).2
    exact ⟨j,y,yp,paid,orb⟩
  let j (B : source) := Nat.find (paths B)
  have words (B : source) :
      j B ≤ L-16 ∧ ∃ y < 2^(L-16), shortcutStep^[j B] y = 9*B.1-1 ∧
        shell (j B) y ∈ aSet (j B) ∧ shell (L-16-j B) (9*B.1-1) ∈ wSet (L-16-j B) := by
    have hb := (mem_filter.mp B.2).1
    obtain ⟨y,i,yp,paid,limit,orb⟩ := (mem_filter.mp B.2).2
    have small : j B ≤ L-16 := (Nat.find_min' (paths B) (show Route B.1 i from
      ⟨y,yp,paid,orb⟩)).trans limit
    exact ⟨small,least_route_words hL hb small (Nat.find_spec (paths B))
      (fun a ha => Nat.find_min (paths B) ha)⟩
  have row (B : source) : 2^35 ≤ B.1 ∧ B.1 % 144 = 10 := by
    have hb := (mem_filter.mp B.2).1
    obtain ⟨hI, hrow⟩ := mem_filter.mp hb
    have lo := (mem_Ico.mp hI).1
    exact ⟨(Nat.pow_le_pow_right (by norm_num) (by omega : 35 ≤ L)).trans lo, hrow.2.1⟩
  have early (B : source) : 44 ≤ j B := by
    by_contra hlt
    obtain ⟨y,yp,paid,last⟩ := Nat.find_spec (paths B)
    exact RowZeroClockFloor.no_early_paid (row B).1 (row B).2 (by omega : j B ≤ 43)
      ⟨y,yp,paid,last⟩
  choose y hy using fun B : source => (words B).2
  have land (B : source) : ∃ a : Fin 8, shortcutStep^[j B - 6] (y B) % 64 = uu a := by
    apply u_of_landing
    have e : shortcutStep^[6] (shortcutStep^[j B - 6] (y B)) = 9*B.1-1 := by
      rw [← iterate_add_apply, show 6 + (j B - 6) = j B by have := early B; omega]
      exact (hy B).2.1
    rw [e]
    have := (row B).2
    omega
  choose a ha using land
  have swap (B : source) (b : Fin 8) :=
    swap_exists (by have := early B; omega : 6 ≤ j B) (y B) (rr (a B) b)
  choose y' hy' using swap
  let g (p : source × Fin 8) : target :=
    ⟨⟨j p.1, (shell (j p.1) (y' p.1 p.2), shell (L-16-j p.1) (9*p.1.1-1))⟩,
      mem_sigma.mpr ⟨mem_range.mpr (by show j p.1 < L-15; have := (words p.1).1; omega),
        mem_product.mpr ⟨aSet_swap (fun i hi => swap_mono (by have := early p.1; omega)
          (a p.1) p.2 (ha p.1) (hy' p.1 p.2) i hi) (hy p.1).2.2.1, (hy p.1).2.2.2⟩⟩⟩
  have inject : Injective g := by
    rintro ⟨B, b⟩ ⟨C, c⟩ eq
    have eq := congrArg Subtype.val eq
    have jc : j B = j C := congrArg Sigma.fst eq
    have pair : (shell (j B) (y' B b), shell (L-16-j B) (9*B.1-1)) =
        (shell (j C) (y' C c), shell (L-16-j C) (9*C.1-1)) :=
      congrArg (fun p : Sigma (fun _ : ℕ => ℕ × ℕ) => p.2) eq
    have lo' := congrArg Prod.fst pair
    have hi := congrArg Prod.snd pair
    simp only at lo' hi
    have jb6 : 6 ≤ j B := by have := early B; omega
    have wb : bits (j B) (y' B b) = bits (j B) (y' C c) := by
      rw [← word_shell (j B) (y' B b), lo', ← jc, word_shell]
    have e2 := hy' C c
    have hC := ha C
    rw [← jc] at e2 hC
    rw [hy' B b, e2] at wb
    obtain ⟨pre, suf⟩ := List.append_inj wb (by simp)
    have rmod := (bits_six _ _).mp suf
    rw [Nat.mod_eq_of_lt (tab_lt _ _), Nat.mod_eq_of_lt (tab_lt _ _)] at rmod
    obtain ⟨hab, hbc⟩ := tab_inj _ _ _ _ rmod
    have wy : bits (j B) (y B) = bits (j B) (y C) := by
      rw [split_word jb6 (ha B), split_word jb6 hC, pre, hab]
    have ymod := (bits_eq_iff_mod _ _ _).mp wy
    have lo : shell (j B) (y B) = shell (j B) (y C) := by
      show 2^(j B) + y B % 2^(j B) = 2^(j B) + y C % 2^(j B)
      rw [ymod]
    rw [← jc] at hi
    rw [← (hy B).2.1, ← (hy C).2.1, ← jc] at hi
    have same := same_ancestor (words B).1 (hy B).1 (hy C).1 lo hi
    have ob := (hy B).2.1
    have oc := (hy C).2.1
    rw [← jc, ← same, ob] at oc
    simp only [Prod.mk.injEq]
    exact ⟨Subtype.ext (by omega), hbc⟩
  calc
    8 * source.card = Fintype.card (source × Fin 8) := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, mul_comm]
    _ ≤ Fintype.card target := Fintype.card_le_of_injective g inject
    _ = target.card := Fintype.card_coe _
    _ = _ := by
      dsimp [target]
      rw [card_sigma]
      apply sum_congr rfl
      intro i _
      rw [card_product, (counts_eq_cards i L).1, (counts_eq_cards (L-16-i) L).2.1]
      rfl

#print axioms short_routes_eight

end CollatzConjecture.RowZeroShortEightfold

namespace CollatzConjecture.RowZeroShortEightfold
open Finset RegistryRowZeroWordCount RegistryParentCover FullHorizonOccupancy
open TriplingFullHorizonResidual RowZeroBallotConvolution
open private finite_long genuine from Collatz.Community.Ledger.RowZeroResidualShare
open Classical

private theorem paid_bound8 {L : ℕ} (hL : 40 ≤ L) :
    8 * ((rowZeroBand L).filter (fun B => RowZeroBankResidual.Paid L B)).card ≤
      (∑ j ∈ range (L-15), A j * W (L-16-j)) + 8 * RowZeroLongTail.A17 (L-16) := by
  let short (B : ℕ) := ∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ L-16 ∧ shortcutStep^[j] y=9*B-1
  let paid := fun B => RowZeroBankResidual.Paid L B
  let z := rowZeroBand L
  show 8 * (z.filter paid).card ≤ _
  have part : z.filter paid ⊆ z.filter short ∪ z.filter (fun B => paid B ∧ ¬ short B) := by
    intro B h
    obtain ⟨bz,yes⟩ := mem_filter.mp h
    by_cases hs : short B
    · exact mem_union_left _ (mem_filter.mpr ⟨bz,hs⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨bz,yes,hs⟩)
  have a : 8 * (z.filter short).card ≤ ∑ j ∈ range (L-15), A j * W (L-16-j) :=
    short_routes_eight L hL
  have b : (z.filter (fun B => paid B ∧ ¬ short B)).card ≤
      (RowZeroLongRoutes.shiftedSet L).card := RowZeroLongRoutesExact.long_routes L hL
  rw [RowZeroLongBridge.shiftedSet_card] at b
  have c := (card_le_card part).trans (card_union_le _ _)
  omega

/-- Unpaid (non-`Residual4`) members of the row, against the whole row. -/
private theorem miss_balance {L : ℕ} (hL : 40 ≤ L) :
    8 * ((rowZeroBand L).filter (fun B => ¬ Residual4 B)).card ≤
      8*(L-16) + (∑ j ∈ range (L-15), A j * W (L-16-j)) + 8 * RowZeroLongTail.A17 (L-16) := by
  have ex := RowZeroBankResidual.exceptions_le_bound L hL
  have pb := paid_bound8 hL
  have sp := split_card (rowZeroBand L) Residual4
  omega

/-- Above 3000: at most 13.5005% of the physical row fails `Residual4`. -/
theorem band_misses_tail {L : ℕ} (h : 3000 < L) :
    200000 * ((rowZeroBand L).filter (fun B => ¬ Residual4 B)).card ≤
      27001 * (rowZeroBand L).card := by
  have lo : 40 ≤ L := by omega
  have ex := miss_balance lo
  have a := RowZeroBallotAllLength.ballot_inequality L h
  have b := RowZeroLongTail.long_tail L h
  have m := RowZeroBallotLeBand.M_le_rowZero L (by omega)
  have floor := RowZeroLinearReserve.bank_reserve lo
  omega

/-- Every band: at most 37.5005% of the physical row fails `Residual4`. -/
theorem band_misses (L : ℕ) :
    200000 * ((rowZeroBand L).filter (fun B => ¬ Residual4 B)).card ≤
      75001 * (rowZeroBand L).card := by
  by_cases small : L ≤ 42
  · have e : (rowZeroBand L).filter (fun B => ¬ Residual4 B) = ∅ :=
      filter_false_of_mem (fun B h => not_not.mpr (RowZeroClockFloor.small_band_r4 small h))
    rw [e, card_empty]
    omega
  by_cases big : 3000 < L
  · have := band_misses_tail big
    omega
  have lo : 40 ≤ L := by omega
  have ex := miss_balance lo
  have g := RowZeroLongCertificate.finite_window L (by omega) (by omega)
  rw [finite_long] at g
  have m := RowZeroBallotLeBand.M_le_rowZero L (by omega)
  have floor := RowZeroLinearReserve.bank_reserve lo
  omega

/-- Arbitrary-subset form (e.g. one tested binary/ternary cylinder): no union bound. -/
theorem subset_misses (L : ℕ) {U : Finset ℕ} (hU : U ⊆ rowZeroBand L) :
    200000 * (U.filter (fun B => ¬ Residual4 B)).card ≤ 75001 * (rowZeroBand L).card :=
  (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hU))).trans (band_misses L)

theorem subset_misses_tail {L : ℕ} (h : 3000 < L) {U : Finset ℕ} (hU : U ⊆ rowZeroBand L) :
    200000 * (U.filter (fun B => ¬ Residual4 B)).card ≤ 27001 * (rowZeroBand L).card :=
  (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hU))).trans (band_misses_tail h)

theorem all_sizes_210 (L : ℕ) :
    (actual L).card ≤ 210 * RowZeroResidualShare.survivors L := by
  have hs : RowZeroResidualShare.survivors L = ((rowZeroBand L).filter Residual4).card := rfl
  have mb := band_misses L
  have sp := split_card (rowZeroBand L) Residual4
  have reg := RegistryOriginalComparison.unconditional L
  omega

theorem tail_152 {L : ℕ} (h : 3000 < L) :
    (actual L).card ≤ 152 * RowZeroResidualShare.survivors L := by
  have hs : RowZeroResidualShare.survivors L = ((rowZeroBand L).filter Residual4).card := rfl
  have mb := band_misses_tail h
  have sp := split_card (rowZeroBand L) Residual4
  have reg := RegistryOriginalComparison.unconditional L
  omega

/-- The 1/210 share in the literal intersection `S ∩ Residual4`. -/
theorem original_residual_210 (L : ℕ) :
    (actual L).card ≤ 210 * ((actual L).filter Residual4).card :=
  (all_sizes_210 L).trans (Nat.mul_le_mul_left _ (card_le_card (genuine L)))

theorem original_tail_152 {L : ℕ} (h : 3000 < L) :
    (actual L).card ≤ 152 * ((actual L).filter Residual4).card :=
  (tail_152 h).trans (Nat.mul_le_mul_left _ (card_le_card (genuine L)))

#print axioms band_misses
#print axioms band_misses_tail
#print axioms subset_misses
#print axioms subset_misses_tail
#print axioms all_sizes_210
#print axioms tail_152
#print axioms original_residual_210
#print axioms original_tail_152
end CollatzConjecture.RowZeroShortEightfold
