import Collatz.Community.Ledger.Row314MoreOwnRowBooks
import Collatz.Community.Ledger.ThreeRow224Closed

/-!
# Rank-Cycle Obstruction Between Row314MoreOwnRowBooks.EEven and ThreeRow224Closed

Lean formalization of the exact 2-cycle obstruction (confirmed in note `n-68e2f3a12b`):
along the infinite progression
`cycleB j = 1234 + 663552 * j` (`= 82 + 1152 * (1 + 576 * j)`, row 314) and
`cycleC j = 3700 + 1990656 * j = 3 * cycleB j - 2` (`= 244 + 576 * (6 + 3456 * j)`, row 224 height 3):
1. `cycleC j` is an admissible helper inside `MenuGateCertificates.Buy` for `Row314MoreOwnRowBooks.EEven.menu`
   at caller `cycleB j` (`Cheap7`, `¬Height6`, `Other EEven.menu`, `0 < c`, `c % 9 = 1`, `c ≤ 2^34 * b`).
2. `cycleB j` is an admissible helper inside `Row224HeightThreeDAG.Buyer` at caller `cycleC j`
   for every fee `1 ≤ fee` (in particular for node 16's fee `8388844` and `Row224HeightThreeComplete.cap`),
   satisfying `Cheap7`, `b % 288 = 82`, `0 < b`, `b % 9 = 1`, `b ≤ fee * c`.
3. Consequently, for EVERY `j : ℕ`, NO well-founded relation `R : ℕ → ℕ → Prop` — and in particular
   NO natural-valued rank `W : ℕ → ℕ` — can simultaneously make both `Row314MoreOwnRowBooks.EEven`
   (`MenuGateCertificates.Buy`) and `ThreeRow224Closed.three` (`Row224HeightThreeDAG.Buyer`) strict.
4. Also certifies the exact node-16 header in `Row224HeightThreeTable.table` (`seed = 6, period = 216,
   fee = 8388844`) and its first primitive back-edge `⟨1234, 41472⟩` matching `cycleB j` at `u = 16 * j`,
   plus the additional verified 2-cycles `(6994, 20980)`, `(10450, 31348)`, and `(33490, 100468)`.
-/

namespace CollatzConjecture.Row314Row224RankCycleObstruction

open ThreeHeightSixGateCertificates (Form value Safe safe_at Height6)
open ThreeCompanionSevenRank (Cheap7)
open MenuGateCertificates (Other Mine mine_at)
open Row314MoreOwnRowBooks.EEven (menu)
open Row224HeightThreeDAG (Node)

set_option maxRecDepth 60000
set_option maxHeartbeats 16000000

/-- Infinite progression of row-314 callers in the 2-cycle: `1234 + 663552 * j`. -/
def formB : Form := ⟨1234, 663552⟩

/-- Infinite progression of row-224 height-3 callers in the 2-cycle: `3700 + 1990656 * j`. -/
def formC : Form := ⟨3700, 1990656⟩

abbrev cycleB (j : ℕ) : ℕ := value formB j
abbrev cycleC (j : ℕ) : ℕ := value formC j

/-- A relation `R` makes `Row314MoreOwnRowBooks.EEven` (`MenuGateCertificates.Buy`) strict at `b`. -/
def StrictEEvenAt (R : ℕ → ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c, Cheap7 c → ¬Height6 c → Other menu c → 0 < c → c % 9 = 1 → c ≤ 2 ^ 34 * b → R c b

/-- A relation `R` makes `Row224HeightThreeDAG.Buyer` strict at `c` with budget multiplier `fee`. -/
def StrictRow224At (R : ℕ → ℕ → Prop) (fee c : ℕ) : Prop :=
  ∀ b, Cheap7 b → b % 288 = 82 → 0 < b → b % 9 = 1 → b ≤ fee * c → R b c

private theorem formB_safe : Safe formB := by decide
private theorem formC_safe : Safe formC := by decide
private theorem formC_mine : Mine menu formC := by decide

theorem cycle_relation (j : ℕ) :
    cycleC j = 3 * cycleB j - 2 ∧
    cycleB j = 82 + 1152 * (1 + 576 * j) ∧
    cycleC j = 244 + 576 * (6 + 3456 * j) := by
  unfold cycleB cycleC value formB formC
  dsimp only
  omega

/-- Every `cycleC j` is an admissible helper in `MenuGateCertificates.Buy` at caller `cycleB j`. -/
theorem cycleC_admissible_for_EEven (j : ℕ) :
    Cheap7 (cycleC j) ∧ ¬Height6 (cycleC j) ∧ Other menu (cycleC j) ∧
    0 < cycleC j ∧ cycleC j % 9 = 1 ∧ cycleC j ≤ 2 ^ 34 * cycleB j := by
  obtain ⟨hcheap, hnsix, hunit⟩ := safe_at formC_safe j
  have hoth := mine_at formC_mine j
  refine ⟨hcheap, hnsix, hoth, ?_, hunit, ?_⟩
  · unfold cycleC value formC; dsimp only; omega
  · have hbound : cycleC j ≤ 3 * cycleB j := by
      unfold cycleB cycleC value formB formC; dsimp only; omega
    exact hbound.trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2 ^ 34))

/-- Every `cycleB j` is an admissible helper in `Row224HeightThreeDAG.Buyer` at caller `cycleC j`
    for every fee `1 ≤ fee`. -/
theorem cycleB_admissible_for_Row224 (j : ℕ) {fee : ℕ} (hfee : 1 ≤ fee) :
    Cheap7 (cycleB j) ∧ cycleB j % 288 = 82 ∧
    0 < cycleB j ∧ cycleB j % 9 = 1 ∧ cycleB j ≤ fee * cycleC j := by
  obtain ⟨hcheap, _, hunit⟩ := safe_at formB_safe j
  refine ⟨hcheap, ?_, ?_, hunit, ?_⟩
  · unfold cycleB value formB; dsimp only; omega
  · unfold cycleB value formB; dsimp only; omega
  · have hle : cycleB j ≤ cycleC j := by
      unfold cycleB cycleC value formB formC; dsimp only; omega
    have hmul : cycleC j ≤ fee * cycleC j := by
      simpa using Nat.mul_le_mul_right (cycleC j) hfee
    exact hle.trans hmul

/-- No well-founded relation `R` can make both `EEven.Buy` at `cycleB j` and
    `Row224HeightThreeDAG.Buyer` at `cycleC j` strict (for any `j` and any `fee ≥ 1`). -/
theorem no_wellFounded_common_strict (j : ℕ) {fee : ℕ} (hfee : 1 ≤ fee)
    {R : ℕ → ℕ → Prop} (hwf : WellFounded R) :
    ¬(StrictEEvenAt R (cycleB j) ∧ StrictRow224At R fee (cycleC j)) := by
  rintro ⟨hE, h224⟩
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := cycleC_admissible_for_EEven j
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := cycleB_admissible_for_Row224 j hfee
  have hCB : R (cycleC j) (cycleB j) := hE (cycleC j) hc1 hc2 hc3 hc4 hc5 hc6
  have hBC : R (cycleB j) (cycleC j) := h224 (cycleB j) hb1 hb2 hb3 hb4 hb5
  have hacc : ∀ x, Acc R x → x ≠ cycleB j ∧ x ≠ cycleC j := by
    intro x hx
    induction hx with
    | intro y _ ih =>
      constructor
      · intro hy
        subst hy
        exact (ih (cycleC j) hCB).2 rfl
      · intro hy
        subst hy
        exact (ih (cycleB j) hBC).1 rfl
  exact (hacc (cycleB j) (hwf.apply (cycleB j))).1 rfl

/-- No natural-valued rank `W : ℕ → ℕ` can make both books strict on `cycleB j ↔ cycleC j`
    (in particular on `1234 ↔ 3700` at `j = 0`). -/
theorem no_nat_rank_common_strict (j : ℕ) {fee : ℕ} (hfee : 1 ≤ fee) (W : ℕ → ℕ) :
    ¬(StrictEEvenAt (fun x y => W x < W y) (cycleB j) ∧
      StrictRow224At (fun x y => W x < W y) fee (cycleC j)) := by
  rintro ⟨hE, h224⟩
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := cycleC_admissible_for_EEven j
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := cycleB_admissible_for_Row224 j hfee
  have hCB : W (cycleC j) < W (cycleB j) := hE (cycleC j) hc1 hc2 hc3 hc4 hc5 hc6
  have hBC : W (cycleB j) < W (cycleC j) := h224 (cycleB j) hb1 hb2 hb3 hb4 hb5
  omega

/-- Base instance `1234 ↔ 3700` (`j = 0`, `fee = 8388844` matching node 16). -/
theorem no_nat_rank_1234_3700 (W : ℕ → ℕ) :
    ¬(StrictEEvenAt (fun x y => W x < W y) 1234 ∧
      StrictRow224At (fun x y => W x < W y) 8388844 3700) :=
  no_nat_rank_common_strict 0 (by decide) W

/-- Global statement: no well-founded relation `R` can make `EEven.Buy` strict on all
    `82 + 1152 * t` (`t % 262144 ≠ 0`) and `Row224HeightThreeDAG.Buyer` strict on all
    `244 + 576 * s` (`fee ≥ 1`). -/
theorem no_global_common_strict_relation {fee : ℕ} (hfee : 1 ≤ fee)
    {R : ℕ → ℕ → Prop} (hwf : WellFounded R) :
    ¬((∀ t, t % 262144 ≠ 0 → StrictEEvenAt R (82 + 1152 * t)) ∧
      (∀ s, StrictRow224At R fee (244 + 576 * s))) := by
  rintro ⟨hAllE, hAll224⟩
  apply no_wellFounded_common_strict 0 hfee hwf
  refine ⟨?_, ?_⟩
  · simpa [cycleB, value, formB] using hAllE 1 (by decide)
  · simpa [cycleC, value, formC] using hAll224 6

private theorem node16_uniq :
    ∀ i : Fin Row224HeightThreeTable.table.size,
      6 % Row224HeightThreeTable.table[i].period = Row224HeightThreeTable.table[i].seed →
      i.val = 16 := by
  decide +kernel

/-- Node 16 in `Row224HeightThreeTable.table` has header
    `(seed = 6, period = 216, clock = 9, fee = 8388844)`, covers `cycleC j` at `u = 16 * j`,
    and is the UNIQUE header among all 1,059 nodes in `Row224HeightThreeTable.table` covering `t = 6`. -/
theorem node16_unique_cover :
    ∃ n : Node,
      Row224HeightThreeTable.table[16]? = some n ∧
      n.seed = 6 ∧ n.period = 216 ∧ n.clock = 9 ∧ n.fee = 8388844 ∧
      (∀ j : ℕ, value n.source (16 * j) = cycleC j) ∧
      (∀ i : Fin Row224HeightThreeTable.table.size,
        6 % Row224HeightThreeTable.table[i].period = Row224HeightThreeTable.table[i].seed →
        i.val = 16) := by
  have h16 : (Row224HeightThreeTable.table[16]?).isSome = true := by decide +kernel
  cases hget : Row224HeightThreeTable.table[16]? with
  | none => simp [hget] at h16
  | some n =>
    have hseed : n.seed = 6 := by
      have : (Row224HeightThreeTable.table[16]?.map (·.seed)) = some 6 := by decide +kernel
      simpa [hget] using this
    have hper : n.period = 216 := by
      have : (Row224HeightThreeTable.table[16]?.map (·.period)) = some 216 := by decide +kernel
      simpa [hget] using this
    have hclk : n.clock = 9 := by
      have : (Row224HeightThreeTable.table[16]?.map (·.clock)) = some 9 := by decide +kernel
      simpa [hget] using this
    have hfee : n.fee = 8388844 := by
      have : (Row224HeightThreeTable.table[16]?.map (·.fee)) = some 8388844 := by decide +kernel
      simpa [hget] using this
    refine ⟨n, rfl, hseed, hper, hclk, hfee, ?_, node16_uniq⟩
    intro j
    unfold Node.source cycleC value formC
    rw [hseed, hper]
    dsimp only
    ring

/-- Additional verified point 2-cycles from `n-68e2f3a12b`: `(6994, 20980)`, `(10450, 31348)`,
    and `(33490, 100468)`. -/
theorem extra_spot_cycles_no_nat_rank (W : ℕ → ℕ) {fee : ℕ} (hfee : 1 ≤ fee) :
    ¬(StrictEEvenAt (fun x y => W x < W y) 6994 ∧
      StrictRow224At (fun x y => W x < W y) fee 20980) ∧
    ¬(StrictEEvenAt (fun x y => W x < W y) 10450 ∧
      StrictRow224At (fun x y => W x < W y) fee 31348) ∧
    ¬(StrictEEvenAt (fun x y => W x < W y) 33490 ∧
      StrictRow224At (fun x y => W x < W y) fee 100468) := by
  have helper : ∀ (b c : ℕ), Safe ⟨b, 0⟩ → Safe ⟨c, 0⟩ → Mine menu ⟨c, 0⟩ →
      b % 288 = 82 → 0 < b → 0 < c → c ≤ 3 * b → b ≤ c →
      ¬(StrictEEvenAt (fun x y => W x < W y) b ∧
        StrictRow224At (fun x y => W x < W y) fee c) := by
    intro b c hsb hsc hmc hb288 hbp hcp hcb hbc ⟨hE, h224⟩
    obtain ⟨hc1, hc2, hc3⟩ := safe_at hsc 0
    obtain ⟨hb1, _, hb3⟩ := safe_at hsb 0
    have hc_oth := mine_at hmc 0
    simp only [value, mul_zero, add_zero] at hc1 hc2 hc3 hb1 hb3 hc_oth
    have hCB : W c < W b :=
      hE c hc1 hc2 hc_oth hcp hc3 (hcb.trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2 ^ 34)))
    have hBC : W b < W c :=
      h224 b hb1 hb288 hbp hb3 (hbc.trans (by simpa using Nat.mul_le_mul_right c hfee))
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact helper 6994 20980 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact helper 10450 31348 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact helper 33490 100468 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms cycleC_admissible_for_EEven
#print axioms cycleB_admissible_for_Row224
#print axioms no_wellFounded_common_strict
#print axioms no_nat_rank_common_strict
#print axioms no_nat_rank_1234_3700
#print axioms no_global_common_strict_relation
#print axioms node16_unique_cover
#print axioms extra_spot_cycles_no_nat_rank

end CollatzConjecture.Row314Row224RankCycleObstruction
