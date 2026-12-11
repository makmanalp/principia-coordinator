import Collatz.Community.Ledger.SymmetricShare
import Collatz.Community.Ledger.SteepRowPaper
import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Ledger.MixedResiduesMore

/-! # A share of the sparse set from a dyadic class with both forward tests

Row 248 of the paper request table, `⟨273951, 165888, 15584842, 9437184⟩`, on the class
`t = 1302 + 2 ^ 14 * s`: the source is `216260127 + 2 ^ 25 * 81 * s`, its first 25 parity steps
never contract, and the parent `B = 12302798410 + 2 ^ 34 * 9 * s` satisfies
`T^[34] B = T^[34] (9 B - 1) = 42286 + 3 ^ 12 * s` (`merge248`).  Since `196609 * 3 ^ 10 < 2 ^ 34`,
both forward tests of `TriplingExactWordDecision.improved` hold (`low_check`, `up_check`), hence
`test4 (B / 144) = true` (`accepted248`).  `FullHorizonShare.class_window_lower` counts the live
sources of the class and `SymmetricShare.sparse_le_tot` all sparse parents:

`dyadic_share : 2 ^ 53 ≤ X → #{c ≤ X | S c} ≤ 18822 * 24 * 2 ^ 58 * #{c ≤ X | S c ∧ test4 (c / 144) = true}`.

Request 0 is not used; the class is dyadic in the parent (modulus `2 ^ 34 * 9`).  This is a
bounded-clock certificate on one congruence class and a lower bound only.  Findings n-d20b10b908.
Counting lemmas: `FullHorizonClassShare`, `SymmetricShare`; pattern of `MixedWordSourceShare`. -/

namespace CollatzConjecture.SparseShareDyadic

open Finset Function FullHorizonOccupancy FullHorizonShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- Row 248 of the paper request table. -/
def ray248 : RequestRay := ⟨273951, 165888, 15584842, 9437184⟩

/-- Sources of row 248 on the dyadic class `t = 1302 + 2 ^ 14 * s`. -/
def src248 (s : ℕ) : ℕ := 216260127 + 2717908992 * s

/-- Parents of row 248 on the same class. -/
def par248 (s : ℕ) : ℕ := 12302798410 + 154618822656 * s

theorem ray248_mem : ray248 ∈ paperRequests :=
  SteepRowPaper.mem_paper_of_chunk (i := 3) (by decide +kernel)
    (List.mem_of_getElem? (show (decodeChunk (chunks[3]!))[54]? = some ray248 by decide +kernel))

theorem forced248 : ∀ i, i ≤ 25 → 2 ^ i ≤ shortcutSlope i 216260127 := by
  have all : ∀ i : Fin 26, 2 ^ (i : ℕ) ≤ shortcutSlope (i : ℕ) 216260127 := by decide +kernel
  intro i hi
  exact all ⟨i, by omega⟩

/-- The orbit of the parent after 34 steps. -/
theorem low_run (s : ℕ) : shortcutStep^[34] (par248 s) = 42286 + 531441 * s := by
  have e : par248 s = 12302798410 + 2 ^ 34 * (9 * s) := by unfold par248; ring
  have a : shortcutStep^[34] 12302798410 = 42286 := by decide +kernel
  have b : shortcutSlope 34 12302798410 = 59049 := by decide +kernel
  rw [e, shortcutIterate_add_pow, a, b]
  ring

/-- The orbit of `9 B - 1` after 34 steps: it has merged with the orbit of `B`. -/
theorem up_run (s : ℕ) : shortcutStep^[34] (9 * par248 s - 1) = 42286 + 531441 * s := by
  have e : 9 * par248 s - 1 = 110725185689 + 1391569403904 * s := by unfold par248; omega
  have e' : 110725185689 + 1391569403904 * s = 110725185689 + 2 ^ 34 * (81 * s) := by ring
  have a : shortcutStep^[34] 110725185689 = 42286 := by decide +kernel
  have b : shortcutSlope 34 110725185689 = 6561 := by decide +kernel
  rw [e, e', shortcutIterate_add_pow, a, b]
  ring

theorem merge248 (s : ℕ) :
    shortcutStep^[34] (par248 s) = shortcutStep^[34] (9 * par248 s - 1) := by
  rw [low_run, up_run]

theorem clock248 (s : ℕ) : 34 ≤ (par248 s).log2 + 1 := by
  have p : (2 : ℕ) ^ 33 = 8589934592 := by norm_num
  have h : 2 ^ 33 ≤ par248 s := by rw [p]; unfold par248; omega
  have nz : par248 s ≠ 0 := by unfold par248; omega
  have := (Nat.le_log2 nz).2 h
  omega

theorem low_check (s : ℕ) :
    ResistantTwoBlockNative.forwardCheck (par248 s) (par248 s) = true := by
  apply (ResistantTwoBlockNative.forwardCheck_true _ _).mpr
  refine ⟨34, clock248 s, ?_, ?_⟩
  · rw [low_run]; omega
  · rw [low_run]; unfold par248; omega

theorem up_check (s : ℕ) :
    ResistantTwoBlockNative.forwardCheck (par248 s) (9 * par248 s - 1) = true := by
  apply (ResistantTwoBlockNative.forwardCheck_true _ _).mpr
  refine ⟨34, clock248 s, ?_, ?_⟩
  · rw [up_run]; omega
  · rw [up_run]; unfold par248; omega

/-- Both forward tests hold on the class, so `test4` accepts every member. -/
theorem accepted248 (s : ℕ) : TriplingFullHorizonResidual.test4 (par248 s / 144) = true := by
  have hk : par248 s / 144 = 85436100 + 1073741824 * s := by unfold par248; omega
  have hB : 10 + 144 * (85436100 + 1073741824 * s) = par248 s := by unfold par248; omega
  have fl := low_check s
  have fu := up_check s
  rw [hk]
  unfold TriplingFullHorizonResidual.test4 TriplingSymmetricResidual.test
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
  simp only [hB, fl, fu, Bool.true_or, Bool.and_self]

/-- A live source of the class puts its parent in the sparse set. -/
theorem sparse248 {s : ℕ} (live : Live (src248 s)) :
    sparse Nat.size paperRequests (par248 s) = true := by
  have par : parent ray248 (1302 + 16384 * s) = par248 s := by
    change 15584842 + 9437184 * (1302 + 16384 * s) = 12302798410 + 154618822656 * s
    omega
  have src : source ray248 (1302 + 16384 * s) = src248 s := by
    change 273951 + 165888 * (1302 + 16384 * s) = 216260127 + 2717908992 * s
    omega
  rw [← par]
  apply sparse_of_request ray248_mem (by decide : 0 < ray248.parentStride)
  · rw [par]; unfold par248; omega
  · rw [src]; exact SymmetricShare.live_no_drops live

/-- Sparse parents up to `X` that `test4` accepts. -/
abbrev acceptedUpTo (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧
    TriplingFullHorizonResidual.test4 (c / 144) = true)

private noncomputable def window248 (m : ℕ) : Finset ℕ := by
  classical
  exact (Ico (216260127 + 2 ^ 25 * (81 * 2 ^ (m + 13 + 1)))
             (216260127 + 2 ^ 25 * (81 * (2 * 2 ^ (m + 13 + 1))))).filter
    (fun n => Nat.ModEq (2 ^ 25 * 81) n 216260127 ∧ Live n)

private theorem window_lower (m : ℕ) : tot dyadicBarrier m ≤ 4 * (window248 m).card := by
  classical
  exact class_window_lower 216260127 25 81 8 13 m ⟨40, by decide⟩ forced248
    (by decide +kernel) (by decide +kernel)

private theorem source_shape {m n : ℕ} (mem : n ∈ window248 m) :
    n = src248 (n / 2717908992) := by
  classical
  have res := (mem_filter.mp mem).2.1
  change n % 2717908992 = 216260127 % 2717908992 at res
  calc
    n = n % 2717908992 + 2717908992 * (n / 2717908992) := (Nat.mod_add_div ..).symm
    _ = src248 (n / 2717908992) := by rw [res]; rfl

private theorem count_window {m X : ℕ} (bound : 2 ^ (m + 53) ≤ X) :
    tot dyadicBarrier m ≤ 4 * (acceptedUpTo X).card := by
  classical
  apply (window_lower m).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun n => par248 (n / 2717908992))
  · intro n mem
    let s := n / 2717908992
    have shape : n = src248 s := source_shape mem
    obtain ⟨interval, _, live⟩ := mem_filter.mp mem
    have high := (mem_Ico.mp interval).2
    have limit : par248 s ≤ X := by
      have exp : (2 : ℕ) ^ (m + 13 + 1) = 2 ^ m * 16384 := by
        rw [show m + 13 + 1 = m + 14 by omega, pow_add]; rfl
      have cap : (2 : ℕ) ^ (m + 53) = 2 ^ m * 9007199254740992 := by rw [pow_add]; rfl
      rw [exp] at high
      norm_num at high
      rw [cap] at bound
      unfold src248 at shape
      unfold par248
      omega
    rw [shape] at live
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, limit⟩, sparse248 live, accepted248 s⟩
    change 1 ≤ par248 s
    unfold par248
    omega
  · intro a ha b hb eq
    have ea := source_shape ha
    have eb := source_shape hb
    change par248 (a / 2717908992) = par248 (b / 2717908992) at eq
    unfold par248 at eq
    unfold src248 at ea eb
    omega

/-- Share of the sparse set accepted by `test4`, from one dyadic class of row 248 on which
both forward tests hold. -/
theorem dyadic_share (X : ℕ) (large : 2 ^ 53 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822 * 24 * 2 ^ 58 * (acceptedUpTo X).card := by
  classical
  have nx : X ≠ 0 := by omega
  have lx : 53 ≤ X.log2 := (Nat.le_log2 nx).mpr large
  let m := X.log2 - 53
  have em : m + 53 = X.log2 := by dsimp only [m]; omega
  have bound : 2 ^ (m + 53) ≤ X := em ▸ Nat.log2_self_le nx
  have w := count_window bound
  have allS := SymmetricShare.sparse_le_tot X
    ((by decide +kernel : 51208120046 ≤ 2 ^ 53).trans large)
  have growth := tot_add_le dyadicBarrier m 58
  rw [show m + 58 = X.log2 + 5 by omega] at growth
  calc
    _ ≤ 18822 * (6 * (2 ^ 58 * (4 * (acceptedUpTo X).card))) :=
      allS.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (growth.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring

#print axioms ray248_mem
#print axioms merge248
#print axioms accepted248
#print axioms dyadic_share

end CollatzConjecture.SparseShareDyadic
