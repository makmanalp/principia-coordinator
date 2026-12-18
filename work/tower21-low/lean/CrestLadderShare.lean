import Collatz.Community.Ledger.SparseShareDyadic
import Collatz.Community.Ledger.CrestLadderFamily

/-! # A positive share of the sparse set at every ladder height of the crest family

`CrestLadderFamily` proves that every parent `B` on a row of `table` whose crest arm passes the
ladder test at height `j` meets `9 B - 1` at clock `t + j + 2`.  This file shows that, for every
height `j`, those parents form a positive share of the sparse set `S`
(`sparse Nat.size paperRequests`):

* `height_share j : 2 ^ (j + 60) ≤ X →
    #{c ≤ X | S c} ≤ 18822 * 24 * 2 ^ (j + 46) * #{c ≤ X | S c ∧ InFamAt j c}`;
* `crest_share : 2 ^ 60 ≤ X → #{c ≤ X | S c} ≤ 18822 * 24 * 2 ^ 46 * #{c ≤ X | S c ∧ InFam c}`
  (the case `j = 0`);
* `tail_share J`: the same with `2 ^ (J + 46)` for the parents of ladder height at least `J`;
  their certified meeting clock `t + j + 2` is at least `J + 2` (`tail_meet`), which is not
  shown to be the first meeting clock.

Proof.  Use paper request ray `⟨21735, 13824, 55018, 34992⟩` (source `n = 21735 + 13824 t`,
parent `c = 55018 + 34992 t`) on the cheapest row `(13, 30970, true)`.  The parent is on the
row with ladder height `j` when `3 ^ 13 t + 2507271 = 2 ^ (j + 9) q` with
`q ≡ 3 ^ (j + 1) (mod 4)`, a class of `t` modulo `2 ^ (j + 11)` (`class_exists`); the sources
then satisfy `3 ^ 10 n + 292737 = 2 ^ (j + 18) q`.  So the first `j + 18` parity steps of the
source follow the 2-adic orbit of `-292737 / 3 ^ 10 = -97579 / 19683`, which is the integer
walk `shadow` below (`shadow_walk`).  That orbit enters the cycle of `-17` after 12 steps
(period 11 with 7 odd steps, `3 ^ 7 > 2 ^ 11`), so it never contracts and keeps a reserve of two
bits from step 18 on (`shadow_margin`); hence the source class modulo `2 ^ (j + 20) * 27` has
a non-contracting forced prefix for every `j` (`pre_ok`).
`FullHorizonShare.class_window_lower` (reserve `C = 7`, `r = 11`) counts its live sources
against barrier words, each live source gives a distinct parent in `S` of height `j`, and
`SymmetricShare.sparse_le_tot`, `tot_add_le` finish as in `SparseShareDyadic.dyadic_share`.
The constant is only a lower bound.

`OriginalMeetingClockShares.exact_clock_share` already gives a positive share of `S` at every
exact first-meeting clock `J ≥ 39` (row 6138 transplant, predicate `Optimal J`); this file does
not prove first-meeting clocks.  Its shares are for the crest family `InFam` itself, at each
ladder height, by counting a forced source class directly.

Connection to Collatz: `SparseMeetLocalization` reduces the step on `S` (the remaining content
of noDivergentOrbit and noNontrivialCycle along the one-family route) to the meeting of every
sparse parent `B` with `9B-1`.  `CrestLadderFamily` proves that meeting on the crest family; this
file shows that the family covers a positive lower share of `S`, and that this remains true for
the parents of ladder height at least `J`, for every `J`. -/

namespace CollatzConjecture.CrestLadderShare

open Finset Function FullHorizonOccupancy FullHorizonShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
open CollatzConjecture.AdjacentMergeRow18717 (step_even step_odd)

set_option maxRecDepth 100000

/-! ### The crest family at a fixed ladder height -/

/-- `B` is on a row of `table` and its crest arm passes the ladder test at height `j`. -/
def InFamAt (j B : ℕ) : Prop :=
  ∃ r ∈ CrestLadderFamily.table, ∃ m q, B = r.2.1 + 9 * 2 ^ r.1 * m ∧
    CrestLadderFamily.arm r.1 r.2.1 r.2.2 m + 1 = 2 ^ j * q ∧ q % 4 = 3 ^ (j + 1) % 4

/-- `B` is in the family with ladder height at least `J`. -/
def InFamFrom (J B : ℕ) : Prop :=
  ∃ r ∈ CrestLadderFamily.table, ∃ m j q, J ≤ j ∧ B = r.2.1 + 9 * 2 ^ r.1 * m ∧
    CrestLadderFamily.arm r.1 r.2.1 r.2.2 m + 1 = 2 ^ j * q ∧ q % 4 = 3 ^ (j + 1) % 4

theorem InFamAt.fam {j B : ℕ} (h : InFamAt j B) : CrestLadderFamily.InFam B := by
  obtain ⟨r, hr, m, q, e, a, b⟩ := h
  exact ⟨r, hr, m, j, q, e, a, b⟩

theorem InFamAt.tail {j B : ℕ} (h : InFamAt j B) : InFamFrom j B := by
  obtain ⟨r, hr, m, q, e, a, b⟩ := h
  exact ⟨r, hr, m, j, q, le_rfl, e, a, b⟩

/-- Parents of height at least `J` meet `9 B - 1` at the certified clock `t + j + 2 ≥ J + 2`
(not shown to be the first meeting clock). -/
theorem tail_meet {J B : ℕ} (h : InFamFrom J B) :
    ∃ n, J + 2 ≤ n ∧ shortcutStep^[n] B = shortcutStep^[n] (9 * B - 1) := by
  obtain ⟨⟨t, B0, o⟩, hr, m, j, q, hJ, rfl, ha, hq⟩ := h
  exact ⟨t + j + 2, by omega, CrestLadderFamily.fam_meet_clock hr ha hq⟩

/-- Sparse parents up to `X` in the crest family. -/
noncomputable def famUpTo (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧
    CrestLadderFamily.InFam c)

/-- Sparse parents up to `X` in the crest family at ladder height `j`. -/
noncomputable def heightUpTo (j X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧ InFamAt j c)

/-- Sparse parents up to `X` in the crest family at ladder height at least `J`. -/
noncomputable def tailUpTo (J X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧
    InFamFrom J c)

theorem mem_famUpTo {X c : ℕ} : c ∈ famUpTo X ↔
    c ∈ Finset.Icc 1 X ∧ (sparse Nat.size paperRequests c = true ∧ CrestLadderFamily.InFam c) := by
  classical
  unfold famUpTo
  exact Finset.mem_filter

theorem mem_heightUpTo {j X c : ℕ} : c ∈ heightUpTo j X ↔
    c ∈ Finset.Icc 1 X ∧ (sparse Nat.size paperRequests c = true ∧ InFamAt j c) := by
  classical
  unfold heightUpTo
  exact Finset.mem_filter

theorem mem_tailUpTo {J X c : ℕ} : c ∈ tailUpTo J X ↔
    c ∈ Finset.Icc 1 X ∧ (sparse Nat.size paperRequests c = true ∧ InFamFrom J c) := by
  classical
  unfold tailUpTo
  exact Finset.mem_filter

/-! ### The 2-adic walk of `-292737 / 3 ^ 10` -/

/-- The slope is `3` to the number of odd steps (`CrestLadderFamily.oc`). -/
theorem slope_oc (n x : ℕ) : shortcutSlope n x = 3 ^ CrestLadderFamily.oc n x := by
  have a := shortcutIterate_add_pow n x 1
  have b := CrestLadderFamily.terras n x 1
  simp only [mul_one] at a b
  omega

theorem oc_le_succ : ∀ n x : ℕ, CrestLadderFamily.oc n x ≤ CrestLadderFamily.oc (n + 1) x
  | 0, x => by simp [CrestLadderFamily.oc]
  | n + 1, x => by
    have := oc_le_succ n (shortcutStep x)
    simp only [CrestLadderFamily.oc] at this ⊢
    omega

theorem slope_mono (x : ℕ) {a b : ℕ} (h : a ≤ b) : shortcutSlope a x ≤ shortcutSlope b x := by
  rw [slope_oc, slope_oc]
  exact Nat.pow_le_pow_right (by norm_num)
    (monotone_nat_of_le_succ (fun n => oc_le_succ n x) h)

/-- If `x ≡ -p / 3 ^ 10` (2-adically), then `T x ≡ -(shadow p) / 3 ^ 10`. -/
def shadow (p : ℕ) : ℕ := if p % 2 = 0 then p / 2 else (3 * p - 59049) / 2

/-- Odd steps along the walk `shadow`. -/
def ocW : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, p => p % 2 + ocW i (shadow p)

/-- The walk from `292737`: twelve steps, then the cycle of `17 * 3 ^ 10` (the cycle of `-17`). -/
def shadowOrbit : List ℕ := [292737, 409581, 584847, 847746, 423873, 606285, 879903, 1290330, 645165,
  938223, 1377810, 688905, 1003833, 1476225, 2184813, 3247695, 4842018, 2421009, 3601989,
  5373459, 8030664, 4015332, 2007666]

def shadowCycle : List ℕ := [1003833, 1476225, 2184813, 3247695, 4842018, 2421009, 3601989, 5373459,
  8030664, 4015332, 2007666]

theorem shadow_orbit_ok : ∀ p ∈ shadowOrbit, shadow p ∈ shadowOrbit ∧ 59049 ≤ 3 * p := by decide +kernel

theorem shadow_cycle_ok : ∀ p ∈ shadowCycle, shadow p ∈ shadowCycle ∧ ocW 11 p = 7 := by decide +kernel

/-- **Walk.**  `3 ^ 10 x + p = 2 ^ (i + K) w` forces the first `i` parities of `x`. -/
theorem shadow_walk : ∀ i K x p w, p ∈ shadowOrbit → 59049 * x + p = 2 ^ (i + K) * w →
    CrestLadderFamily.oc i x = ocW i p
  | 0, _, _, _, _, _, _ => by simp [CrestLadderFamily.oc, ocW]
  | i + 1, K, x, p, w, hp, h => by
    obtain ⟨hS, h3⟩ := shadow_orbit_ok p hp
    have e : 2 ^ (i + 1 + K) * w = 2 * (2 ^ (i + K) * w) := by
      rw [show i + 1 + K = (i + K) + 1 by omega, pow_succ]; ring
    have e3 : 2 ^ (i + K) * (3 * w) = 3 * (2 ^ (i + K) * w) := by ring
    rw [e] at h
    simp only [CrestLadderFamily.oc, ocW]
    obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' x
    · have hp2 : p % 2 = 0 := by omega
      have hSp : shadow p = p / 2 := by simp [shadow, hp2]
      have h' : 59049 * a + shadow p = 2 ^ (i + K) * w := by rw [hSp]; omega
      rw [step_even, shadow_walk i K a (shadow p) w hS h', hp2]
      omega
    · have hp2 : p % 2 = 1 := by omega
      have hSp : shadow p = (3 * p - 59049) / 2 := by simp [shadow, hp2]
      have h' : 59049 * (3 * a + 2) + shadow p = 2 ^ (i + K) * (3 * w) := by
        rw [hSp, e3]; omega
      rw [step_odd, shadow_walk i K (3 * a + 2) (shadow p) (3 * w) hS h', hp2]
      omega

theorem ocW_add : ∀ a b p, ocW (a + b) p = ocW a p + ocW b (shadow^[a] p)
  | 0, b, p => by simp [ocW]
  | a + 1, b, p => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [ocW, iterate_succ_apply]
    rw [ocW_add a b (shadow p)]
    omega

theorem shadow_iter_cycle : ∀ b, shadow^[b] 1003833 ∈ shadowCycle
  | 0 => by decide +kernel
  | b + 1 => by
    rw [iterate_succ_apply']
    exact (shadow_cycle_ok _ (shadow_iter_cycle b)).1

theorem shadow_period {i : ℕ} (hi : 12 ≤ i) : ocW (i + 11) 292737 = ocW i 292737 + 7 := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 12 := ⟨i - 12, by omega⟩
  rw [ocW_add (k + 12) 11, iterate_add_apply,
    show shadow^[12] 292737 = 1003833 by decide +kernel, (shadow_cycle_ok _ (shadow_iter_cycle k)).2]

theorem shadow_margin_base : ∀ i < 29, 2 ^ i ≤ 3 ^ ocW i 292737 ∧
    (18 ≤ i → 2 ^ (i + 2) ≤ 3 ^ ocW i 292737) := by decide +kernel

/-- **Margin.**  The walk never contracts, and keeps two spare bits from step 18 on. -/
theorem shadow_margin (i : ℕ) : 2 ^ i ≤ 3 ^ ocW i 292737 ∧
    (18 ≤ i → 2 ^ (i + 2) ≤ 3 ^ ocW i 292737) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases small : i < 29
    · exact shadow_margin_base i small
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 11 := ⟨i - 11, by omega⟩
      obtain ⟨h1, h2⟩ := ih k (by omega)
      have h2' := h2 (by omega)
      rw [shadow_period (i := k) (by omega), pow_add 3]
      constructor
      · rw [pow_add 2 k 11]
        exact Nat.mul_le_mul h1 (by norm_num)
      · intro _
        rw [show k + 11 + 2 = (k + 2) + 11 by omega, pow_add 2 (k + 2) 11]
        exact Nat.mul_le_mul h2' (by norm_num)

/-- **Forced prefix.**  A source with `3 ^ 10 N + 292737 = 2 ^ (j + 18) q` never contracts in its
first `j + 20` steps. -/
theorem pre_ok {j N q : ℕ} (h : 59049 * N + 292737 = 2 ^ (j + 18) * q) :
    ∀ i, i ≤ j + 20 → 2 ^ i ≤ shortcutSlope i N := by
  intro i hi
  have mem : 292737 ∈ shadowOrbit := by decide +kernel
  by_cases hij : i ≤ j + 18
  · obtain ⟨K, hK⟩ : ∃ K, j + 18 = i + K := ⟨j + 18 - i, by omega⟩
    rw [hK] at h
    rw [slope_oc, shadow_walk i K N 292737 q mem h]
    exact (shadow_margin i).1
  · have hw := shadow_walk (j + 18) 0 N 292737 q mem (by simpa using h)
    have m2 := (shadow_margin (j + 18)).2 (by omega)
    calc 2 ^ i ≤ 2 ^ (j + 18 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 3 ^ ocW (j + 18) 292737 := m2
      _ = shortcutSlope (j + 18) N := by rw [slope_oc, hw]
      _ ≤ shortcutSlope i N := slope_mono N (by omega)

/-! ### The class of height `j` on ray 4 -/

/-- Request ray 4 of the paper table (chunk 0 of its encoding). -/
def ray4 : RequestRay := ⟨21735, 13824, 55018, 34992⟩

theorem ray4_mem : ray4 ∈ paperRequests :=
  SteepRowPaper.mem_paper_of_chunk (i := 0) (by decide +kernel) (by decide +kernel)

/-- The parents of ray 4 on the ladder class of height `j`. -/
theorem class_exists (j : ℕ) : ∃ t m0 q, t < 2 ^ (j + 11) ∧ 512 * m0 = 243 * t + 167 ∧
    2757 + 6561 * m0 = 2 ^ j * q ∧ q % 4 = 3 ^ (j + 1) % 4 := by
  have hc : 3 ^ (j + 1) % 4 = 1 ∨ 3 ^ (j + 1) % 4 = 3 := by
    have : 3 ^ (j + 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨1, rfl⟩)
    omega
  obtain ⟨r, hr, u, hu⟩ := dvd_solve 1594323 (2507271 + 2 ^ (j + 9) * (4 - 3 ^ (j + 1) % 4))
    (j + 11) ⟨797161, rfl⟩
  have e11 : 2 ^ (j + 11) = 2048 * 2 ^ j := by rw [pow_add]; ring
  have e9 : 2 ^ (j + 9) = 512 * 2 ^ j := by rw [pow_add]; ring
  rw [e11] at hr hu ⊢
  rw [e9] at hu
  have hP : 0 < 2 ^ j := by positivity
  generalize 2 ^ j = P at hr hu hP ⊢
  rcases u with _ | u
  · omega
  have ex : 2048 * P * (u + 1) = 2048 * (P * u) + 2048 * P := by ring
  rw [ex] at hu
  rcases hc with hc | hc
  · rw [hc] at hu ⊢
    rw [show (4 : ℕ) - 1 = 3 by norm_num] at hu
    have e2 : P * (4 * u + 1) = 4 * (P * u) + P := by ring
    refine ⟨r, (243 * r + 167) / 512, 4 * u + 1, hr, ?_, ?_, ?_⟩
    · omega
    · rw [e2]; omega
    · omega
  · rw [hc] at hu ⊢
    rw [show (4 : ℕ) - 3 = 1 by norm_num] at hu
    have e2 : P * (4 * u + 3) = 4 * (P * u) + 3 * P := by ring
    refine ⟨r, (243 * r + 167) / 512, 4 * u + 3, hr, ?_, ?_, ?_⟩
    · omega
    · rw [e2]; omega
    · omega

theorem source_eq {j t m0 q : ℕ} (h512 : 512 * m0 = 243 * t + 167)
    (hq : 2757 + 6561 * m0 = 2 ^ j * q) :
    59049 * (21735 + 13824 * t) + 292737 = 2 ^ (j + 18) * q := by
  have e : 2 ^ (j + 18) * q = 262144 * (2 ^ j * q) := by rw [pow_add]; ring
  rw [e, ← hq]
  omega

theorem arm_row (m : ℕ) : CrestLadderFamily.arm 13 30970 true m = 2756 + 6561 * m := by
  have e1 : shortcutStep^[13] (9 * 30970 - 1) = 2756 := by decide +kernel
  have e2 : CrestLadderFamily.oc 13 (9 * 30970 - 1) = 4 := by decide +kernel
  rw [CrestLadderFamily.arm, e1, e2]
  ring

theorem row_mem : ((13 : ℕ), (30970 : ℕ), true) ∈ CrestLadderFamily.table := by decide +kernel

/-- A parent of the class has ladder height `j`. -/
theorem parent_height {j t m0 q : ℕ} (h512 : 512 * m0 = 243 * t + 167)
    (hq : 2757 + 6561 * m0 = 2 ^ j * q) (hq4 : q % 4 = 3 ^ (j + 1) % 4) (s : ℕ) :
    InFamAt j (55018 + 34992 * (t + 2048 * (2 ^ j * s))) := by
  refine ⟨(13, 30970, true), row_mem, m0 + 972 * (2 ^ j * s), q + 6377292 * s, ?_, ?_, ?_⟩
  · show 55018 + 34992 * (t + 2048 * (2 ^ j * s)) = 30970 + 9 * 2 ^ 13 * (m0 + 972 * (2 ^ j * s))
    rw [show (9 : ℕ) * 2 ^ 13 = 73728 by norm_num]
    generalize 2 ^ j * s = A
    omega
  · show CrestLadderFamily.arm 13 30970 true (m0 + 972 * (2 ^ j * s)) + 1 = 2 ^ j * (q + 6377292 * s)
    rw [arm_row, show 2 ^ j * (q + 6377292 * s) = 2 ^ j * q + 6377292 * (2 ^ j * s) by ring, ← hq]
    generalize 2 ^ j * s = A
    omega
  · generalize 3 ^ (j + 1) % 4 = c at hq4 ⊢
    omega

/-- A live source of the class puts its parent in the sparse set. -/
theorem parent_sparse {t : ℕ} (live : Live (21735 + 13824 * t)) :
    sparse Nat.size paperRequests (55018 + 34992 * t) = true := by
  have par : parent ray4 t = 55018 + 34992 * t := rfl
  have src : source ray4 t = 21735 + 13824 * t := rfl
  rw [← par]
  apply sparse_of_request ray4_mem (by decide : 0 < ray4.parentStride)
  · rw [par]; omega
  · rw [src]; exact SymmetricShare.live_no_drops live

/-! ### Counting -/

/-- Live sources of the class of height `j` in the window at level `m + 12`. -/
noncomputable def ladderWin (N j m : ℕ) : Finset ℕ := by
  classical
  exact (Ico (N + 2 ^ (j + 20) * (27 * 2 ^ (m + 11 + 1)))
      (N + 2 ^ (j + 20) * (27 * (2 * 2 ^ (m + 11 + 1))))).filter
    (fun n => Nat.ModEq (2 ^ (j + 20) * 27) n N ∧ Live n)

theorem ladderWin_lower {j m t q : ℕ} (ht : t < 2 ^ (j + 11))
    (h : 59049 * (21735 + 13824 * t) + 292737 = 2 ^ (j + 18) * q) :
    tot dyadicBarrier m ≤ 4 * (ladderWin (21735 + 13824 * t) j m).card := by
  classical
  have hC : 21735 + 13824 * t + 2 * (2 ^ (j + 20) * 27) ≤ 2 ^ (j + 20 + 7) := by
    have e1 : 2 ^ (j + 11) = 2048 * 2 ^ j := by rw [pow_add]; ring
    have e2 : 2 ^ (j + 20) = 1048576 * 2 ^ j := by rw [pow_add]; ring
    have e3 : 2 ^ (j + 20 + 7) = 134217728 * 2 ^ j := by
      rw [show j + 20 + 7 = j + 27 by omega, pow_add]; ring
    have hP : 0 < 2 ^ j := by positivity
    rw [e1] at ht
    rw [e2, e3]
    omega
  exact class_window_lower (21735 + 13824 * t) (j + 20) 27 7 11 m ⟨13, rfl⟩ (pre_ok h) hC
    (by decide)

theorem ladderWin_shape {j m t n : ℕ} (mem : n ∈ ladderWin (21735 + 13824 * t) j m) :
    ∃ s, n = 21735 + 13824 * (t + 2048 * (2 ^ j * s)) ∧ s < 8192 * 2 ^ m ∧
      Live n := by
  classical
  unfold ladderWin at mem
  obtain ⟨hI, hmod, live⟩ := Finset.mem_filter.mp mem
  obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hI
  have hle : 21735 + 13824 * t ≤ n := le_trans (Nat.le_add_right _ _) lo
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
  refine ⟨s, ?_, ?_, live⟩
  · have e : 2 ^ (j + 20) * 27 * s = 13824 * (2048 * (2 ^ j * s)) := by rw [pow_add]; ring
    rw [e] at hs
    generalize 2 ^ j * s = A at hs ⊢
    omega
  · have hq : 0 < 2 ^ (j + 20) * 27 := by positivity
    have lt : 2 ^ (j + 20) * 27 * s < 2 ^ (j + 20) * 27 * (2 * 2 ^ (m + 11 + 1)) := by
      have e : 2 ^ (j + 20) * (27 * (2 * 2 ^ (m + 11 + 1))) =
          2 ^ (j + 20) * 27 * (2 * 2 ^ (m + 11 + 1)) := by ring
      rw [e] at hi
      omega
    have := Nat.lt_of_mul_lt_mul_left lt
    have e2 : 2 * 2 ^ (m + 11 + 1) = 8192 * 2 ^ m := by
      rw [show m + 11 + 1 = m + 12 by omega, pow_add]; ring
    omega

theorem count_window {j m X t m0 q : ℕ} (ht : t < 2 ^ (j + 11))
    (h512 : 512 * m0 = 243 * t + 167) (hq : 2757 + 6561 * m0 = 2 ^ j * q)
    (hq4 : q % 4 = 3 ^ (j + 1) % 4) (bound : 2 ^ (j + m + 41) ≤ X) :
    tot dyadicBarrier m ≤ 4 * (heightUpTo j X).card := by
  classical
  apply (ladderWin_lower (m := m) ht (source_eq h512 hq)).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun n => 55018 + 34992 * ((n - 21735) / 13824))
  · intro n mem
    obtain ⟨s, hn, hs, live⟩ := ladderWin_shape mem
    have hf : 55018 + 34992 * ((n - 21735) / 13824) =
        55018 + 34992 * (t + 2048 * (2 ^ j * s)) := by
      rw [hn]
      generalize 2 ^ j * s = A
      omega
    change 55018 + 34992 * ((n - 21735) / 13824) ∈ heightUpTo j X
    rw [hf, mem_heightUpTo]
    rw [hn] at live
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, parent_sparse live, parent_height h512 hq hq4 s⟩
    have hP : 0 < 2 ^ j := by positivity
    have hQ : 0 < 2 ^ m := by positivity
    have e1 : 2 ^ (j + 11) = 2048 * 2 ^ j := by rw [pow_add]; ring
    have eX : 2 ^ (j + m + 41) = 2199023255552 * (2 ^ j * 2 ^ m) := by
      rw [pow_add, pow_add]; ring
    have hA : 2 ^ j * s < 8192 * (2 ^ j * 2 ^ m) := by
      have := Nat.mul_lt_mul_of_pos_left hs hP
      rw [show 2 ^ j * (8192 * 2 ^ m) = 8192 * (2 ^ j * 2 ^ m) by ring] at this
      exact this
    have hPQ : 2 ^ j ≤ 2 ^ j * 2 ^ m := Nat.le_mul_of_pos_right _ hQ
    rw [e1] at ht
    rw [eX] at bound
    generalize 2 ^ j * s = A at hA ⊢
    generalize 2 ^ j * 2 ^ m = B at hA hPQ bound
    generalize 2 ^ j = P at hP ht hPQ
    omega
  · intro a ha b hb eq
    obtain ⟨sa, ea, -, -⟩ := ladderWin_shape ha
    obtain ⟨sb, eb, -, -⟩ := ladderWin_shape hb
    change 55018 + 34992 * ((a - 21735) / 13824) = 55018 + 34992 * ((b - 21735) / 13824) at eq
    generalize 2 ^ j * sa = A at ea
    generalize 2 ^ j * sb = B at eb
    omega

/-- **Share at height `j`.**  For `X ≥ 2 ^ (j + 60)`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ (j + 46)` is in the crest family with ladder height exactly `j`. -/
theorem height_share (j X : ℕ) (large : 2 ^ (j + 60) ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822 * 24 * 2 ^ (j + 46) * (heightUpTo j X).card := by
  classical
  obtain ⟨t, m0, q, ht, h512, hq, hq4⟩ := class_exists j
  have nx : X ≠ 0 := by
    have : 0 < 2 ^ (j + 60) := by positivity
    omega
  have lx : j + 60 ≤ X.log2 := (Nat.le_log2 nx).mpr large
  let m := X.log2 - (j + 41)
  have em : j + m + 41 = X.log2 := by dsimp only [m]; omega
  have bound : 2 ^ (j + m + 41) ≤ X := em ▸ Nat.log2_self_le nx
  have w := count_window ht h512 hq hq4 bound
  have big : 51208120046 ≤ X :=
    (by decide +kernel : 51208120046 ≤ 2 ^ 60).trans
      ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans large)
  have allS := SymmetricShare.sparse_le_tot X big
  have growth := tot_add_le dyadicBarrier m (j + 46)
  rw [show m + (j + 46) = X.log2 + 5 by omega] at growth
  calc
    _ ≤ 18822 * (6 * (2 ^ (j + 46) * (4 * (heightUpTo j X).card))) :=
      allS.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (growth.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring

/-- **Positive share of `S` in the crest family.**  For `X ≥ 2 ^ 60`, at least one sparse parent
up to `X` in `18822 * 24 * 2 ^ 46` lies in the variable-clock meeting family `InFam`. -/
theorem crest_share (X : ℕ) (large : 2 ^ 60 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822 * 24 * 2 ^ 46 * (famUpTo X).card := by
  have h := height_share 0 X (by simpa using large)
  rw [Nat.zero_add] at h
  refine h.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro c hc
  obtain ⟨a, b, f⟩ := mem_heightUpTo.mp hc
  exact mem_famUpTo.mpr ⟨a, b, f.fam⟩

/-- **Every ladder height.**  For every `J` and `X ≥ 2 ^ (J + 60)`, at least one sparse parent up
to `X` in `18822 * 24 * 2 ^ (J + 46)` is in the crest family with ladder height at least `J`
(certified meeting clock `t + j + 2 ≥ J + 2`, `tail_meet`). -/
theorem tail_share (J X : ℕ) (large : 2 ^ (J + 60) ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤ 18822 * 24 * 2 ^ (J + 46) * (tailUpTo J X).card := by
  refine (height_share J X large).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro c hc
  obtain ⟨a, b, f⟩ := mem_heightUpTo.mp hc
  exact mem_tailUpTo.mpr ⟨a, b, f.tail⟩

#print axioms pre_ok
#print axioms height_share
#print axioms crest_share
#print axioms tail_share
#print axioms tail_meet

end CollatzConjecture.CrestLadderShare
