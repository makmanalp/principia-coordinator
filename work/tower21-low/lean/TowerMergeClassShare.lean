import Collatz.Community.Ledger.SymmetricShare
import Collatz.Community.Ledger.SteepRowPaper
import Collatz.Community.Ledger.TowerMergeClassesLow

/-! # A positive share of the sparse set on each landed tower-merge class (cells 9, 10, 15)

Pandoro161 (backlog #330), from the drafts D1–D4 of Dingus135 (note n-1f519c47a9).

`class_share` is the reusable core: it abstracts the counting argument that
`CrestLadderShare.count_window` / `height_share` carry out for one ray.  Take a paper request ray
`r` (sources `source r t`, parents `parent r t`), a subclass `t = t0 + M q` of its cofactors whose
source class is `source r t0 mod 2 ^ a * v` (`v` odd), with a non-contracting forced prefix of
length `a` (`hpre`) and a terminal reserve `C`, `e` (`hC`, `he`).  Then
`FullHorizonShare.class_window_lower` counts live sources of the class against barrier words,
each live source puts its parent in the sparse set `S` (`sparse_of_request`,
`SymmetricShare.live_no_drops`), different sources give different parents, and
`SymmetricShare.sparse_le_tot` with `tot_add_le` gives, for `X ≥ 2 ^ (a + e + ρ + 36)`,

  `#{c ≤ X : S c} ≤ 18822 * 24 * 2 ^ (a + e + ρ + 7) * #{c ≤ X : S c ∧ Fam c}`

for any predicate `Fam` that holds on every parent of the subclass.

Instances (`share_9`, `share_10`, `share_15`) on the three classes of `TowerMergeClassesLow`
(`InClass h m s R`: `c = 10 + 144 k`, `243 k + 17 = 2 ^ h w`, `3 ^ m w ≡ R mod 2 ^ s`), through the
paper rays 12177, 3264 and 13203 (chunks 190, 50, 206 of the encoding; decoded with our
`work/audit-R3/decode.py`, constants in `work/tower21-low/lean/`):

| cell | ray | t0 | M | a | C | e | ρ | share exponent |
|---|---|---|---|---|---|---|---|---|
| 9 | 12177 | 118861 | 2^23 | 34 | 9 | 15 | 7 | 63 |
| 10 | 3264 | 6842394 | 2^26 | 37 | 9 | 15 | 16 | 75 |
| 15 | 13203 | 13419252250882550 | 2^54 | 65 | 10 | 17 | 10 | 99 |

On every member of these classes the two arms merge (`merge_9`, `merge_10`, `merge_15`, restated
as `class_merge_*`).  So each landed merge class carries a positive lower share of `S`.  The
constants are only lower bounds; the share exponent is our own bookkeeping (Dingus135's paper
exponent for cell 9 was 66).  These are shares of single residue classes: `StepOnS` is not
reduced.

Connection to Collatz: `SparseMeetLocalization` reduces the step on `S` (the remaining content of
noDivergentOrbit and noNontrivialCycle along the one-family route) to the meeting of every sparse
parent `B` with `9B - 1`.  `TowerMergeClassesLow` proves that meeting on explicit classes of cells
9, 10, 15; this file proves those classes contain a positive lower share of `S`.

The last section adds the merge identities `tower_merge_h` (`T^(h+4+s) B = T^(h+4+s) (9B - 1)`)
on the shortest certified classes of cells 7, 8, 11, 12, 13, 14, 16, 17, 18 (Dingus135, D5). -/

namespace CollatzConjecture.TowerMergeClassShare

open Finset Function
open CollatzConjecture.FullHorizonOccupancy CollatzConjecture.FullHorizonShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport

set_option maxRecDepth 100000

/-- Sparse parents up to `X` satisfying `Fam`. -/
noncomputable def classUpTo (Fam : ℕ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun c => sparse Nat.size paperRequests c = true ∧ Fam c)

theorem mem_classUpTo {Fam : ℕ → Prop} {X c : ℕ} : c ∈ classUpTo Fam X ↔
    c ∈ Finset.Icc 1 X ∧ (sparse Nat.size paperRequests c = true ∧ Fam c) := by
  classical
  unfold classUpTo
  exact Finset.mem_filter

/-- A member of the source class `source r t0 mod 2 ^ a * v` above `source r t0` is a source of
the cofactor subclass `t0 + M s`. -/
theorem class_shape {r : RequestRay} {t0 M a v n : ℕ} (hv : 0 < v)
    (hmod : r.sourceStride * M = 2 ^ a * v) (hle : source r t0 ≤ n)
    (hc : Nat.ModEq (2 ^ a * v) n (source r t0)) :
    ∃ s, n = source r t0 + 2 ^ a * v * s ∧ n = source r (t0 + M * s) ∧
      (n - r.sourceBase) / r.sourceStride = t0 + M * s := by
  obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' hle).mp hc.symm
  have hnN : n = source r t0 + 2 ^ a * v * s := by rw [← hs]; omega
  have hn : n = source r (t0 + M * s) := by
    rw [hnN, ← hmod]
    unfold source
    ring
  refine ⟨s, hnN, hn, ?_⟩
  have pos : 0 < r.sourceStride := by
    rcases Nat.eq_zero_or_pos r.sourceStride with h | h
    · rw [h, zero_mul] at hmod
      exact absurd hmod.symm (Nat.mul_ne_zero (by positivity) hv.ne')
    · exact h
  rw [hn]
  unfold source
  rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ pos]

/-- **Window count.**  The live sources of the class in the window at level `m + e + 1` give at
least a quarter of the barrier count `tot dyadicBarrier m` distinct sparse parents in `Fam`. -/
theorem class_count (r : RequestRay) (mem : r ∈ paperRequests) (stride : 0 < r.parentStride)
    (prof : ∀ t, parent r t % 144 = 10) (t0 M a v C e ρ m X : ℕ) (hv : Odd v)
    (hmod : r.sourceStride * M = 2 ^ a * v)
    (hpre : ∀ i, i ≤ a → 2 ^ i ≤ shortcutSlope i (source r t0))
    (hC : source r t0 + 2 * (2 ^ a * v) ≤ 2 ^ (a + C)) (he : 2 ^ (e + 1 + C) ≤ 3 ^ (e + 1))
    (hsize : parent r t0 ≤ 2 ^ (a + ρ) ∧ r.parentStride * M ≤ 2 ^ (a + ρ))
    (Fam : ℕ → Prop) (fam : ∀ q, Fam (parent r (t0 + M * q)))
    (bound : 2 ^ (a + ρ) * 2 ^ (m + e + 2) ≤ X) :
    tot dyadicBarrier m ≤ 4 * (classUpTo Fam X).card := by
  classical
  have hv0 : 0 < v := hv.pos
  apply (class_window_lower (source r t0) a v C e m hv hpre hC he).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (fun n => parent r ((n - r.sourceBase) / r.sourceStride))
  · intro n hn
    obtain ⟨hI, hcong, live⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hI
    have hle : source r t0 ≤ n := le_trans (Nat.le_add_right _ _) lo
    obtain ⟨s, hnN, hn', hdiv⟩ := class_shape hv0 hmod hle hcong
    change parent r ((n - r.sourceBase) / r.sourceStride) ∈ classUpTo Fam X
    rw [hdiv, mem_classUpTo]
    have hsl : s < 2 * 2 ^ (m + e + 1) := by
      rw [hnN] at hi
      have h3 : 2 ^ a * v * s < 2 ^ a * v * (2 * 2 ^ (m + e + 1)) := by
        calc 2 ^ a * v * s < 2 ^ a * (v * (2 * 2 ^ (m + e + 1))) := Nat.lt_of_add_lt_add_left hi
          _ = 2 ^ a * v * (2 * 2 ^ (m + e + 1)) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    have hp : parent r (t0 + M * s) = parent r t0 + r.parentStride * M * s := by
      unfold parent
      ring
    have h6 : s + 1 ≤ 2 ^ (m + e + 2) := by
      rw [show m + e + 2 = (m + e + 1) + 1 by omega, pow_succ]
      generalize 2 ^ (m + e + 1) = P at hsl ⊢
      omega
    have hb : parent r (t0 + M * s) ≤ X := by
      rw [hp]
      have h5 : r.parentStride * M * s ≤ 2 ^ (a + ρ) * s := Nat.mul_le_mul_right s hsize.2
      calc parent r t0 + r.parentStride * M * s ≤ 2 ^ (a + ρ) + 2 ^ (a + ρ) * s :=
            Nat.add_le_add hsize.1 h5
        _ = 2 ^ (a + ρ) * (s + 1) := by ring
        _ ≤ 2 ^ (a + ρ) * 2 ^ (m + e + 2) := Nat.mul_le_mul_left _ h6
        _ ≤ X := bound
    have h10 := prof (t0 + M * s)
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, hb⟩, ?_, fam s⟩
    apply sparse_of_request mem stride (prof _)
    rw [← hn']
    exact SymmetricShare.live_no_drops live
  · intro x hx y hy hxy
    obtain ⟨hIx, hcx, -⟩ := Finset.mem_filter.mp hx
    obtain ⟨hIy, hcy, -⟩ := Finset.mem_filter.mp hy
    have hlx : source r t0 ≤ x := le_trans (Nat.le_add_right _ _) (Finset.mem_Ico.mp hIx).1
    have hly : source r t0 ≤ y := le_trans (Nat.le_add_right _ _) (Finset.mem_Ico.mp hIy).1
    obtain ⟨sx, -, ex, dx⟩ := class_shape hv0 hmod hlx hcx
    obtain ⟨sy, -, ey, dy⟩ := class_shape hv0 hmod hly hcy
    have hxy' : parent r ((x - r.sourceBase) / r.sourceStride) =
        parent r ((y - r.sourceBase) / r.sourceStride) := hxy
    rw [dx, dy] at hxy'
    unfold parent at hxy'
    have ht := Nat.eq_of_mul_eq_mul_left stride (Nat.add_left_cancel hxy')
    rw [ex, ey, ht]

/-- **Class share (reusable).**  If every parent of the cofactor subclass `t0 + M q` of a paper
ray satisfies `Fam`, and the source class has a non-contracting forced prefix of length `a` with
reserve `C`, `e`, then for `X ≥ 2 ^ (a + e + ρ + 36)` at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ (a + e + ρ + 7)` satisfies `Fam`. -/
theorem class_share (r : RequestRay) (mem : r ∈ paperRequests) (stride : 0 < r.parentStride)
    (prof : ∀ t, parent r t % 144 = 10) (t0 M a v C e ρ : ℕ) (hv : Odd v)
    (hmod : r.sourceStride * M = 2 ^ a * v)
    (hpre : ∀ i, i ≤ a → 2 ^ i ≤ shortcutSlope i (source r t0))
    (hC : source r t0 + 2 * (2 ^ a * v) ≤ 2 ^ (a + C)) (he : 2 ^ (e + 1 + C) ≤ 3 ^ (e + 1))
    (hsize : parent r t0 ≤ 2 ^ (a + ρ) ∧ r.parentStride * M ≤ 2 ^ (a + ρ))
    (Fam : ℕ → Prop) (fam : ∀ q, Fam (parent r (t0 + M * q)))
    (X : ℕ) (large : 2 ^ (a + e + ρ + 36) ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ (a + e + ρ + 7) * (classUpTo Fam X).card := by
  classical
  have nx : X ≠ 0 := by
    have : 0 < 2 ^ (a + e + ρ + 36) := by positivity
    omega
  have lx : a + e + ρ + 36 ≤ X.log2 := (Nat.le_log2 nx).mpr large
  obtain ⟨m, hm⟩ : ∃ m, m = X.log2 - (a + ρ + e + 2) := ⟨_, rfl⟩
  have bound : 2 ^ (a + ρ) * 2 ^ (m + e + 2) ≤ X := by
    rw [← pow_add, show a + ρ + (m + e + 2) = X.log2 by omega]
    exact Nat.log2_self_le nx
  have w := class_count r mem stride prof t0 M a v C e ρ m X hv hmod hpre hC he hsize Fam fam
    bound
  have big : 51208120046 ≤ X :=
    (by decide +kernel : 51208120046 ≤ 2 ^ 36).trans
      ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans large)
  have allS := SymmetricShare.sparse_le_tot X big
  have growth := tot_add_le dyadicBarrier m (a + e + ρ + 7)
  rw [show m + (a + e + ρ + 7) = X.log2 + 5 by omega] at growth
  calc
    _ ≤ 18822 * (6 * (2 ^ (a + e + ρ + 7) * (4 * (classUpTo Fam X).card))) :=
      allS.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (growth.trans (Nat.mul_le_mul_left _ w))))
    _ = _ := by ring

/-! ### The merge classes of `TowerMergeClassesLow` -/

/-- The class of `TowerMergeClassesLow` in cell `h`: `c = 10 + 144 k`, `243 k + 17 = 2 ^ h w`,
`3 ^ m w ≡ R (mod 2 ^ s)`. -/
def InClass (h m s R c : ℕ) : Prop :=
  ∃ w k, c = 10 + 144 * k ∧ 243 * k + 17 = 2 ^ h * w ∧ (3 ^ m * w) % 2 ^ s = R

/-- An arithmetic progression `P0 + P q` inside the class, from its first term and its stride. -/
theorem class_of_affine {h m s R k0 w0 K W P0 P : ℕ} (hc0 : P0 = 10 + 144 * k0)
    (hk0 : 243 * k0 + 17 = 2 ^ h * w0) (hw0 : (3 ^ m * w0) % 2 ^ s = R)
    (hP : P = 144 * K) (hK : 243 * K = 2 ^ h * W) (hW : 2 ^ s ∣ 3 ^ m * W) (q : ℕ) :
    InClass h m s R (P0 + P * q) := by
  obtain ⟨d, hd⟩ := hW
  refine ⟨w0 + W * q, k0 + K * q, ?_, ?_, ?_⟩
  · rw [hc0, hP]; ring
  · calc 243 * (k0 + K * q) + 17 = (243 * k0 + 17) + 243 * K * q := by ring
      _ = 2 ^ h * w0 + 2 ^ h * W * q := by rw [hk0, hK]
      _ = 2 ^ h * (w0 + W * q) := by ring
  · have e : 3 ^ m * (w0 + W * q) = 3 ^ m * w0 + 2 ^ s * (d * q) := by
      calc 3 ^ m * (w0 + W * q) = 3 ^ m * w0 + 3 ^ m * W * q := by ring
        _ = 3 ^ m * w0 + 2 ^ s * d * q := by rw [hd]
        _ = 3 ^ m * w0 + 2 ^ s * (d * q) := by ring
    rw [e, Nat.add_mul_mod_self_left, hw0]

theorem class_merge_9 {c : ℕ} (h : InClass 9 3 24 16210123 c) :
    shortcutStep^[37] c = shortcutStep^[37] (9 * c - 1) := by
  obtain ⟨w, k, rfl, hc, hr⟩ := h
  exact TowerMergeClassesLow.merge_9 w k hc hr

theorem class_merge_10 {c : ℕ} (h : InClass 10 4 24 13908171 c) :
    shortcutStep^[38] c = shortcutStep^[38] (9 * c - 1) := by
  obtain ⟨w, k, rfl, hc, hr⟩ := h
  exact TowerMergeClassesLow.merge_10 w k hc hr

theorem class_merge_15 {c : ℕ} (h : InClass 15 6 52 62793962168989 c) :
    shortcutStep^[71] c = shortcutStep^[71] (9 * c - 1) := by
  obtain ⟨w, k, rfl, hc, hr⟩ := h
  exact TowerMergeClassesLow.merge_15 w k hc hr

/-! #### Cell 9: ray 12177 (`8 n = 27 c - 6`) -/

def ray12177 : RequestRay := ⟨756735, 497664, 224218, 147456⟩

theorem ray12177_mem : ray12177 ∈ paperRequests :=
  SteepRowPaper.mem_paper_of_chunk (i := 190) (by decide +kernel) (by decide +kernel)

theorem pre_9 : ∀ i, i ≤ 34 → 2 ^ i ≤ shortcutSlope i (source ray12177 118861) := by
  decide +kernel

theorem fam_9 (q : ℕ) : InClass 9 3 24 16210123 (parent ray12177 (118861 + 2 ^ 23 * q)) := by
  have e : parent ray12177 (118861 + 2 ^ 23 * q) = 17526991834 + 1236950581248 * q := by
    show 224218 + 147456 * (118861 + 2 ^ 23 * q) = _
    ring
  rw [e]
  exact class_of_affine (k0 := 121715221) (w0 := 57767185) (K := 8589934592) (W := 4076863488)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨6561, by norm_num⟩ q

/-- **Cell 9.**  For `X ≥ 2 ^ 92`, at least one sparse parent up to `X` in `18822 * 24 * 2 ^ 63`
is in the merge class of cell 9 (where `T^37 B = T^37 (9B - 1)`, `class_merge_9`). -/
theorem share_9 (X : ℕ) (large : 2 ^ 92 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 63 * (classUpTo (InClass 9 3 24 16210123) X).card :=
  class_share ray12177 ray12177_mem (by decide) (fun t => by
      show (224218 + 147456 * t) % 144 = 10
      omega) 118861 (2 ^ 23) 34 243 9 15 7 ⟨121, rfl⟩ (by decide +kernel) pre_9
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ _ fam_9 X large

/-! #### Cell 10: ray 3264 (`162 n = c - 172`) -/

def ray3264 : RequestRay := ⟨533863, 497664, 86485978, 80621568⟩

theorem ray3264_mem : ray3264 ∈ paperRequests :=
  SteepRowPaper.mem_paper_of_chunk (i := 50) (by decide +kernel) (by decide +kernel)

theorem pre_10 : ∀ i, i ≤ 37 → 2 ^ i ≤ shortcutSlope i (source ray3264 6842394) := by
  decide +kernel

theorem fam_10 (q : ℕ) : InClass 10 4 24 13908171 (parent ray3264 (6842394 + 2 ^ 26 * q)) := by
  have e : parent ray3264 (6842394 + 2 ^ 26 * q) = 551644619639770 + 5410421842378752 * q := by
    show 86485978 + 80621568 * (6842394 + 2 ^ 26 * q) = _
    ring
  rw [e]
  exact class_of_affine (k0 := 3830865414165) (w0 := 909082319963) (K := 37572373905408)
    (W := 8916100448256) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨43046721, by norm_num⟩ q

/-- **Cell 10.**  For `X ≥ 2 ^ 104`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ 75` is in the merge class of cell 10 (`class_merge_10`, clock 38). -/
theorem share_10 (X : ℕ) (large : 2 ^ 104 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 75 * (classUpTo (InClass 10 4 24 13908171) X).card :=
  class_share ray3264 ray3264_mem (by decide) (fun t => by
      show (86485978 + 80621568 * t) % 144 = 10
      omega) 6842394 (2 ^ 26) 37 243 9 15 16 ⟨121, rfl⟩ (by decide +kernel) pre_10
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ _ fam_10 X large

/-! #### Cell 15: ray 13203 (`64 n = 27 c - 62`) -/

def ray13203 : RequestRay := ⟨561151, 497664, 1330138, 1179648⟩

theorem ray13203_mem : ray13203 ∈ paperRequests :=
  SteepRowPaper.mem_paper_of_chunk (i := 206) (by decide +kernel) (by decide +kernel)

theorem pre_15 : ∀ i, i ≤ 65 → 2 ^ i ≤ shortcutSlope i (source ray13203 13419252250882550) := by
  decide +kernel

theorem fam_15 (q : ℕ) :
    InClass 15 6 52 62793962168989 (parent ray13203 (13419252250882550 + 2 ^ 54 * q)) := by
  have e : parent ray13203 (13419252250882550 + 2 ^ 54 * q) =
      15829994079249099672538 + 21250649172913403461632 * q := by
    show 1330138 + 1179648 * (13419252250882550 + 2 ^ 54 * q) = _
    ring
  rw [e]
  exact class_of_affine (k0 := 109930514439229858837) (w0 := 815219574241114981)
    (K := 147573952589676412928) (W := 1094374709451030528) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨177147, by norm_num⟩ q

/-- **Cell 15.**  For `X ≥ 2 ^ 128`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ 99` is in the merge class of cell 15 (`class_merge_15`, clock 71). -/
theorem share_15 (X : ℕ) (large : 2 ^ 128 ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ 99 * (classUpTo (InClass 15 6 52 62793962168989) X).card :=
  class_share ray13203 ray13203_mem (by decide) (fun t => by
      show (1330138 + 1179648 * t) % 144 = 10
      omega) 13419252250882550 (2 ^ 54) 65 243 10 17 10 ⟨121, rfl⟩ (by decide +kernel) pre_15
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ _ fam_15 X large

/-! ### Merge identities for nine more classes (Dingus135's D5, cells 7–18)

The shortest certified classes of `work/tower21-low/final.py`, after the pattern of
`TowerMergeClassesLow.merge_7`; constants recomputed with the word runner of
`work/merge-classes/consts.py`. -/

/-- Cell `h = 7`: the arms merge after `31` shortcut steps on the class `3^2 w ≡ 630563 (mod 2^20)`. -/
theorem tower_merge_7 (w k : ℕ) (cell : 243*k + 17 = 2^7 * w)
    (cls : (3^2 * w) % 2^20 = 630563) :
    shortcutStep^[31] (10 + 144*k) = shortcutStep^[31] (9*(10 + 144*k) - 1) :=
  SameCofactorCashTwentyOneMerge.merge_of_words 31 k (2^7*2^20) 1755285 562961 43046721
    (SameCofactorCashTwentyOneShallow.k_class_gen k w 186571 1755285 (2^7) (2^20) cell
      (SameCofactorCashTwentyOneShallow.w_class (3^2) w 630563 233017 186571 (2^20) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-- Cell `h = 8`: the arms merge after `36` shortcut steps on the class `3^3 w ≡ 9674531 (mod 2^24)`. -/
theorem tower_merge_8 (w k : ℕ) (cell : 243*k + 17 = 2^8 * w)
    (cls : (3^3 * w) % 2^24 = 9674531) :
    shortcutStep^[36] (10 + 144*k) = shortcutStep^[36] (9*(10 + 144*k) - 1) :=
  SameCofactorCashTwentyOneMerge.merge_of_words 36 k (2^8*2^24) 2328209173 630036884 1162261467
    (SameCofactorCashTwentyOneShallow.k_class_gen k w 12164505 2328209173 (2^8) (2^24) cell
      (SameCofactorCashTwentyOneShallow.w_class (3^3) w 9674531 4971027 12164505 (2^24) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-- Cell `h = 11`: the arms merge after `45` shortcut steps on the class `3^4 w ≡ 960575691 (mod 2^30)`. -/
theorem tower_merge_11 (w k : ℕ) (cell : 243*k + 17 = 2^11 * w)
    (cls : (3^4 * w) % 2^30 = 960575691) :
    shortcutStep^[45] (10 + 144*k) = shortcutStep^[45] (9*(10 + 144*k) - 1) :=
  SameCofactorCashTwentyOneMerge.merge_of_words 45 k (2^11*2^30) 1208372898837 465588797465 847288609443
    (SameCofactorCashTwentyOneShallow.k_class_gen k w 568613979 1208372898837 (2^11) (2^30) cell
      (SameCofactorCashTwentyOneShallow.w_class (3^4) w 960575691 941181105 568613979 (2^30) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-- Cell `h = 12`: the arms merge after `45` shortcut steps on the class `3^5 w ≡ 159834727 (mod 2^29)`. -/
theorem tower_merge_12 (w k : ℕ) (cell : 243*k + 17 = 2^12 * w)
    (cls : (3^5 * w) % 2^29 = 159834727) :
    shortcutStep^[45] (10 + 144*k) = shortcutStep^[45] (9*(10 + 144*k) - 1) :=
  SameCofactorCashTwentyOneMerge.merge_of_words 45 k (2^12*2^29) 987335250965 126807498092 282429536481
    (SameCofactorCashTwentyOneShallow.k_class_gen k w 55891389 987335250965 (2^12) (2^29) cell
      (SameCofactorCashTwentyOneShallow.w_class (3^5) w 159834727 313727035 55891389 (2^29) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-- Cell `h = 13`: the arms merge after `48` shortcut steps on the class `3^5 w ≡ 1684451579 (mod 2^31)`. -/
theorem tower_merge_13 (w k : ℕ) (cell : 243*k + 17 = 2^13 * w)
    (cls : (3^5 * w) % 2^31 = 1684451579) :
    shortcutStep^[48] (10 + 144*k) = shortcutStep^[48] (9*(10 + 144*k) - 1) :=
  SameCofactorCashTwentyOneMerge.merge_of_words 48 k (2^13*2^31) 14394192544789 2079793043549 2541865828329
    (SameCofactorCashTwentyOneShallow.k_class_gen k w 1774408153 14394192544789 (2^13) (2^31) cell
      (SameCofactorCashTwentyOneShallow.w_class (3^5) w 1684451579 1387468859 1774408153 (2^31) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-- Cell `h = 14`: the arms merge after `73` shortcut steps on the class `3^6 w ≡ 13284405127795279 (mod 2^55)`. -/
theorem tower_merge_14 (w k : ℕ) (cell : 243*k + 17 = 2^14 * w)
    (cls : (3^6 * w) % 2^55 = 13284405127795279) :
    shortcutStep^[73] (10 + 144*k) = shortcutStep^[73] (9*(10 + 144*k) - 1) :=
  SameCofactorCashTwentyOneMerge.merge_of_words 73 k (2^14*2^55) 342721817174925288469 63527936554060050098 109418989131512359209
    (SameCofactorCashTwentyOneShallow.k_class_gen k w 3032978084066663 342721817174925288469 (2^14) (2^55) cell
      (SameCofactorCashTwentyOneShallow.w_class (3^6) w 13284405127795279 13986487731641705 3032978084066663 (2^55) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-- Cell `h = 16`: the arms merge after `70` shortcut steps on the class `3^7 w ≡ 756949867087639 (mod 2^50)`. -/
theorem tower_merge_16 (w k : ℕ) (cell : 243*k + 17 = 2^16 * w)
    (cls : (3^7 * w) % 2^50 = 756949867087639) :
    shortcutStep^[70] (10 + 144*k) = shortcutStep^[70] (9*(10 + 144*k) - 1) :=
  SameCofactorCashTwentyOneMerge.merge_of_words 70 k (2^16*2^50) 19046188861347750933 28243666249301630342 109418989131512359209
    (SameCofactorCashTwentyOneShallow.k_class_gen k w 815297897759013 19046188861347750933 (2^16) (2^50) cell
      (SameCofactorCashTwentyOneShallow.w_class (3^7) w 756949867087639 533862918790947 815297897759013 (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-- Cell `h = 17`: the arms merge after `62` shortcut steps on the class `3^7 w ≡ 183271732539 (mod 2^41)`. -/
theorem tower_merge_17 (w k : ℕ) (cell : 243*k + 17 = 2^17 * w)
    (cls : (3^7 * w) % 2^41 = 183271732539) :
    shortcutStep^[62] (10 + 144*k) = shortcutStep^[62] (9*(10 + 144*k) - 1) :=
  SameCofactorCashTwentyOneMerge.merge_of_words 62 k (2^17*2^41) 250643502469309461 14502382740954821 16677181699666569
    (SameCofactorCashTwentyOneShallow.k_class_gen k w 684827667473 250643502469309461 (2^17) (2^41) cell
      (SameCofactorCashTwentyOneShallow.w_class (3^7) w 183271732539 1699290947363 684827667473 (2^41) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-- Cell `h = 18`: the arms merge after `63` shortcut steps on the class `3^8 w ≡ 413341942619 (mod 2^41)`. -/
theorem tower_merge_18 (w k : ℕ) (cell : 243*k + 17 = 2^18 * w)
    (cls : (3^8 * w) % 2^41 = 413341942619) :
    shortcutStep^[63] (10 + 144*k) = shortcutStep^[63] (9*(10 + 144*k) - 1) :=
  SameCofactorCashTwentyOneMerge.merge_of_words 63 k (2^18*2^41) 309096156598592533 80480196979568687 150094635296999121
    (SameCofactorCashTwentyOneShallow.k_class_gen k w 650284782459 309096156598592533 (2^18) (2^41) cell
      (SameCofactorCashTwentyOneShallow.w_class (3^8) w 413341942619 2032445819489 650284782459 (2^41) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

#print axioms class_share
#print axioms share_9
#print axioms share_10
#print axioms share_15
#print axioms class_merge_9
#print axioms tower_merge_14

end CollatzConjecture.TowerMergeClassShare
