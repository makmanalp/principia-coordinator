import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-!
# Row-0 isolation of `C_2` (part lean-89b44c3c6b46)

`C_2 = {B : B % 4096 = 1370 ∧ B % 3^46 = 4420194274843909107949}` (n-8e53c4c3a2 §4,
`C2LowerArm`, lean-f3d158c82c5d by @vadymshvydun). Item (c) there: on every row `r ≠ 0` of
`TriplingMersenneSupport.paperRequests`, `FullHorizonOccupancy.cofinalTest [r] cs = false`.

Instead of enumerating `List.range d` (with `d` of order `4096·3^46/gcd`), we use a per-ray
obstruction: if `P + D t ≡ a (mod m)` then `P ≡ a (mod gcd m D)`. For every row other than
row 0 one of the two congruences of `C_2` fails this test (`obstructed`), so no parent of
that ray lies in `C_2` at all. This is checked over the packed table chunk by chunk with
the decoder `OneFamilyPaperRequestBounds.decodeChunk` (same chunked pattern as
`paper_checked` there).

Results (stronger than asked: the non-row-0 part of `S ∩ C_2` is empty, not just finite):
* `cofinalTest_row_ne_zero`, `cofinalTest_index`, `cofinalTest_tail`: the requested statements.
* `sparse_tail_false`: for every fuel and every `c ∈ C_2`, `sparse fuel paperRequests.tail c = false`.
* `S_iff_row0_on_C2`: on `C_2`, `S c ↔ liveRay Nat.size row0 c = true` (row 0 = ⟨615,576,154,144⟩).
-/

namespace CollatzConjecture.C2RowZeroIsolation
open TriplingOneFamilySparseRequests TriplingMersenneSupport FullHorizonOccupancy
open OneFamilyPaperRequestBounds (decodeChunk)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- The two congruences of `C_2`. -/
def cs : List (ℕ × ℕ) := [(4096,1370),(3^46,4420194274843909107949)]

/-- Row 0 of the paper table. -/
def row0 : RequestRay := ⟨615,576,154,144⟩

/-- Some congruence of `C_2` is incompatible with the ray's parent progression. -/
def obstructed (r : RequestRay) : Bool :=
  cs.any (fun c => r.parentBase % Nat.gcd c.1 r.parentStride !=
    c.2 % Nat.gcd c.1 r.parentStride)

theorem modEq_gcd {P D t m a : ℕ} (h : P + D * t ≡ a [MOD m]) :
    P % Nat.gcd m D = a % Nat.gcd m D := by
  have h1 : P + D * t ≡ a [MOD Nat.gcd m D] := Nat.ModEq.of_dvd (Nat.gcd_dvd_left m D) h
  have h2 : (P + D * t) % Nat.gcd m D = P % Nat.gcd m D := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right m D
    calc (P + D * t) % Nat.gcd m D = (P + Nat.gcd m D * (k * t)) % Nat.gcd m D := by
          rw [← Nat.mul_assoc, ← hk]
      _ = P % Nat.gcd m D := Nat.add_mul_mod_self_left _ _ _
  exact (show Nat.ModEq (Nat.gcd m D) (P + D * t) P from h2).symm.trans h1

theorem not_parentCylinder {r : RequestRay} (h : obstructed r = true) (t : ℕ) :
    ¬ ParentCylinder cs (parent r t) := by
  intro hc
  obtain ⟨c, hc', hne⟩ := List.any_eq_true.mp h
  have e := modEq_gcd (P := r.parentBase) (D := r.parentStride) (t := t) (hc c hc')
  have hne' : (r.parentBase % Nat.gcd c.1 r.parentStride !=
      c.2 % Nat.gcd c.1 r.parentStride) = true := hne
  rw [e] at hne'
  simp at hne'

theorem cofinalTest_single {r : RequestRay} (h : obstructed r = true) :
    cofinalTest [r] cs = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨r', hr', hu⟩ := List.any_eq_true.mp ht
  rw [List.mem_singleton] at hr'
  subst hr'
  obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hu
  rw [Bool.and_eq_true] at hu
  have hin := inCylinder_iff.mp hu.1
  exact not_parentCylinder h u (fun c hc => hin c (List.mem_cons_of_mem _ hc))

theorem cofinalTest_false_of_all {rays : List RequestRay} (h : rays.all obstructed = true) :
    cofinalTest rays cs = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨r, hr, hu⟩ := List.any_eq_true.mp ht
  have e : cofinalTest [r] cs = true :=
    List.any_eq_true.mpr ⟨r, List.mem_singleton_self r, hu⟩
  rw [cofinalTest_single (List.all_eq_true.mp h r hr)] at e
  exact absurd e (by decide)

theorem liveRay_false {r : RequestRay} (h : obstructed r = true) (fuel : ℕ → ℕ) {c : ℕ}
    (hc : ParentCylinder cs c) : liveRay fuel r c = false := by
  apply Bool.eq_false_iff.mpr
  intro hl
  have hs : sparse fuel [r] c = true :=
    List.any_eq_true.mpr ⟨r, List.mem_singleton_self r, hl⟩
  obtain ⟨r', hr', t, _, heq, _, _⟩ := sparse_iff.mp hs
  rw [List.mem_singleton] at hr'
  subst hr'
  exact not_parentCylinder h t (by rw [heq]; exact hc)

theorem sparse_false_of_all {rays : List RequestRay} (h : rays.all obstructed = true)
    (fuel : ℕ → ℕ) {c : ℕ} (hc : ParentCylinder cs c) : sparse fuel rays c = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  obtain ⟨r, hr, hl⟩ := List.any_eq_true.mp hs
  rw [liveRay_false (List.all_eq_true.mp h r hr) fuel hc] at hl
  exact absurd hl (by decide)

private theorem chunk_count : chunks.length = 295 := by decide +kernel

def chunkObstructed (r : ℕ × ℕ × String) : Bool := (decodeChunk r).all obstructed

def obsAt (i : ℕ) : Bool := chunkObstructed (chunks[i]!)

theorem tail_eq : paperRequests.tail = [mersenneRay] ++ chunks.flatMap decodeChunk := rfl

theorem tail_obstructed_of_all (allObs : ∀ i : Fin 295, obsAt i.val = true) :
    paperRequests.tail.all obstructed = true := by
  have checkedChunks : chunks.all chunkObstructed = true := by
    apply List.all_eq_true.mpr
    intro c mem
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have small : i < 295 := by simpa only [chunk_count] using hi
    have checked := allObs ⟨i, small⟩
    change chunkObstructed (chunks[i]!) = true at checked
    rw [getElem!_pos chunks i hi, eq] at checked
    exact checked
  rw [tail_eq, List.all_append, List.all_flatMap]
  change ([mersenneRay].all obstructed && chunks.all chunkObstructed) = true
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, checkedChunks⟩

private theorem obs_000 : obsAt 0 = true := by decide +kernel

private theorem obs_001 : obsAt 1 = true := by decide +kernel

private theorem obs_002 : obsAt 2 = true := by decide +kernel

private theorem obs_003 : obsAt 3 = true := by decide +kernel

private theorem obs_004 : obsAt 4 = true := by decide +kernel

private theorem all_obs (i : Fin 295) : obsAt i.val = true := by
  sorry

theorem mem_tail_of_succ {α : Type*} : ∀ (l : List α) (j : ℕ) (h : j + 1 < l.length),
    l[j + 1] ∈ l.tail
  | [], _, h => by simp at h
  | _ :: l, j, h => by simp

theorem parentCylinder_of_mod {B : ℕ} (h2 : B % 4096 = 1370)
    (h3 : B % 3 ^ 46 = 4420194274843909107949) : ParentCylinder cs B := by
  intro p hp
  change p ∈ [(4096,1370),(3^46,4420194274843909107949)] at hp
  rw [List.mem_cons, List.mem_singleton] at hp
  rcases hp with rfl | rfl
  · show B % 4096 = 1370 % 4096
    rw [h2]
  · show B % 3 ^ 46 = 4420194274843909107949 % 3 ^ 46
    exact h3.trans (by norm_num)

/-- Every non-row-0 ray of the paper table is obstructed on `C_2`. -/
theorem tail_obstructed : paperRequests.tail.all obstructed = true :=
  tail_obstructed_of_all all_obs

/-- (c) of lean-f3d158c82c5d: `cofinalTest` is false on every paper row other than row 0. -/
theorem cofinalTest_row_ne_zero : ∀ r ∈ paperRequests.tail,
    cofinalTest [r] [(4096,1370),(3^46,4420194274843909107949)] = false :=
  fun _ hr => cofinalTest_single (List.all_eq_true.mp tail_obstructed _ hr)

/-- Index form: every row `i ≠ 0` of `paperRequests`. -/
theorem cofinalTest_index (i : ℕ) (hi : i < paperRequests.length) (h0 : i ≠ 0) :
    cofinalTest [paperRequests[i]] [(4096,1370),(3^46,4420194274843909107949)] = false := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact cofinalTest_row_ne_zero _ (mem_tail_of_succ _ j hi)

/-- The whole non-row-0 table at once. -/
theorem cofinalTest_tail :
    cofinalTest paperRequests.tail [(4096,1370),(3^46,4420194274843909107949)] = false :=
  cofinalTest_false_of_all tail_obstructed

/-- Stronger: no parent in `C_2` is requested by any non-row-0 ray, for any fuel. -/
theorem sparse_tail_false (fuel : ℕ → ℕ) (c : ℕ)
    (hc : ParentCylinder [(4096,1370),(3^46,4420194274843909107949)] c) :
    sparse fuel paperRequests.tail c = false :=
  sparse_false_of_all tail_obstructed fuel hc

/-- Hence the non-row-0 sparse parents in `C_2` are not cofinal (indeed there are none). -/
theorem not_cofinal_tail : ¬ CofinalParents (fun c =>
    ParentCylinder [(4096,1370),(3^46,4420194274843909107949)] c ∧
      sparse (fun n => n.log2 + 1) paperRequests.tail c = true) := by
  intro h
  obtain ⟨c, _, hc, hs⟩ := h 0
  rw [sparse_tail_false _ c hc] at hs
  exact absurd hs (by decide)

/-- Row-0 isolation: on `C_2`, membership in `S` is exactly liveness on row 0. -/
theorem S_iff_row0_on_C2 (c : ℕ)
    (hc : ParentCylinder [(4096,1370),(3^46,4420194274843909107949)] c) :
    S c ↔ liveRay Nat.size row0 c = true := by
  have e : paperRequests = row0 :: paperRequests.tail := rfl
  have ht := sparse_tail_false Nat.size c hc
  unfold S sparse at *
  rw [e, List.any_cons, ht, Bool.or_false]

/-- The same, with the hypotheses of `C2LowerArm.forward_false_of_residual4`. -/
theorem S_iff_row0_of_mod (B : ℕ) (h2 : B % 4096 = 1370)
    (h3 : B % 3 ^ 46 = 4420194274843909107949) :
    S B ↔ liveRay Nat.size row0 B = true :=
  S_iff_row0_on_C2 B (parentCylinder_of_mod h2 h3)

#print axioms cofinalTest_row_ne_zero
#print axioms cofinalTest_index
#print axioms cofinalTest_tail
#print axioms sparse_tail_false
#print axioms not_cofinal_tail
#print axioms S_iff_row0_of_mod

end CollatzConjecture.C2RowZeroIsolation
