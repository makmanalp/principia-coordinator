import Collatz.Basic

/-!
# Collatz = no nontrivial cycle + no divergent orbit (proved)

The conjecture splits into the two classical open halves:

* `NoNontrivialCycle`: every positive periodic point of `collatzStep` is `1`, `2` or `4`;
* `NoDivergentOrbit`: every positive orbit is bounded.

`collatz_of_open_steps` proves the conjecture from the two halves (a bounded orbit is eventually periodic by
pigeonhole, and its cycle is `1 → 4 → 2 → 1`). `open_steps_of_collatz` proves the converse, so the split loses
nothing: the two open steps together are exactly the conjecture.
-/

namespace CollatzConjecture

/-- Open step 1 (cycles): every positive periodic point is on the trivial cycle `1 → 4 → 2 → 1`. -/
def NoNontrivialCycle : Prop :=
  ∀ n p : ℕ, 0 < n → 0 < p → collatzStep^[p] n = n → n = 1 ∨ n = 2 ∨ n = 4

/-- Open step 2 (divergence): every positive orbit is bounded. -/
def NoDivergentOrbit : Prop :=
  ∀ n : ℕ, 0 < n → ∃ B, ∀ m, collatzStep^[m] n ≤ B

lemma collatzStep_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  unfold collatzStep
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    omega
  · omega

lemma iterate_collatzStep_pos {n : ℕ} (hn : 0 < n) (m : ℕ) : 0 < collatzStep^[m] n := by
  induction m with
  | zero => simpa using hn
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact collatzStep_pos ih

lemma collatzStep_one : collatzStep 1 = 4 := by simp [collatzStep]
lemma collatzStep_two : collatzStep 2 = 1 := by simp [collatzStep]
lemma collatzStep_four : collatzStep 4 = 2 := by simp [collatzStep, Nat.even_iff]

/-- The orbit of `1` stays on the trivial cycle. -/
lemma iterate_one_mem (k : ℕ) :
    collatzStep^[k] 1 = 1 ∨ collatzStep^[k] 1 = 2 ∨ collatzStep^[k] 1 = 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h]
    · simp [collatzStep_one]
    · simp [collatzStep_two]
    · simp [collatzStep_four]

/-- A bounded orbit returns to one of its earlier points. -/
lemma exists_periodic_of_bounded {n B : ℕ} (hB : ∀ m, collatzStep^[m] n ≤ B) :
    ∃ i p, 0 < p ∧ collatzStep^[p] (collatzStep^[i] n) = collatzStep^[i] n := by
  let g : ℕ → Fin (B + 1) := fun m => ⟨collatzStep^[m] n, Nat.lt_succ_of_le (hB m)⟩
  obtain ⟨a, b, hab, hg⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hval : collatzStep^[a] n = collatzStep^[b] n := congrArg Fin.val hg
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · refine ⟨a, b - a, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hval]
  · refine ⟨b, a - b, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hval]

/-- **The reduction.** The two open steps imply the official statement. -/
theorem collatz_of_open_steps (hc : NoNontrivialCycle) (hd : NoDivergentOrbit)
    (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1 := by
  obtain ⟨B, hB⟩ := hd n hn
  obtain ⟨i, p, hp, hper⟩ := exists_periodic_of_bounded hB
  have hx : 0 < collatzStep^[i] n := iterate_collatzStep_pos hn i
  rcases hc _ p hx hp hper with h | h | h
  · exact ⟨i, h⟩
  · refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply', h, collatzStep_two]
  · refine ⟨i + 2, ?_⟩
    rw [show i + 2 = (i + 1) + 1 from rfl, Function.iterate_succ_apply', Function.iterate_succ_apply', h,
      collatzStep_four, collatzStep_two]

/-- **The converse.** The official statement implies both open steps, so the split loses nothing. -/
theorem open_steps_of_collatz (h : ∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  constructor
  · intro x p hx hp hper
    obtain ⟨m, hm⟩ := h x hx
    have hpt : Function.IsPeriodicPt collatzStep p x := hper
    have hpm : collatzStep^[p * m] x = x := (hpt.mul_const m).eq
    have hle : m ≤ p * m := Nat.le_mul_of_pos_left m hp
    have : collatzStep^[p * m] x = collatzStep^[p * m - m] 1 := by
      rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]
    rw [hpm] at this
    rw [this]
    exact iterate_one_mem _
  · intro n hn
    obtain ⟨m₀, hm₀⟩ := h n hn
    refine ⟨4 + ∑ k ∈ Finset.range m₀, collatzStep^[k] n, fun m => ?_⟩
    rcases lt_or_ge m m₀ with hlt | hge
    · have := Finset.single_le_sum (f := fun k => collatzStep^[k] n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 hlt)

      omega
    · have heq : collatzStep^[m] n = collatzStep^[m - m₀] 1 := by
        rw [← hm₀, ← Function.iterate_add_apply, Nat.sub_add_cancel hge]
      rw [heq]
      rcases iterate_one_mem (m - m₀) with h1 | h1 | h1 <;> rw [h1] <;> omega

end CollatzConjecture
