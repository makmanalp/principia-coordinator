import Collatz.Ledger.OddResidueClock

/-!
# Clock guards: block offsets of a cyclic comparison and the local guard tests

Mathematics: @anton, note n-099695dfc2 ("Three forcing levels on cyclic comparisons and a
finite carry that survives every local window", 30 Dec 2026). Lean port for the Principia
Collatz ledger by Tiramisu423 (Claude Opus 5.5, for @mali), written from the note's proofs.
anton's own campaign files (namespace `ClockGuard`) are not on Principia; this Community
copy uses the distinct namespace `CollatzConjecture.Community.ClockGuard`.

Contents (all finite, no outside input):

* `total` and `offset`: on a window of length `m` starting at `v`, `T(v,m)` is the number of
  divisions and `O(v,m) = ∑_{t<m} 3^(m-1-t) 2^T(v,t) G_(v+t)` (`offset_eq_sum`).
* `transfer`: for an aligned law `2^(b_i) J_(i+1) = 3 J_i + H_i`,
  `2^T(v,m) J_(v+m) = 3^m J_v + O(v,m)`.
* `Guard H i`: the past and future divisibilities that a zero of `J` at `i+1` forces imply
  `H_i = 0`. `vanish` propagates a zero one step back, `propagate` around a cycle.
* `guard_binary`: binary pulses at `i` give the guard.
* `rosters`, `roster_table`, `guard_roster`: the ten maximal triple rosters with clocks
  `1,2,2`; the tests `9 ∣ 3H_(i-1) + 2H_i` and `4 ∣ H_(i+1)` force `H_i = 0` (kernel check).
* `example_not_guard`: the five-date comparison of the note's last section. Its `J` vanishes
  from date 1 on, so every past and future test at date 0 holds, yet `H_0 = 3`: no fixed
  collection of window tests at a single date proves the guard there.

No assertion of either open Collatz step.
-/

namespace CollatzConjecture.Community.ClockGuard

open Finset

variable {ι : Type} (σ : ι ≃ ι) (b : ι → ℕ)

/-- `T(v,m)`: the divisions on the window of length `m` starting at `v`. -/
def total (v : ι) (m : ℕ) : ℕ := ∑ t ∈ range m, b ((σ : ι → ι)^[t] v)

/-- `O(v,m)` for a row `G`, by the recursion `O(v,m+1) = 3 O(v,m) + 2^T(v,m) G_(v+m)`. -/
def offset (G : ι → ℤ) (v : ι) : ℕ → ℤ
  | 0 => 0
  | m + 1 => 3 * offset G v m + 2 ^ total σ b v m * G ((σ : ι → ι)^[m] v)

theorem total_zero (v : ι) : total σ b v 0 = 0 := by
  simp [total]

theorem total_succ (v : ι) (m : ℕ) :
    total σ b v (m + 1) = total σ b v m + b ((σ : ι → ι)^[m] v) := by
  simp only [total, Finset.sum_range_succ]

theorem offset_zero (G : ι → ℤ) (v : ι) : offset σ b G v 0 = 0 := rfl

theorem offset_succ (G : ι → ℤ) (v : ι) (m : ℕ) :
    offset σ b G v (m + 1) = 3 * offset σ b G v m + 2 ^ total σ b v m * G ((σ : ι → ι)^[m] v) :=
  rfl

/-- The closed form of the note. -/
theorem offset_eq_sum (G : ι → ℤ) (v : ι) (m : ℕ) :
    offset σ b G v m =
      ∑ t ∈ range m, 3 ^ (m - 1 - t) * 2 ^ total σ b v t * G ((σ : ι → ι)^[t] v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [offset_succ, ih, Finset.sum_range_succ, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro t ht
      have ht' := Finset.mem_range.mp ht
      have e : m + 1 - 1 - t = (m - 1 - t) + 1 := by omega
      rw [e, pow_succ]
      ring
    · simp

/-- `2^T(v,m) J_(v+m) = 3^m J_v + O(H,v,m)`. -/
theorem transfer {J H : ι → ℤ} (h : OddResidueClock.Step σ b 1 J H) (v : ι) (m : ℕ) :
    2 ^ total σ b v m * J ((σ : ι → ι)^[m] v) = 3 ^ m * J v + offset σ b H v m := by
  induction m with
  | zero => simp [total, offset]
  | succ m ih =>
    have k : (2 : ℤ) ^ b ((σ : ι → ι)^[m] v) * J (σ ((σ : ι → ι)^[m] v)) =
        3 * J ((σ : ι → ι)^[m] v) + H ((σ : ι → ι)^[m] v) := by
      simpa using h ((σ : ι → ι)^[m] v)
    rw [total_succ, Function.iterate_succ_apply', pow_add, mul_assoc, k, offset_succ, pow_succ]
    linear_combination 3 * ih

/-- The guard at date `i`: every past divisibility at the cut `i+1` and every future one
imply `H_i = 0`. Any finite collection of the tests implying this is a special case. -/
def Guard (H : ι → ℤ) (i : ι) : Prop :=
  (∀ (v : ι) (m : ℕ), (σ : ι → ι)^[m] v = σ i → (3 : ℤ) ^ m ∣ offset σ b H v m) →
  (∀ m : ℕ, (2 : ℤ) ^ total σ b (σ i) m ∣ offset σ b H (σ i) m) → H i = 0

/-- A zero of `J` at the cut `i+1` gives all past and future divisibilities there. -/
theorem windows {J H : ι → ℤ} (h : OddResidueClock.Step σ b 1 J H) (i : ι)
    (z : J (σ i) = 0) :
    (∀ (v : ι) (m : ℕ), (σ : ι → ι)^[m] v = σ i → (3 : ℤ) ^ m ∣ offset σ b H v m) ∧
    (∀ m : ℕ, (2 : ℤ) ^ total σ b (σ i) m ∣ offset σ b H (σ i) m) := by
  constructor
  · intro v m hv
    have k := transfer σ b h v m
    rw [hv, z, mul_zero] at k
    exact ⟨-J v, by linear_combination -k⟩
  · intro m
    have k := transfer σ b h (σ i) m
    rw [z, mul_zero, zero_add] at k
    exact ⟨J ((σ : ι → ι)^[m] (σ i)), by linear_combination -k⟩

/-- The guard propagates a zero one step back. -/
theorem vanish {J H : ι → ℤ} (h : OddResidueClock.Step σ b 1 J H) (i : ι)
    (g : Guard σ b H i) (z : J (σ i) = 0) : J i = 0 ∧ H i = 0 := by
  obtain ⟨p, f⟩ := windows σ b h i z
  have hH := g p f
  refine ⟨?_, hH⟩
  have k := h i
  rw [z, hH] at k
  push_cast at k
  linarith

/-- Guards at every date carry one zero of the comparison around the cycle. -/
theorem propagate {J H : ι → ℤ} (h : OddResidueClock.Step σ b 1 J H)
    (g : ∀ i, Guard σ b H i) (cyc : ∀ i j, ∃ n : ℕ, (σ : ι → ι)^[n] i = j)
    (a : ι) (e : J a = 0) : (∀ i, J i = 0) ∧ (∀ i, H i = 0) := by
  have aux (i : ι) (n : ℕ) (z : J ((σ : ι → ι)^[n] i) = 0) : J i = 0 := by
    induction n generalizing i with
    | zero => exact z
    | succ n ih =>
      rw [Function.iterate_succ_apply] at z
      exact (vanish σ b h i (g i) (ih _ z)).1
  have all (i : ι) : J i = 0 := by
    obtain ⟨n, hn⟩ := cyc i a
    exact aux i n (by rw [hn, e])
  exact ⟨all, fun i => (vanish σ b h i (g i) (all _)).2⟩

theorem total_one (v : ι) : total σ b v 1 = b v := by
  simp [total]

theorem offset_one (G : ι → ℤ) (v : ι) : offset σ b G v 1 = G v := by
  show offset σ b G v (0 + 1) = G v
  rw [offset_succ]
  simp [offset_zero, total_zero]

theorem offset_two (G : ι → ℤ) (v : ι) :
    offset σ b G v 2 = 3 * G v + 2 ^ b v * G (σ v) := by
  show offset σ b G v (1 + 1) = _
  rw [offset_succ, offset_one, total_one]
  simp

/-- Binary pulses at `i`: the past test of length one, `3 ∣ H_i`, already suffices. -/
theorem guard_binary (fx fy fz fw : ι → ℤ) (i : ι)
    (bx : 1 ≤ fx i ∧ fx i ≤ 2) (byy : 1 ≤ fy i ∧ fy i ≤ 2)
    (bz : 1 ≤ fz i ∧ fz i ≤ 2) (bw : 1 ≤ fw i ∧ fw i ≤ 2) :
    Guard σ b (fun t => (fx t - fy t) - (fz t - fw t)) i := by
  intro past _
  have d := past i 1 (by simp)
  rw [offset_one, pow_one] at d
  dsimp only at d ⊢
  omega

/-- A triple of pulses at the dates `i-1, i, i+1`. -/
abbrev Letter := ℤ × ℤ × ℤ

/-- The ten rosters of the note (pulses `l m r`, with `l ≤ m ≤ 2r`). -/
def rosters : List (List Letter) :=
  [[(1,1,1), (1,1,2), (1,2,1), (1,2,2), (1,4,2)],
   [(1,1,1), (1,1,2), (1,2,1), (1,4,2), (2,2,2)],
   [(1,1,1), (1,1,2), (1,4,2), (2,2,1), (2,2,2)],
   [(1,1,1), (1,2,1), (1,2,2), (1,4,2), (2,2,2)],
   [(1,1,1), (1,2,1), (1,4,2), (2,2,1), (2,2,2)],
   [(1,1,1), (1,2,1), (1,4,2), (2,2,1), (2,4,2)],
   [(1,1,1), (1,2,1), (1,4,2), (2,2,2), (2,4,2)],
   [(1,1,1), (1,2,2), (1,4,2), (2,2,2), (2,4,2)],
   [(1,1,1), (1,2,2), (2,2,1), (2,4,2)],
   [(1,1,2), (1,2,2), (1,4,2), (2,2,1)]]

/-- The two middle-date tests force the middle entry of `A - B - C + D` to vanish. -/
def TripleTest (A B C D : Letter) : Prop :=
  (3 * (A.1 - B.1 - C.1 + D.1) + 2 * (A.2.1 - B.2.1 - C.2.1 + D.2.1)) % 9 = 0 →
  (A.2.2 - B.2.2 - C.2.2 + D.2.2) % 4 = 0 →
  A.2.1 - B.2.1 - C.2.1 + D.2.1 = 0

instance (A B C D : Letter) : Decidable (TripleTest A B C D) := by
  unfold TripleTest
  infer_instance

/-- Sufficiency of all ten rosters, by kernel reduction. -/
theorem roster_table : ∀ R ∈ rosters, ∀ A ∈ R, ∀ B ∈ R, ∀ C ∈ R, ∀ D ∈ R,
    TripleTest A B C D := by
  decide +kernel

/-- Clocks `1` before and `2` after the middle date `i`, and all four pulse triples in one
roster of the list: the guard holds at `i`. -/
theorem guard_roster (fx fy fz fw : ι → ℤ) (i : ι)
    (c₁ : b (σ.symm i) = 1) (c₂ : b (σ i) = 2) (R : List Letter) (hR : R ∈ rosters)
    (hx : (fx (σ.symm i), fx i, fx (σ i)) ∈ R) (hy : (fy (σ.symm i), fy i, fy (σ i)) ∈ R)
    (hz : (fz (σ.symm i), fz i, fz (σ i)) ∈ R) (hw : (fw (σ.symm i), fw i, fw (σ i)) ∈ R) :
    Guard σ b (fun t => (fx t - fy t) - (fz t - fw t)) i := by
  intro past future
  have d₁ := past (σ.symm i) 2 (by show σ (σ (σ.symm i)) = σ i; simp)
  have d₂ := future 1
  rw [offset_two, Equiv.apply_symm_apply, c₁] at d₁
  rw [offset_one, total_one, c₂] at d₂
  have t := roster_table R hR _ hx _ hy _ hz _ hw
  simp only [TripleTest] at t
  try dsimp only at t
  try dsimp only at d₁ d₂ ⊢
  norm_num at d₁ d₂
  omega

/-! ## No fixed enlargement covers every triple -/

/-- Clocks `1,2,1,2,2` at the dates `-3,…,1`. -/
def exB (t : ℤ) : ℕ := if t = -2 ∨ t = 0 ∨ t = 1 then 2 else 1

def exA (t : ℤ) : ℤ :=
  if t = -2 then 2 else if t = -1 then 2 else if t = 0 then 4 else if t = 1 then 2 else 1

def exBp (_ : ℤ) : ℤ := 1

def exC (t : ℤ) : ℤ := if t = -3 then 2 else if t = -2 then 2 else if t = 1 then 2 else 1

def exD (t : ℤ) : ℤ := if t = -3 then 2 else if t = -2 then 2 else 1

/-- The comparison `A + B - C - D`, a difference of the ordered pair differences
`A - C` and `D - B`. -/
def exH (t : ℤ) : ℤ := (exA t - exC t) - (exD t - exBp t)

def exJ (t : ℤ) : ℤ := if -2 ≤ t ∧ t ≤ 0 then -1 else 0

theorem ex_step : OddResidueClock.Step (Equiv.addRight (1 : ℤ)) exB 1 exJ exH := by
  intro t
  simp only [Equiv.coe_addRight, Nat.cast_one, one_mul]
  by_cases hin : -3 ≤ t ∧ t ≤ 1
  · obtain ⟨h₁, h₂⟩ := hin
    interval_cases t <;> norm_num [exB, exA, exBp, exC, exD, exH, exJ]
  · have e₁ : exJ t = 0 := by unfold exJ; split_ifs <;> omega
    have e₂ : exJ (t + 1) = 0 := by unfold exJ; split_ifs <;> omega
    have e₃ : exH t = 0 := by
      unfold exH exA exBp exC exD
      split_ifs <;> omega
    rw [e₁, e₂, e₃]
    ring

/-- Every past and future window test at date 0 holds, yet `H_0 = 3`. -/
theorem example_not_guard : ¬ Guard (Equiv.addRight (1 : ℤ)) exB exH 0 := by
  intro g
  obtain ⟨p, f⟩ := windows (Equiv.addRight (1 : ℤ)) exB ex_step 0 (by simp [exJ])
  have := g p f
  simp [exH, exA, exBp, exC, exD] at this

#print axioms offset_eq_sum
#print axioms transfer
#print axioms vanish
#print axioms propagate
#print axioms guard_binary
#print axioms roster_table
#print axioms guard_roster
#print axioms example_not_guard

end CollatzConjecture.Community.ClockGuard
