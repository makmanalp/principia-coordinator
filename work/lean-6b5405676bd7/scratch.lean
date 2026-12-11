import Collatz.Community.Ledger.OriginalSparseUnpricedSources

/-! Sharp row 18717: the four live odd adjacent exits.

Formalizes the corrected classification of n-aee4b74f01 (part
"Classify the four live odd adjacent exits on sharp row 18717", asked for by
@kelvinleung). On the row, `n = 113994523+107495424*t`,
`B = 22412235390346+21134460321792*t = 196608*n+212362`, the source iterate
`g0 = T^[14] n = 410843669+3^18*t` and the upper iterate
`T^[30] (9*B-1) = g0-1` are adjacent. An even phase `2 mod 4` keeps both arms
adjacent through two more steps and contracts `g-2` by `3/4`; a phase `0 mod 4`
sends the source below `n` two steps later; a fourth even phase sends it below
`n` at clock 21. All clocks used are at most 22, which is below `Nat.size n`.
So every full-horizon live source exits at an odd synchronized pair
`(T^[14+2*i] n, T^[30+2*i] (9*B-1))`, `i ≤ 3`, differing by exactly one, with
`v2(g0-2) = 2*i` and affine gain `3^(10+i)/2^(14+2*i)`.
Only local two-step lemmas are used; no general merge word is formalized here.
-/
namespace CollatzConjecture.SharpRow18717OddExits

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport

/-- The source on sharp row 18717. -/
def rowSource (t : ℕ) : ℕ := 113994523+107495424*t
/-- The physical parent on sharp row 18717. -/
def rowParent (t : ℕ) : ℕ := 22412235390346+21134460321792*t

theorem rowParent_eq (t : ℕ) : rowParent t = 196608*rowSource t+212362 := by
  unfold rowParent rowSource
  ring

theorem source_fourteen (t : ℕ) :
    shortcutStep^[14] (rowSource t) = 410843669+3^18*t := by
  rw [show rowSource t = 113994523+2^14*(6561*t) by
    unfold rowSource
    ring, shortcutIterate_add_pow]
  rw [show shortcutStep^[14] 113994523 = 410843669 by decide +kernel,
    show shortcutSlope 14 113994523 = 59049 by decide +kernel]
  ring

theorem upper_thirty (t : ℕ) :
    shortcutStep^[30] (9*rowParent t-1) = 410843668+3^18*t := by
  rw [show 9*rowParent t-1 = 201710118513113+2^30*(3^11*t) by
    unfold rowParent
    rw [show (2:ℕ)^30*(3^11*t) = 190210142896128*t by ring]
    omega, shortcutIterate_add_pow]
  rw [show shortcutStep^[30] 201710118513113 = 410843668 by decide +kernel,
    show shortcutSlope 30 201710118513113 = 2187 by decide +kernel]
  ring

theorem two_two (m : ℕ) : shortcutStep^[2] (2+4*m) = 2+3*m := by
  rw [show 2+4*m = 2+2^2*m by norm_num, shortcutIterate_add_pow,
    show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]

theorem two_one (m : ℕ) : shortcutStep^[2] (1+4*m) = 1+3*m := by
  rw [show 1+4*m = 1+2^2*m by norm_num, shortcutIterate_add_pow,
    show shortcutStep^[2] 1 = 1 by decide, show shortcutSlope 2 1 = 3 by decide]

theorem two_zero (m : ℕ) : shortcutStep^[2] (4*m) = m := by
  rw [show 4*m = 0+2^2*m by norm_num, shortcutIterate_add_pow,
    show shortcutStep^[2] 0 = 0 by decide, show shortcutSlope 2 0 = 1 by decide]
  ring

theorem one_zero (m : ℕ) : shortcutStep^[1] (2*m) = m := by
  rw [show 2*m = 0+2^1*m by norm_num, shortcutIterate_add_pow,
    show shortcutStep^[1] 0 = 0 by decide, show shortcutSlope 1 0 = 1 by decide]
  ring

/-- An even phase `2 mod 4` keeps an adjacent pair adjacent for two steps. -/
theorem advance {a b : ℕ} (adj : b+1 = a) (h : a%4 = 2) :
    shortcutStep^[2] b+1 = shortcutStep^[2] a ∧ 4*shortcutStep^[2] a = 3*a+2 := by
  obtain ⟨m, rfl⟩ : ∃ m, a = 2+4*m := ⟨a/4, by omega⟩
  obtain rfl : b = 1+4*m := by omega
  rw [two_two, two_one]
  omega

theorem quarter {a : ℕ} (h : a%4 = 0) : 4*shortcutStep^[2] a = a := by
  obtain ⟨m, rfl⟩ : ∃ m, a = 4*m := ⟨a/4, by omega⟩
  rw [two_zero]

theorem half {a : ℕ} (h : a%2 = 0) : 2*shortcutStep^[1] a = a := by
  obtain ⟨m, rfl⟩ : ∃ m, a = 2*m := ⟨a/2, by omega⟩
  rw [one_zero]

/-- A false bounded descent test excludes every clock within its fuel. -/
theorem no_drop_of_live {n : ℕ} : ∀ f x j, drops n f x = false → j ≤ f →
    ¬ (0 < shortcutStep^[j] x ∧ shortcutStep^[j] x < n) := by
  intro f
  induction f with
  | zero =>
    intro x j h hj
    obtain rfl : j = 0 := by omega
    simp only [drops, decide_eq_false_iff_not] at h
    simpa using h
  | succ f ih =>
    intro x j h hj
    simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      exact ih (shortcutStep x) j h.2 (by omega)

theorem size_large (t : ℕ) : 22 < (rowSource t).size := by
  by_contra small
  have h := Nat.size_le.mp (show (rowSource t).size ≤ 22 by omega)
  have p : (2:ℕ)^22 = 4194304 := by norm_num
  unfold rowSource at h
  omega

/-- The odd exit at stage `i`: the synchronized pair is adjacent, the source
point is odd, `v2(g0-2) = 2*i`, and the affine gain is `3^(10+i)/2^(14+2*i)`. -/
def OddExit (t i : ℕ) : Prop :=
  Odd (shortcutStep^[14+2*i] (rowSource t)) ∧
  shortcutStep^[30+2*i] (9*rowParent t-1)+1 = shortcutStep^[14+2*i] (rowSource t) ∧
  2^(2*i) ∣ shortcutStep^[14] (rowSource t)-2 ∧
  ¬ 2^(2*i+1) ∣ shortcutStep^[14] (rowSource t)-2 ∧
  2^(14+2*i)*shortcutStep^[14+2*i] (rowSource t) =
    3^(10+i)*rowSource t+(51501*3^i+2^(15+2*i))

theorem s16 (x : ℕ) : shortcutStep^[16] x = shortcutStep^[2] (shortcutStep^[14] x) := by
  rw [show (16:ℕ) = 2+14 from rfl, iterate_add_apply]
theorem s18 (x : ℕ) : shortcutStep^[18] x = shortcutStep^[2] (shortcutStep^[16] x) := by
  rw [show (18:ℕ) = 2+16 from rfl, iterate_add_apply]
theorem s20 (x : ℕ) : shortcutStep^[20] x = shortcutStep^[2] (shortcutStep^[18] x) := by
  rw [show (20:ℕ) = 2+18 from rfl, iterate_add_apply]
theorem s22 (x : ℕ) : shortcutStep^[22] x = shortcutStep^[2] (shortcutStep^[20] x) := by
  rw [show (22:ℕ) = 2+20 from rfl, iterate_add_apply]
theorem s21 (x : ℕ) : shortcutStep^[21] x = shortcutStep^[1] (shortcutStep^[20] x) := by
  rw [show (21:ℕ) = 1+20 from rfl, iterate_add_apply]
theorem s32 (x : ℕ) : shortcutStep^[32] x = shortcutStep^[2] (shortcutStep^[30] x) := by
  rw [show (32:ℕ) = 2+30 from rfl, iterate_add_apply]
theorem s34 (x : ℕ) : shortcutStep^[34] x = shortcutStep^[2] (shortcutStep^[32] x) := by
  rw [show (34:ℕ) = 2+32 from rfl, iterate_add_apply]
theorem s36 (x : ℕ) : shortcutStep^[36] x = shortcutStep^[2] (shortcutStep^[34] x) := by
  rw [show (36:ℕ) = 2+34 from rfl, iterate_add_apply]

/-- Unconditional classification on the whole row: the source descends below
`n` at some clock at most 22, or it exits at one of four odd adjacent pairs. -/
theorem drop_or_oddExit (t : ℕ) :
    (∃ j ≤ 22, 0 < shortcutStep^[j] (rowSource t) ∧
        shortcutStep^[j] (rowSource t) < rowSource t) ∨
      ∃ i ≤ 3, OddExit t i := by
  have hn : rowSource t = 113994523+107495424*t := rfl
  have e0 := source_fourteen t
  have u0 := upper_thirty t
  rw [show (3:ℕ)^18 = 387420489 by norm_num] at e0 u0
  have a0 : shortcutStep^[30] (9*rowParent t-1)+1 = shortcutStep^[14] (rowSource t) := by
    omega
  rcases (show shortcutStep^[14] (rowSource t)%2 = 1 ∨ shortcutStep^[14] (rowSource t)%4 = 0 ∨
      shortcutStep^[14] (rowSource t)%4 = 2 by omega) with h0 | h0 | h0
  · right
    refine ⟨0, by norm_num, ?_⟩
    show Odd (shortcutStep^[14] (rowSource t)) ∧
      shortcutStep^[30] (9*rowParent t-1)+1 = shortcutStep^[14] (rowSource t) ∧
      2^0 ∣ shortcutStep^[14] (rowSource t)-2 ∧ ¬ 2^1 ∣ shortcutStep^[14] (rowSource t)-2 ∧
      2^14*shortcutStep^[14] (rowSource t) = 3^10*rowSource t+(51501*3^0+2^15)
    refine ⟨Nat.odd_iff.mpr h0, a0, by norm_num, ?_, ?_⟩
    · norm_num
      omega
    · norm_num
      omega
  · left
    have q : 4*shortcutStep^[16] (rowSource t) = shortcutStep^[14] (rowSource t) := by
      rw [s16]
      exact quarter h0
    refine ⟨16, by norm_num, ?_, ?_⟩ <;> omega
  -- second stage
  obtain ⟨a1, f1⟩ := advance a0 h0
  rw [← s32, ← s16] at a1
  rw [← s16] at f1
  rcases (show shortcutStep^[16] (rowSource t)%2 = 1 ∨ shortcutStep^[16] (rowSource t)%4 = 0 ∨
      shortcutStep^[16] (rowSource t)%4 = 2 by omega) with h1 | h1 | h1
  · right
    refine ⟨1, by norm_num, ?_⟩
    show Odd (shortcutStep^[16] (rowSource t)) ∧
      shortcutStep^[32] (9*rowParent t-1)+1 = shortcutStep^[16] (rowSource t) ∧
      2^2 ∣ shortcutStep^[14] (rowSource t)-2 ∧ ¬ 2^3 ∣ shortcutStep^[14] (rowSource t)-2 ∧
      2^16*shortcutStep^[16] (rowSource t) = 3^11*rowSource t+(51501*3^1+2^17)
    refine ⟨Nat.odd_iff.mpr h1, a1, ?_, ?_, ?_⟩
    · norm_num
      omega
    · norm_num
      omega
    · norm_num
      omega
  · left
    have q : 4*shortcutStep^[18] (rowSource t) = shortcutStep^[16] (rowSource t) := by
      rw [s18]
      exact quarter h1
    refine ⟨18, by norm_num, ?_, ?_⟩ <;> omega
  -- third stage
  obtain ⟨a2, f2⟩ := advance a1 h1
  rw [← s34, ← s18] at a2
  rw [← s18] at f2
  rcases (show shortcutStep^[18] (rowSource t)%2 = 1 ∨ shortcutStep^[18] (rowSource t)%4 = 0 ∨
      shortcutStep^[18] (rowSource t)%4 = 2 by omega) with h2 | h2 | h2
  · right
    refine ⟨2, by norm_num, ?_⟩
    show Odd (shortcutStep^[18] (rowSource t)) ∧
      shortcutStep^[34] (9*rowParent t-1)+1 = shortcutStep^[18] (rowSource t) ∧
      2^4 ∣ shortcutStep^[14] (rowSource t)-2 ∧ ¬ 2^5 ∣ shortcutStep^[14] (rowSource t)-2 ∧
      2^18*shortcutStep^[18] (rowSource t) = 3^12*rowSource t+(51501*3^2+2^19)
    refine ⟨Nat.odd_iff.mpr h2, a2, ?_, ?_, ?_⟩
    · norm_num
      omega
    · norm_num
      omega
    · norm_num
      omega
  · left
    have q : 4*shortcutStep^[20] (rowSource t) = shortcutStep^[18] (rowSource t) := by
      rw [s20]
      exact quarter h2
    refine ⟨20, by norm_num, ?_, ?_⟩ <;> omega
  -- fourth stage
  obtain ⟨a3, f3⟩ := advance a2 h2
  rw [← s36, ← s20] at a3
  rw [← s20] at f3
  rcases (show shortcutStep^[20] (rowSource t)%2 = 1 ∨ shortcutStep^[20] (rowSource t)%4 = 0 ∨
      shortcutStep^[20] (rowSource t)%4 = 2 by omega) with h3 | h3 | h3
  · right
    refine ⟨3, by norm_num, ?_⟩
    show Odd (shortcutStep^[20] (rowSource t)) ∧
      shortcutStep^[36] (9*rowParent t-1)+1 = shortcutStep^[20] (rowSource t) ∧
      2^6 ∣ shortcutStep^[14] (rowSource t)-2 ∧ ¬ 2^7 ∣ shortcutStep^[14] (rowSource t)-2 ∧
      2^20*shortcutStep^[20] (rowSource t) = 3^13*rowSource t+(51501*3^3+2^21)
    refine ⟨Nat.odd_iff.mpr h3, a3, ?_, ?_, ?_⟩
    · norm_num
      omega
    · norm_num
      omega
    · norm_num
      omega
  · left
    have q : 4*shortcutStep^[22] (rowSource t) = shortcutStep^[20] (rowSource t) := by
      rw [s22]
      exact quarter h3
    refine ⟨22, by norm_num, ?_, ?_⟩ <;> omega
  · left
    have q : 2*shortcutStep^[21] (rowSource t) = shortcutStep^[20] (rowSource t) := by
      rw [s21]
      exact half (by omega)
    refine ⟨21, by norm_num, ?_, ?_⟩ <;> omega

/-- Every full-horizon live source on sharp row 18717 exits at one of the four
odd synchronized adjacent pairs `(T^[14+2*i] n, T^[30+2*i] (9*B-1))`, `i ≤ 3`. -/
theorem live_oddExit (t : ℕ)
    (live : drops (rowSource t) (rowSource t).size (rowSource t) = false) :
    ∃ i ≤ 3, OddExit t i := by
  rcases drop_or_oddExit t with ⟨j, hj, pos, lt⟩ | exit
  · exact absurd ⟨pos, lt⟩
      (no_drop_of_live _ _ j live (by have := size_large t; omega))
  · exact exit

#print axioms rowParent_eq
#print axioms drop_or_oddExit
#print axioms live_oddExit

end CollatzConjecture.SharpRow18717OddExits

namespace CollatzConjecture.SharpRow18717UnmergedPaid

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open OriginalSparseFirstFailure (Sparse upper)
open OneFamilyResidual (StepOn)
open SharpRow18717OddExits (rowSource rowParent OddExit live_oddExit)

/-- Both arms of a sparse parent meet positive representatives priced by the
original wallet `196609*y ≤ B`. Then the original comparison holds under the
original `Below`. -/
theorem stepOn_of_paid_arms {F : ℕ → Prop}
    (paths : ∀ B, 0 < B → Sparse B → F B →
      (∃ y j k, 0 < y ∧ 196609*y ≤ B ∧ shortcutStep^[j] B = shortcutStep^[k] y) ∧
      (∃ y j k, 0 < y ∧ 196609*y ≤ B ∧ shortcutStep^[j] (upper B) = shortcutStep^[k] y)) :
    StepOn F := by
  intro P hp B pB sB mem below
  obtain ⟨⟨y, j, k, py, fee, meet⟩, ⟨z, j', k', pz, fee', meet'⟩⟩ := paths B pB sB mem
  have rankB : OneFamilyChainEndToEnd.V B = B := rank_at_sparse sB
  have lo := TriplingR3NativeAdapter.labels hp j B
  have lo' := TriplingR3NativeAdapter.labels hp k y
  have hi := TriplingR3NativeAdapter.labels hp j' (upper B)
  have hi' := TriplingR3NativeAdapter.labels hp k' z
  rw [meet] at lo
  rw [meet'] at hi
  have cash : 196609*y ≤ OneFamilyChainEndToEnd.V B := by rw [rankB]; exact fee
  have cash' : 196609*z ≤ OneFamilyChainEndToEnd.V B := by rw [rankB]; exact fee'
  have py1 := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds hp below py cash
  have pz1 := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds hp below pz cash'
  exact (lo.trans (lo'.symm.trans py1)).trans (hi.trans (hi'.symm.trans pz1)).symm

theorem step_odd (x : ℕ) : shortcutStep^[1] (1+2*x) = 2+3*x := by
  rw [show 1+2*x = 1+2^1*x by norm_num, shortcutIterate_add_pow,
    show shortcutStep^[1] 1 = 2 by decide, show shortcutSlope 1 1 = 3 by decide]

theorem step_even (m : ℕ) : shortcutStep^[1] (2*m) = m := by
  rw [show 2*m = 0+2^1*m by norm_num, shortcutIterate_add_pow,
    show shortcutStep^[1] 0 = 0 by decide, show shortcutSlope 1 0 = 1 by decide]
  ring

theorem step_quarter (m : ℕ) : shortcutStep^[2] (4*m) = m := by
  rw [show 4*m = 0+2^2*m by norm_num, shortcutIterate_add_pow,
    show shortcutStep^[2] 0 = 0 by decide, show shortcutSlope 2 0 = 1 by decide]
  ring

/-- A run of odd shortcuts: `2^j*m-1 ↦ 3^j*m-1`. -/
theorem odd_run : ∀ j m, 0 < m → shortcutStep^[j] (2^j*m-1) = 3^j*m-1 := by
  intro j
  induction j with
  | zero => intro m _; simp
  | succ j ih =>
    intro m pm
    have p2 : 0 < 2^j*m := Nat.mul_pos (Nat.pow_pos (by norm_num)) pm
    rw [iterate_add_apply shortcutStep j 1,
      show 2^(j+1)*m-1 = 1+2*(2^j*m-1) by
        rw [show 2^(j+1)*m = 2*(2^j*m) by ring]; omega, step_odd,
      show 2+3*(2^j*m-1) = 2^j*(3*m)-1 by
        rw [show 2^j*(3*m) = 3*(2^j*m) by ring]; omega,
      ih (3*m) (by omega), pow_succ, Nat.mul_assoc]

/-- The unmerged odd orientation (n-12e9789c3b). For odd `g` with
`g+1 = 2^k*q`, `q` odd, and `Y = 3^(k-1)*q ≡ 1 mod 4`, the upper companion
`g-1` reaches `a = (Y-1)/4` after `k+2` shortcuts, and a positive
representative `y` with `4*y ≤ g` reaches the same point: `y = (g-3)/4` after
`k` shortcuts when `k ≥ 3` (odd run then `EO`), and `y = a` when `k ≤ 2`. -/
theorem unmerged_pay {g k q : ℕ} (hk : 1 ≤ k) (hq : q%2 = 1) (hg : g+1 = 2^k*q)
    (hY : (3^(k-1)*q)%4 = 1) (big : 5 ≤ g) :
    ∃ y m, 0 < y ∧ 4*y ≤ g ∧ shortcutStep^[m] y = shortcutStep^[k+2] (g-1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [show j+1-1 = j by omega] at hY
  have pq : 0 < q := by omega
  -- the upper path
  have up : shortcutStep^[j+1+2] (g-1) = (3^j*q-1)/4 := by
    have M : g-1 = 2*(2^j*q-1) := by
      rw [show 2^(j+1)*q = 2*(2^j*q) by ring] at hg; omega
    have Mp : 0 < 2^j*q := Nat.mul_pos (Nat.pow_pos (by norm_num)) pq
    rw [show j+1+2 = 2+(j+1) by omega, iterate_add_apply shortcutStep 2 (j+1),
      iterate_add_apply shortcutStep j 1, M, step_even, odd_run j q pq]
    have Yp : 0 < 3^j*q := Nat.mul_pos (Nat.pow_pos (by norm_num)) pq
    rw [show 3^j*q-1 = 4*((3^j*q-1)/4) by omega, step_quarter]
    omega
  rw [up]
  rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with rfl | rfl | hj
  · rw [show (2:ℕ)^(0+1) = 2 by norm_num] at hg
    rw [pow_zero, one_mul] at hY ⊢
    exact ⟨(q-1)/4, 0, by omega, by omega, rfl⟩
  · rw [show (2:ℕ)^(1+1) = 4 by norm_num] at hg
    rw [pow_one] at hY ⊢
    exact ⟨(3*q-1)/4, 0, by omega, by omega, rfl⟩
  · obtain ⟨i, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
    have P2 : 2 ≤ 2^(i+1)*q := by
      have : 2 ≤ 2^(i+1) := by
        calc 2 = 2^1 := by norm_num
          _ ≤ 2^(i+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2 ≤ 2^(i+1) := this
        _ ≤ 2^(i+1)*q := Nat.le_mul_of_pos_right _ pq
    have Rp : 0 < 3^(i+1)*q := Nat.mul_pos (Nat.pow_pos (by norm_num)) pq
    have eP : 2^(i+2+1)*q = 4*(2^(i+1)*q) := by ring
    have eR : 3^(i+2)*q = 3*(3^(i+1)*q) := by ring
    rw [eP] at hg
    rw [eR] at hY ⊢
    refine ⟨2^(i+1)*q-1, 2+(i+1), by omega, by omega, ?_⟩
    rw [iterate_add_apply shortcutStep 2 (i+1), odd_run (i+1) q pq]
    generalize 3^(i+1)*q = R at Rp hY ⊢
    obtain ⟨b, hb⟩ : ∃ b, R-1 = 2*(1+2*b) := ⟨(R-3)/4, by omega⟩
    rw [hb, show shortcutStep^[2] (2*(1+2*b)) =
        shortcutStep^[1] (shortcutStep^[1] (2*(1+2*b))) from iterate_add_apply shortcutStep 1 1 _,
      step_even, step_odd]
    omega

/-- The literal lower arm of the row parent pays at clock 29. -/
theorem lower_twentynine (t : ℕ) :
    shortcutStep^[29] (rowParent t) = 91298593+86093442*t := by
  rw [show rowParent t = 22412235390346+2^29*(39366*t) by
    unfold rowParent
    rw [show (2:ℕ)^29*(39366*t) = 21134460321792*t by ring], shortcutIterate_add_pow]
  rw [show shortcutStep^[29] 22412235390346 = 91298593 by decide +kernel,
    show shortcutSlope 29 22412235390346 = 2187 by decide +kernel]
  ring

theorem lower_fee (t : ℕ) : 196609*(91298593+86093442*t) ≤ rowParent t := by
  unfold rowParent
  omega

/-- The unmerged orientation at exit `i`: `g+1 = 2^k*q`, `q` odd, and
`3^(k-1)*q ≡ 1 mod 4`, where `g = T^[14+2*i] n`. -/
def Unmerged (t i : ℕ) : Prop :=
  ∃ k q, q%2 = 1 ∧ shortcutStep^[14+2*i] (rowSource t)+1 = 2^k*q ∧ (3^(k-1)*q)%4 = 1

/-- Every odd exit is at least 5 and fits the original wallet: `196609*g ≤ 4*B`. -/
theorem exit_bound {t i g : ℕ} (hi : i ≤ 3)
    (aff : 2^(14+2*i)*g = 3^(10+i)*rowSource t+(51501*3^i+2^(15+2*i))) :
    5 ≤ g ∧ 196609*g ≤ 4*rowParent t := by
  unfold rowSource at aff
  unfold rowParent
  interval_cases i <;> norm_num at aff <;> omega

/-- Both arms of a row parent in the unmerged orientation reach positive
representatives priced by the original wallet. -/
theorem row_paid {t i : ℕ} (hi : i ≤ 3) (ex : OddExit t i) (um : Unmerged t i) :
    (∃ y j k, 0 < y ∧ 196609*y ≤ rowParent t ∧
        shortcutStep^[j] (rowParent t) = shortcutStep^[k] y) ∧
      (∃ y j k, 0 < y ∧ 196609*y ≤ rowParent t ∧
        shortcutStep^[j] (upper (rowParent t)) = shortcutStep^[k] y) := by
  obtain ⟨odd, adj, _, _, aff⟩ := ex
  obtain ⟨k, q, hq, hg, hY⟩ := um
  obtain ⟨big, fee⟩ := exit_bound hi aff
  generalize shortcutStep^[14+2*i] (rowSource t) = g at odd adj big fee hg
  obtain ⟨r, hr⟩ := odd
  have hk : 1 ≤ k := by
    by_contra h0
    obtain rfl : k = 0 := by omega
    rw [pow_zero, one_mul] at hg
    omega
  obtain ⟨y, m, py, small, meet⟩ := unmerged_pay hk hq hg hY big
  refine ⟨⟨91298593+86093442*t, 29, 0, by omega, lower_fee t, lower_twentynine t⟩,
    ⟨y, k+2+(30+2*i), m, py, by omega, ?_⟩⟩
  rw [iterate_add_apply, show upper (rowParent t) = 9*rowParent t-1 from rfl,
    show shortcutStep^[30+2*i] (9*rowParent t-1) = g-1 by omega, meet]

/-- Row parents exiting in the unmerged odd orientation. -/
def UnmergedExit (B : ℕ) : Prop :=
  ∃ t, B = rowParent t ∧ ∃ i ≤ 3, OddExit t i ∧ Unmerged t i

/-- Literal original `StepOn` on the unmerged odd orientation, with no label of
the source assumed. -/
theorem stepOn_unmergedExit : StepOn UnmergedExit := by
  apply stepOn_of_paid_arms
  intro B _ _ ⟨t, hB, i, hi, ex, um⟩
  subst hB
  exact row_paid hi ex um

/-- Every actual live row-18717 parent whose (unique) odd exit is in the
unmerged orientation. -/
def LiveUnmerged (B : ℕ) : Prop :=
  ∃ t, B = rowParent t ∧ drops (rowSource t) (rowSource t).size (rowSource t) = false ∧
    ∀ i ≤ 3, OddExit t i → Unmerged t i

theorem stepOn_liveUnmerged : StepOn LiveUnmerged := by
  apply stepOn_of_paid_arms
  intro B _ _ ⟨t, hB, live, orient⟩
  subst hB
  obtain ⟨i, hi, ex⟩ := live_oddExit t live
  exact row_paid hi ex (orient i hi ex)

/-- Merged orientation: if the odd exit `g` and its upper companion `g-1`
meet ordinarily, then under the original `Below` the comparison at the row
parent is exactly `P n ↔ P 1` (the lower arm pays). -/
theorem merged_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {t i : ℕ}
    (sB : Sparse (rowParent t))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (rowParent t))
    (ex : OddExit t i)
    (merge : ∃ a b, shortcutStep^[a] (shortcutStep^[14+2*i] (rowSource t)) =
      shortcutStep^[b] (shortcutStep^[14+2*i] (rowSource t)-1)) :
    Q P (rowParent t) ↔ (P (rowSource t) ↔ P 1) := by
  obtain ⟨_, adj, _, _, _⟩ := ex
  obtain ⟨a, b, mt⟩ := merge
  have rankB : OneFamilyChainEndToEnd.V (rowParent t) = rowParent t := rank_at_sparse sB
  have lo := (TriplingR3NativeAdapter.labels hp 29 (rowParent t))
  rw [lower_twentynine] at lo
  have pay := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds hp below
    (show 0 < 91298593+86093442*t by omega) (by rw [rankB]; exact lower_fee t)
  have low : P (rowParent t) ↔ P 1 := lo.trans pay
  have up : P (9*rowParent t-1) ↔ P (shortcutStep^[14+2*i] (rowSource t)-1) := by
    have h := TriplingR3NativeAdapter.labels hp (30+2*i) (9*rowParent t-1)
    rwa [show shortcutStep^[30+2*i] (9*rowParent t-1) =
      shortcutStep^[14+2*i] (rowSource t)-1 by omega] at h
  have m1 := TriplingR3NativeAdapter.labels hp a (shortcutStep^[14+2*i] (rowSource t))
  have m2 := TriplingR3NativeAdapter.labels hp b (shortcutStep^[14+2*i] (rowSource t)-1)
  have src := TriplingR3NativeAdapter.labels hp (14+2*i) (rowSource t)
  rw [mt] at m1
  have upn : P (9*rowParent t-1) ↔ P (rowSource t) :=
    up.trans (m2.trans (m1.symm.trans src.symm))
  show (P (rowParent t) ↔ P (9*rowParent t-1)) ↔ _
  rw [low, upn]
  exact Iff.comm

/-- On any live row parent, a source label paid at the original `Below`
(for example by a positive representative in the source wallet) together with
an ordinary merge at the odd exit in the merged orientation gives the original
comparison; the unmerged orientation needs nothing. -/
theorem q_of_live {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {t : ℕ}
    (sB : Sparse (rowParent t))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (rowParent t))
    (live : drops (rowSource t) (rowSource t).size (rowSource t) = false)
    (orient : ∀ i ≤ 3, OddExit t i → Unmerged t i ∨
      ∃ a b, shortcutStep^[a] (shortcutStep^[14+2*i] (rowSource t)) =
        shortcutStep^[b] (shortcutStep^[14+2*i] (rowSource t)-1))
    (source : P (rowSource t) ↔ P 1) :
    Q P (rowParent t) := by
  obtain ⟨i, hi, ex⟩ := live_oddExit t live
  rcases orient i hi ex with um | merge
  · exact stepOn_unmergedExit P hp (rowParent t)
      (by unfold rowParent; omega) sB ⟨t, rfl, i, hi, ex, um⟩ below
  · exact (merged_iff hp sB below ex merge).mpr source

/-- Refinement form of `StepOn`: live row parents whose merged-orientation exit
merges ordinarily and whose source has a positive representative in the
original source wallet. -/
def PaidSourceRefinement (B : ℕ) : Prop :=
  ∃ t, B = rowParent t ∧ drops (rowSource t) (rowSource t).size (rowSource t) = false ∧
    (∀ i ≤ 3, OddExit t i → Unmerged t i ∨
      ∃ a b, shortcutStep^[a] (shortcutStep^[14+2*i] (rowSource t)) =
        shortcutStep^[b] (shortcutStep^[14+2*i] (rowSource t)-1)) ∧
    ∃ y j k, 0 < y ∧ OriginalSparseSourceWallet.SourceWallet (rowParent t) y ∧
      shortcutStep^[j] (rowSource t) = shortcutStep^[k] y

theorem stepOn_paidSourceRefinement : StepOn PaidSourceRefinement := by
  intro P hp B _ sB ⟨t, hB, live, orient, y, j, k, py, wallet, meet⟩ below
  subst hB
  have s1 := TriplingR3NativeAdapter.labels hp j (rowSource t)
  have s2 := TriplingR3NativeAdapter.labels hp k y
  rw [meet] at s1
  exact q_of_live hp sB below live orient
    (s1.trans (s2.symm.trans
      (OriginalSparseSourceWallet.label_of_sourceWallet hp sB below py wallet)))

#print axioms stepOn_of_paid_arms
#print axioms unmerged_pay
#print axioms stepOn_unmergedExit
#print axioms stepOn_liveUnmerged
#print axioms merged_iff
#print axioms stepOn_paidSourceRefinement

end CollatzConjecture.SharpRow18717UnmergedPaid
