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

/-! Pure arithmetic steps, stated over plain variables so that `omega` never
compares iterate terms. -/

theorem trich (x : ℕ) : x%2 = 1 ∨ x%4 = 0 ∨ x%4 = 2 := by omega

theorem ar_half {x : ℕ} (h : x%4 = 2) : x%2 = 0 := by omega

theorem ar_base (t g0 u : ℕ) (e0 : g0 = 410843669+387420489*t) (u0 : u = 410843668+387420489*t) :
    u+1 = g0 := by omega

theorem ar16 (t g0 x : ℕ) (e0 : g0 = 410843669+387420489*t) (q : 4*x = g0) :
    0 < x ∧ x < (113994523+107495424*t) := by
  constructor <;> linarith

theorem ar18 (t g0 g1 x : ℕ) (e0 : g0 = 410843669+387420489*t) (f1 : 4*g1 = 3*g0+2) (q : 4*x = g1) :
    0 < x ∧ x < (113994523+107495424*t) := by
  constructor <;> linarith

theorem ar20 (t g0 g1 g2 x : ℕ) (e0 : g0 = 410843669+387420489*t) (f1 : 4*g1 = 3*g0+2) (f2 : 4*g2 = 3*g1+2)
    (q : 4*x = g2) : 0 < x ∧ x < (113994523+107495424*t) := by
  constructor <;> linarith

theorem ar22 (t g0 g1 g2 g3 x : ℕ) (e0 : g0 = 410843669+387420489*t) (f1 : 4*g1 = 3*g0+2) (f2 : 4*g2 = 3*g1+2)
    (f3 : 4*g3 = 3*g2+2) (q : 4*x = g3) : 0 < x ∧ x < (113994523+107495424*t) := by
  constructor <;> linarith

theorem ar21 (t g0 g1 g2 g3 x : ℕ) (e0 : g0 = 410843669+387420489*t) (f1 : 4*g1 = 3*g0+2) (f2 : 4*g2 = 3*g1+2)
    (f3 : 4*g3 = 3*g2+2) (q : 2*x = g3) : 0 < x ∧ x < (113994523+107495424*t) := by
  constructor <;> linarith

theorem big0 (t g0 : ℕ) (e0 : g0 = 410843669+387420489*t) : 2 < g0 := by omega

theorem dv0 (g0 : ℕ) (hg : 2 < g0) (h0 : g0%2 = 1) : 1 ∣ g0-2 ∧ ¬ 2 ∣ g0-2 :=
  ⟨one_dvd _, by omega⟩

theorem dv1 (g0 g1 : ℕ) (h0 : g0%4 = 2) (f1 : 4*g1 = 3*g0+2) (h1 : g1%2 = 1) :
    4 ∣ g0-2 ∧ ¬ 8 ∣ g0-2 := by omega

theorem dv2 (g0 g1 g2 : ℕ) (h0 : g0%4 = 2) (f1 : 4*g1 = 3*g0+2) (h1 : g1%4 = 2)
    (f2 : 4*g2 = 3*g1+2) (h2 : g2%2 = 1) : 16 ∣ g0-2 ∧ ¬ 32 ∣ g0-2 := by omega

theorem dv3 (g0 g1 g2 g3 : ℕ) (h0 : g0%4 = 2) (f1 : 4*g1 = 3*g0+2) (h1 : g1%4 = 2)
    (f2 : 4*g2 = 3*g1+2) (h2 : g2%4 = 2) (f3 : 4*g3 = 3*g2+2) (h3 : g3%2 = 1) :
    64 ∣ g0-2 ∧ ¬ 128 ∣ g0-2 := by omega

theorem af0 (t g0 : ℕ) (e0 : g0 = 410843669+387420489*t) : 16384*g0 = 59049*(113994523+107495424*t)+84269 := by
  subst e0
  ring

theorem af1 (t g0 g1 : ℕ) (e0 : g0 = 410843669+387420489*t) (f1 : 4*g1 = 3*g0+2) :
    65536*g1 = 177147*(113994523+107495424*t)+285575 := by
  linarith

theorem af2 (t g0 g1 g2 : ℕ) (e0 : g0 = 410843669+387420489*t) (f1 : 4*g1 = 3*g0+2) (f2 : 4*g2 = 3*g1+2) :
    262144*g2 = 531441*(113994523+107495424*t)+987797 := by
  linarith

theorem af3 (t g0 g1 g2 g3 : ℕ) (e0 : g0 = 410843669+387420489*t) (f1 : 4*g1 = 3*g0+2) (f2 : 4*g2 = 3*g1+2)
    (f3 : 4*g3 = 3*g2+2) : 1048576*g3 = 1594323*(113994523+107495424*t)+3487679 := by
  linarith

theorem ex0 (t g0 : ℕ) (e0 : g0 = 410843669+387420489*t) (h0 : g0%2 = 1) :
    1 ∣ g0-2 ∧ ¬ 2 ∣ g0-2 ∧ 16384*g0 = 59049*(113994523+107495424*t)+84269 :=
  ⟨one_dvd _, (dv0 g0 (big0 t g0 e0) h0).2, af0 t g0 e0⟩

theorem ex1 (t g0 g1 : ℕ) (e0 : g0 = 410843669+387420489*t) (h0 : g0%4 = 2) (f1 : 4*g1 = 3*g0+2) (h1 : g1%2 = 1) :
    4 ∣ g0-2 ∧ ¬ 8 ∣ g0-2 ∧ 65536*g1 = 177147*(113994523+107495424*t)+285575 :=
  ⟨(dv1 g0 g1 h0 f1 h1).1, (dv1 g0 g1 h0 f1 h1).2, af1 t g0 g1 e0 f1⟩

theorem ex2 (t g0 g1 g2 : ℕ) (e0 : g0 = 410843669+387420489*t) (h0 : g0%4 = 2) (f1 : 4*g1 = 3*g0+2) (h1 : g1%4 = 2)
    (f2 : 4*g2 = 3*g1+2) (h2 : g2%2 = 1) :
    16 ∣ g0-2 ∧ ¬ 32 ∣ g0-2 ∧ 262144*g2 = 531441*(113994523+107495424*t)+987797 :=
  ⟨(dv2 g0 g1 g2 h0 f1 h1 f2 h2).1, (dv2 g0 g1 g2 h0 f1 h1 f2 h2).2, af2 t g0 g1 g2 e0 f1 f2⟩

theorem ex3 (t g0 g1 g2 g3 : ℕ) (e0 : g0 = 410843669+387420489*t) (h0 : g0%4 = 2) (f1 : 4*g1 = 3*g0+2) (h1 : g1%4 = 2)
    (f2 : 4*g2 = 3*g1+2) (h2 : g2%4 = 2) (f3 : 4*g3 = 3*g2+2) (h3 : g3%2 = 1) :
    64 ∣ g0-2 ∧ ¬ 128 ∣ g0-2 ∧ 1048576*g3 = 1594323*(113994523+107495424*t)+3487679 :=
  ⟨(dv3 g0 g1 g2 g3 h0 f1 h1 f2 h2 f3 h3).1, (dv3 g0 g1 g2 g3 h0 f1 h1 f2 h2 f3 h3).2,
    af3 t g0 g1 g2 g3 e0 f1 f2 f3⟩

theorem e14 (t : ℕ) : shortcutStep^[14] (rowSource t) = 410843669+387420489*t := by
  rw [source_fourteen]
  norm_num

theorem base (t : ℕ) : shortcutStep^[30] (9*rowParent t-1)+1 = shortcutStep^[14] (rowSource t) := by
  apply ar_base t _ _ (e14 t)
  rw [upper_thirty]
  norm_num

theorem adv1 (t : ℕ) (h0 : shortcutStep^[14] (rowSource t)%4 = 2) :
    shortcutStep^[32] (9*rowParent t-1)+1 = shortcutStep^[16] (rowSource t) ∧ 4*shortcutStep^[16] (rowSource t) = 3*shortcutStep^[14] (rowSource t)+2 := by
  obtain ⟨a1, f1⟩ := advance (base t) h0
  rw [← s32, ← s16] at a1
  rw [← s16] at f1
  exact ⟨a1, f1⟩

theorem adv2 (t : ℕ) (h0 : shortcutStep^[14] (rowSource t)%4 = 2) (h1 : shortcutStep^[16] (rowSource t)%4 = 2) :
    shortcutStep^[34] (9*rowParent t-1)+1 = shortcutStep^[18] (rowSource t) ∧ 4*shortcutStep^[18] (rowSource t) = 3*shortcutStep^[16] (rowSource t)+2 := by
  obtain ⟨a2, f2⟩ := advance (adv1 t h0).1 h1
  rw [← s34, ← s18] at a2
  rw [← s18] at f2
  exact ⟨a2, f2⟩

theorem adv3 (t : ℕ) (h0 : shortcutStep^[14] (rowSource t)%4 = 2) (h1 : shortcutStep^[16] (rowSource t)%4 = 2) (h2 : shortcutStep^[18] (rowSource t)%4 = 2) :
    shortcutStep^[36] (9*rowParent t-1)+1 = shortcutStep^[20] (rowSource t) ∧ 4*shortcutStep^[20] (rowSource t) = 3*shortcutStep^[18] (rowSource t)+2 := by
  obtain ⟨a3, f3⟩ := advance (adv2 t h0 h1).1 h2
  rw [← s36, ← s20] at a3
  rw [← s20] at f3
  exact ⟨a3, f3⟩

theorem drop16 (t : ℕ) (h0 : shortcutStep^[14] (rowSource t)%4 = 0) :
    0 < shortcutStep^[16] (rowSource t) ∧ shortcutStep^[16] (rowSource t) < rowSource t := by
  have q : 4*shortcutStep^[16] (rowSource t) = shortcutStep^[14] (rowSource t) := by
    rw [s16]
    exact quarter h0
  exact ar16 t _ _ (e14 t) q

theorem drop18 (t : ℕ) (h0 : shortcutStep^[14] (rowSource t)%4 = 2) (h1 : shortcutStep^[16] (rowSource t)%4 = 0) :
    0 < shortcutStep^[18] (rowSource t) ∧ shortcutStep^[18] (rowSource t) < rowSource t := by
  have q : 4*shortcutStep^[18] (rowSource t) = shortcutStep^[16] (rowSource t) := by
    rw [s18]
    exact quarter h1
  exact ar18 t _ _ _ (e14 t) (adv1 t h0).2 q

theorem drop20 (t : ℕ) (h0 : shortcutStep^[14] (rowSource t)%4 = 2) (h1 : shortcutStep^[16] (rowSource t)%4 = 2) (h2 : shortcutStep^[18] (rowSource t)%4 = 0) :
    0 < shortcutStep^[20] (rowSource t) ∧ shortcutStep^[20] (rowSource t) < rowSource t := by
  have q : 4*shortcutStep^[20] (rowSource t) = shortcutStep^[18] (rowSource t) := by
    rw [s20]
    exact quarter h2
  exact ar20 t _ _ _ _ (e14 t) (adv1 t h0).2 (adv2 t h0 h1).2 q

theorem drop22 (t : ℕ) (h0 : shortcutStep^[14] (rowSource t)%4 = 2) (h1 : shortcutStep^[16] (rowSource t)%4 = 2) (h2 : shortcutStep^[18] (rowSource t)%4 = 2)
    (h3 : shortcutStep^[20] (rowSource t)%4 = 0) : 0 < shortcutStep^[22] (rowSource t) ∧ shortcutStep^[22] (rowSource t) < rowSource t := by
  have q : 4*shortcutStep^[22] (rowSource t) = shortcutStep^[20] (rowSource t) := by
    rw [s22]
    exact quarter h3
  exact ar22 t _ _ _ _ _ (e14 t) (adv1 t h0).2 (adv2 t h0 h1).2 (adv3 t h0 h1 h2).2 q

theorem drop21 (t : ℕ) (h0 : shortcutStep^[14] (rowSource t)%4 = 2) (h1 : shortcutStep^[16] (rowSource t)%4 = 2) (h2 : shortcutStep^[18] (rowSource t)%4 = 2)
    (h3 : shortcutStep^[20] (rowSource t)%4 = 2) : 0 < shortcutStep^[21] (rowSource t) ∧ shortcutStep^[21] (rowSource t) < rowSource t := by
  have q : 2*shortcutStep^[21] (rowSource t) = shortcutStep^[20] (rowSource t) := by
    rw [s21]
    exact half (ar_half h3)
  exact ar21 t _ _ _ _ _ (e14 t) (adv1 t h0).2 (adv2 t h0 h1).2 (adv3 t h0 h1 h2).2 q

theorem exit0 (t : ℕ) (h0 : shortcutStep^[14] (rowSource t)%2 = 1) : OddExit t 0 := by
  unfold OddExit
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]
  exact ⟨Nat.odd_iff.mpr h0, base t, ex0 t _ (e14 t) h0⟩

theorem exit1 (t : ℕ) (h0 : shortcutStep^[14] (rowSource t)%4 = 2) (h1 : shortcutStep^[16] (rowSource t)%2 = 1) : OddExit t 1 := by
  unfold OddExit
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]
  exact ⟨Nat.odd_iff.mpr h1, (adv1 t h0).1, ex1 t _ _ (e14 t) h0 (adv1 t h0).2 h1⟩

theorem exit2 (t : ℕ) (h0 : shortcutStep^[14] (rowSource t)%4 = 2) (h1 : shortcutStep^[16] (rowSource t)%4 = 2) (h2 : shortcutStep^[18] (rowSource t)%2 = 1) :
    OddExit t 2 := by
  unfold OddExit
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]
  exact ⟨Nat.odd_iff.mpr h2, (adv2 t h0 h1).1,
    ex2 t _ _ _ (e14 t) h0 (adv1 t h0).2 h1 (adv2 t h0 h1).2 h2⟩

theorem exit3 (t : ℕ) (h0 : shortcutStep^[14] (rowSource t)%4 = 2) (h1 : shortcutStep^[16] (rowSource t)%4 = 2) (h2 : shortcutStep^[18] (rowSource t)%4 = 2)
    (h3 : shortcutStep^[20] (rowSource t)%2 = 1) : OddExit t 3 := by
  unfold OddExit
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]
  exact ⟨Nat.odd_iff.mpr h3, (adv3 t h0 h1 h2).1,
    ex3 t _ _ _ _ (e14 t) h0 (adv1 t h0).2 h1 (adv2 t h0 h1).2 h2 (adv3 t h0 h1 h2).2 h3⟩

/-- Unconditional classification on the whole row: the source descends below
`n` at some clock at most 22, or it exits at one of four odd adjacent pairs. -/
theorem drop_or_oddExit (t : ℕ) :
    (∃ j ≤ 22, 0 < shortcutStep^[j] (rowSource t) ∧ shortcutStep^[j] (rowSource t) < rowSource t) ∨ ∃ i ≤ 3, OddExit t i := by
  rcases trich (shortcutStep^[14] (rowSource t)) with h0 | h0 | h0
  · exact Or.inr ⟨0, by norm_num, exit0 t h0⟩
  · exact Or.inl ⟨16, by norm_num, drop16 t h0⟩
  rcases trich (shortcutStep^[16] (rowSource t)) with h1 | h1 | h1
  · exact Or.inr ⟨1, by norm_num, exit1 t h0 h1⟩
  · exact Or.inl ⟨18, by norm_num, drop18 t h0 h1⟩
  rcases trich (shortcutStep^[18] (rowSource t)) with h2 | h2 | h2
  · exact Or.inr ⟨2, by norm_num, exit2 t h0 h1 h2⟩
  · exact Or.inl ⟨20, by norm_num, drop20 t h0 h1 h2⟩
  rcases trich (shortcutStep^[20] (rowSource t)) with h3 | h3 | h3
  · exact Or.inr ⟨3, by norm_num, exit3 t h0 h1 h2 h3⟩
  · exact Or.inl ⟨22, by norm_num, drop22 t h0 h1 h2 h3⟩
  · exact Or.inl ⟨21, by norm_num, drop21 t h0 h1 h2 h3⟩

/-- Every full-horizon live source on sharp row 18717 exits at one of the four
odd synchronized adjacent pairs `(T^[14+2*i] n, T^[30+2*i] (9*B-1))`, `i ≤ 3`. -/
theorem live_oddExit (t : ℕ)
    (live : drops (rowSource t) (rowSource t).size (rowSource t) = false) :
    ∃ i ≤ 3, OddExit t i := by
  rcases drop_or_oddExit t with ⟨j, hj, pos, lt⟩ | exit
  · exact absurd ⟨pos, lt⟩
      (no_drop_of_live _ _ j live (lt_of_le_of_lt hj (size_large t)).le)
  · exact exit

#print axioms rowParent_eq
#print axioms exit3
#print axioms drop_or_oddExit
#print axioms live_oddExit

end CollatzConjecture.SharpRow18717OddExits
