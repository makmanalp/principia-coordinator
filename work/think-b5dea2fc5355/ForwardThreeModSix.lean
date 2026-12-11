import Collatz.Community.Ledger.ForwardOnE
import Collatz.Community.Ledger.TowerJumpMod3

/-!
# Collatz ⇔ `DownUnit 3` ⇔ `Forward` restricted to `u ≡ 3 (mod 6)` (density 1/6)

`DirectedFourForwardCover.collatz_iff_forward` shows Collatz ⇔ `Forward ReachesOne`
(`∀ u > 0, R (4u - 1) → R (64u - 1)`). `ForwardThreeTransfer` (@vadymshvydun) and
`ForwardOnE` (@svenullrich) restrict `u` to `3 ∤ u` (density `2/3`, keeping all
`gcd(u, 6) = 1` orbits).

This file proves a strictly thinner exact equivalence — deleting 100% of the
`gcd(u, 6) = 1` `{2, 3}`-orbits and reducing `Forward` to the disjoint complement `3 ∣ u`
(density `1/3`) and further to `u ≡ 3 (mod 6)` (density `1/6`, 4× thinner than
`ForwardThreeTransfer`), with a compact 113-certificate cover:

1. **Orbit equivalences (`ForwardEven ↔ ForwardMulThree ↔ ForwardThreeModSix`)**:
   via `ForwardThreeTransfer.three_iff`, `Forward (2q) ↔ Forward (3q)` lifts any even `2v`
   to `3^a m ≡ 3 (mod 6)` (`a = v₂(2v) ≥ 1`, `m` odd).
2. **Tower gap (`all_high_even`)**: `startEven u = 2^31 u - 17` gives a 7-grade down-shift
   from `ForwardEven` alone (`T^15 (8 * startEven u - 1) = 2^19 * 3^5 * u - 1`,
   `T^38 (128 * startEven u - 1) = 3^17 * u - 1`), yielding `AtHeight P w h ↔ AtHeight P w (h + d)`
   for all `h ≥ 17`.
3. **Cofactor descent (`downUnit_of_forwardEven`)**: restricting `DirectedFourCofactorTransfer`'s
   base `u(t)` to `t = 3s` (where `3 ∣ u(3s)` since `3 ∣ u₀`) and using `ord_(6561)(2) = 4374`
   yields `DownUnit 3 P`: `∀ W > 0, W % 3 ≠ 0 → ∀ h ≥ 3, P (2^h W - 1) → P W`.
4. **Compact 113-certificate closure (`reachesOne_of_downUnit_three`)**:
   `DownUnit 3 P` immediately gives the downward comparison `P (9(10 + 144k) - 1) → P (10 + 144k)`
   (since `10 + 144k = 2(5 + 72k)` is even with `3 ∤ (5 + 72k)`), and 47 one-step plus 66 two-step
   `DownUnit 3` certificates partition `k mod 729` (68 mod 81, 36 mod 243, 9 mod 729) to close the
   upward comparison for every `k : ℕ`, feeding `OneFamilyPaperSourceRule.reachesOne_of_S`.

Main exported equivalences (all sorry-free, standard axioms only):
* `collatz_iff_downUnit_three`
* `collatz_iff_forwardEven` (`∀ v > 0, R (8v - 1) → R (128v - 1)`)
* `collatz_iff_forwardMulThree` (`∀ q > 0, R (12q - 1) → R (192q - 1)`)
* `collatz_iff_forwardThreeModSix` (`∀ u > 0, u % 6 = 3 → R (4u - 1) → R (64u - 1)`)
* `collatz_iff_forwardThreeModSix_on_E3` (further excluding offset-4 arm meetings)
-/

namespace CollatzConjecture.ForwardThreeModSix

open Function

/-- Directed gap-four rule restricted to even indices `u = 2v` (`P (8v - 1) → P (128v - 1)`). -/
def ForwardEven (P : ℕ → Prop) : Prop :=
  ∀ v : ℕ, 0 < v → P (8 * v - 1) → P (128 * v - 1)

/-- Directed gap-four rule restricted to multiples of 3 (`P (12q - 1) → P (192q - 1)`). -/
def ForwardMulThree (P : ℕ → Prop) : Prop :=
  ∀ q : ℕ, 0 < q → P (12 * q - 1) → P (192 * q - 1)

set_option linter.dupNamespace false in
/-- Directed gap-four rule restricted to `u ≡ 3 (mod 6)` (density `1/6`). -/
def ForwardThreeModSix (P : ℕ → Prop) : Prop :=
  ∀ u : ℕ, 0 < u → u % 6 = 3 → P (4 * u - 1) → P (64 * u - 1)

/-- Residual `u ≡ 3 (mod 6)` sources whose two arms never meet at offset 4. -/
def E3 (u : ℕ) : Prop :=
  0 < u ∧ u % 6 = 3 ∧
    ∀ t : ℕ, shortcutStep^[t + 2] (4 * u - 1) ≠ shortcutStep^[t + 6] (64 * u - 1)

/-- Tower-to-cofactor descent at binary height at least `H` for ternary units `3 ∤ W`. -/
def DownUnit (H : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ W h : ℕ, 0 < W → W % 3 ≠ 0 → H ≤ h → P (2 ^ h * W - 1) → P W

/-! ## Section 1: Orbit equivalences `ForwardEven ↔ ForwardMulThree ↔ ForwardThreeModSix` -/

theorem forwardEven_iff_mulThree {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ForwardEven P ↔ ForwardMulThree P := by
  constructor
  · intro h q hq
    have e := ForwardThreeTransfer.three_iff inv q hq
    have h2 : P (4 * (2 * q) - 1) → P (64 * (2 * q) - 1) := by
      simpa only [show 4 * (2 * q) = 8 * q by ring, show 64 * (2 * q) = 128 * q by ring] using h q hq
    have h3 := e.mpr h2
    simpa only [show 4 * (3 * q) = 12 * q by ring, show 64 * (3 * q) = 192 * q by ring] using h3
  · intro h v hv
    have e := ForwardThreeTransfer.three_iff inv v hv
    have h3 : P (4 * (3 * v) - 1) → P (64 * (3 * v) - 1) := by
      simpa only [show 4 * (3 * v) = 12 * v by ring, show 64 * (3 * v) = 192 * v by ring] using h v hv
    have h2 := e.mp h3
    simpa only [show 4 * (2 * v) = 8 * v by ring, show 64 * (2 * v) = 128 * v by ring] using h2

private theorem transfer_pow {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (a : ℕ) :
    ∀ m : ℕ, 0 < m →
      ((P (4 * (2 ^ a * m) - 1) → P (64 * (2 ^ a * m) - 1)) ↔
       (P (4 * (3 ^ a * m) - 1) → P (64 * (3 ^ a * m) - 1))) := by
  induction a with
  | zero =>
    intro m _
    simp
  | succ a ih =>
    intro m hm
    have hstep := ForwardThreeTransfer.three_iff inv (2 ^ a * m) (by positivity)
    have h1 : 2 ^ (a + 1) * m = 2 * (2 ^ a * m) := by rw [pow_succ]; ring
    have h2 : 3 * (2 ^ a * m) = 2 ^ a * (3 * m) := by ring
    have h3 : 3 ^ a * (3 * m) = 3 ^ (a + 1) * m := by rw [pow_succ]; ring
    calc (P (4 * (2 ^ (a + 1) * m) - 1) → P (64 * (2 ^ (a + 1) * m) - 1))
        ↔ (P (4 * (2 * (2 ^ a * m)) - 1) → P (64 * (2 * (2 ^ a * m)) - 1)) := by rw [h1]
      _ ↔ (P (4 * (3 * (2 ^ a * m)) - 1) → P (64 * (3 * (2 ^ a * m)) - 1)) := hstep.symm
      _ ↔ (P (4 * (2 ^ a * (3 * m)) - 1) → P (64 * (2 ^ a * (3 * m)) - 1)) := by rw [h2]
      _ ↔ (P (4 * (3 ^ a * (3 * m)) - 1) → P (64 * (3 ^ a * (3 * m)) - 1)) := ih (3 * m) (by omega)
      _ ↔ (P (4 * (3 ^ (a + 1) * m) - 1) → P (64 * (3 ^ (a + 1) * m) - 1)) := by rw [h3]

private theorem exists_two_pow_mul_odd (n : ℕ) (hn : 0 < n) :
    ∃ a m : ℕ, 0 < m ∧ m % 2 = 1 ∧ n = 2 ^ a * m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases ho : n % 2 = 1
    · exact ⟨0, n, hn, ho, by simp⟩
    · have hhalf : 0 < n / 2 := by omega
      obtain ⟨a, m, hm, hmo, heq⟩ := ih (n / 2) (by omega) hhalf
      refine ⟨a + 1, m, hm, hmo, ?_⟩
      rw [pow_succ', Nat.mul_assoc, ← heq]
      omega

private theorem three_pow_mod_two (b : ℕ) : 3 ^ b % 2 = 1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [pow_succ, Nat.mul_mod, ih]

private theorem three_pow_mul_odd_mod_six (a m : ℕ) (ha : 1 ≤ a) (hm : m % 2 = 1) :
    (3 ^ a * m) % 6 = 3 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have hodd : (3 ^ b * m) % 2 = 1 := by
    rw [Nat.mul_mod, three_pow_mod_two, hm]
  have hmul : 3 ^ (b + 1) * m = 3 * (3 ^ b * m) := by rw [pow_succ]; ring
  rw [hmul]
  omega

theorem forwardEven_iff_threeModSix {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ForwardEven P ↔ ForwardThreeModSix P := by
  rw [forwardEven_iff_mulThree inv]
  constructor
  · intro h u hu h6
    have eq : u = 3 * (u / 3) := by omega
    have hq : 0 < u / 3 := by omega
    rw [eq]
    simpa only [show 4 * (3 * (u / 3)) = 12 * (u / 3) by ring,
      show 64 * (3 * (u / 3)) = 192 * (u / 3) by ring] using h (u / 3) hq
  · intro h q hq
    have e := ForwardThreeTransfer.three_iff inv q hq
    suffices h2 : P (4 * (2 * q) - 1) → P (64 * (2 * q) - 1) by
      have h3 := e.mpr h2
      simpa only [show 4 * (3 * q) = 12 * q by ring, show 64 * (3 * q) = 192 * q by ring] using h3
    obtain ⟨a, m, hm, hmo, heq⟩ := exists_two_pow_mul_odd (2 * q) (by omega)
    have ha : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      simp at heq
      omega
    rw [heq]
    refine (transfer_pow inv a m hm).mpr ?_
    exact h (3 ^ a * m) (by positivity) (three_pow_mul_odd_mod_six a m ha hmo)

theorem forwardThreeModSix_iff_on_E3 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ForwardThreeModSix P ↔ ∀ u, E3 u → P (4 * u - 1) → P (64 * u - 1) := by
  constructor
  · intro h u hE
    exact h u hE.1 hE.2.1
  · intro h u hu h6 hp
    by_cases hm : ∃ t, shortcutStep^[t + 2] (4 * u - 1) = shortcutStep^[t + 6] (64 * u - 1)
    · obtain ⟨t, ht⟩ := hm
      exact (ForwardOnE.merge_iff inv u t ht).mp hp
    · push Not at hm
      exact h u ⟨hu, h6, hm⟩ hp

/-! ## Section 2: Tower gap from `ForwardEven` (`h ≥ 17`) -/

private theorem swapFactors {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k u : ℕ) (hu : 0 < u) : P (2 ^ k * u - 1) ↔ P (3 ^ k * u - 1) := by
  have h := OneFamilyChainEndToEnd.label_iterate inv k (2 ^ k * u - 1)
  rwa [TowerJumpMod3.odd_run_carry k u hu] at h

private def startEven (u : ℕ) : ℕ := 2 ^ 31 * u - 17

private theorem traces_even {u : ℕ} (pos : 0 < u) :
    shortcutStep^[38] (128 * startEven u - 1) = 3 ^ 17 * u - 1 ∧
      shortcutStep^[15] (8 * startEven u - 1) = 2 ^ 19 * 3 ^ 5 * u - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, u = t + 1 := ⟨u - 1, by omega⟩
  constructor
  · rw [show 128 * startEven (t + 1) - 1 = 274877904767 + 2 ^ 38 * t by unfold startEven; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[38] 274877904767 = 129140162 by decide +kernel,
      show shortcutSlope 38 274877904767 = 129140163 by decide +kernel]
    omega
  · rw [show 8 * startEven (t + 1) - 1 = 17179869047 + 2 ^ 15 * (2 ^ 19 * t) by unfold startEven; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[15] 17179869047 = 127401983 by decide +kernel,
      show shortcutSlope 15 17179869047 = 243 by decide +kernel]
    omega

private abbrev AtHeight (P : ℕ → Prop) (w h : ℕ) := P (2 ^ h * w - 1)

private theorem up_even {P : ℕ → Prop} (fwd : ForwardEven P) {w h : ℕ}
    (wp : 0 < w) (floor : 3 ≤ h) : AtHeight P w h → AtHeight P w (h + 4) := by
  have step := fwd (2 ^ (h - 3) * w) (by positivity)
  have small : 8 * (2 ^ (h - 3) * w) = 2 ^ h * w := by
    rw [← show (2 : ℕ) ^ 3 = 8 by decide, ← Nat.mul_assoc, ← pow_add, show 3 + (h - 3) = h by omega]
  have big : 128 * (2 ^ (h - 3) * w) = 2 ^ (h + 4) * w := by
    rw [← show (2 : ℕ) ^ 7 = 128 by decide, ← Nat.mul_assoc, ← pow_add, show 7 + (h - 3) = h + 4 by omega]
  simpa only [AtHeight, small, big] using step

private theorem down_seven_even {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fwd : ForwardEven P) {w h : ℕ} (wp : 0 < w) (floor : 17 ≤ h) :
    AtHeight P w (h + 7) → AtHeight P w h := by
  let u := 2 ^ (h - 17) * w
  have pu : 0 < u := by dsimp [u]; positivity
  obtain ⟨upper, lower⟩ := traces_even pu
  have left := OneFamilyChainEndToEnd.label_iterate inv 15 (8 * startEven u - 1)
  have right := OneFamilyChainEndToEnd.label_iterate inv 38 (128 * startEven u - 1)
  rw [lower] at left
  rw [upper] at right
  have lo := swapFactors inv 5 (2 ^ 19 * u) (by positivity)
  have hi := swapFactors inv 17 u pu
  rw [show 2 ^ 5 * (2 ^ 19 * u) = 2 ^ 24 * u by ring,
    show 3 ^ 5 * (2 ^ 19 * u) = 2 ^ 19 * 3 ^ 5 * u by ring] at lo
  have transfer : P (2 ^ 24 * u - 1) → P (2 ^ 17 * u - 1) := fun l =>
    hi.mpr (right.mp (fwd _ (by unfold startEven; omega) (left.mpr (lo.mp l))))
  have small : 2 ^ 17 * u = 2 ^ h * w := by
    change 2 ^ 17 * (2 ^ (h - 17) * w) = _
    rw [← Nat.mul_assoc, ← pow_add, show 17 + (h - 17) = h by omega]
  have big : 2 ^ 24 * u = 2 ^ (h + 7) * w := by
    change 2 ^ 24 * (2 ^ (h - 17) * w) = _
    rw [← Nat.mul_assoc, ← pow_add, show 24 + (h - 17) = h + 7 by omega]
  simpa only [AtHeight, big, small] using transfer

theorem adjacent_high_even {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fwd : ForwardEven P) {w h : ℕ} (wp : 0 < w) (floor : 17 ≤ h) :
    AtHeight P w h ↔ AtHeight P w (h + 1) := by
  have rise (j : ℕ) (hj : 3 ≤ j) := @up_even P fwd w j wp hj
  have fall (j : ℕ) (hj : 17 ≤ j) := @down_seven_even P inv fwd w j wp hj
  constructor
  · intro x
    exact fall (h + 1) (by omega) (rise (h + 4) (by omega) (rise h (by omega) x))
  · intro x
    have a := rise (h + 1) (by omega) x
    have b := rise (h + 5) (by omega) a
    have c := rise (h + 9) (by omega) b
    have d := rise (h + 13) (by omega) c
    have e := rise (h + 17) (by omega) d
    exact fall h floor (fall (h + 7) (by omega) (fall (h + 14) (by omega) e))

theorem all_high_even {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fwd : ForwardEven P) {w h : ℕ} (wp : 0 < w) (floor : 17 ≤ h) (d : ℕ) :
    AtHeight P w h ↔ AtHeight P w (h + d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih.trans (adjacent_high_even inv fwd wp (by omega))

/-! ## Section 3: Cofactor descent `ForwardEven P → DownUnit 3 P` -/

private theorem even_iter (a k : ℕ) : shortcutStep^[k] (2 ^ k * a) = a :=
  (CarryFreeShortcut.iterate_on_two_pow_mul a k).1

private def u3Base : ℕ := 250800877506661490954880229013466012038216105111047075651363

private theorem lower216_mul3 (s : ℕ) :
    shortcutStep^[15] (12 * (2 ^ 210 * s + u3Base) - 1) = 2 ^ 197 * (6561 * s + 1) - 1 := by
  rw [show 12 * (2 ^ 210 * s + u3Base) - 1 =
      3009610530079937891458562748161592144458593261332564907816355 + 2 ^ 15 * (3 * 2 ^ 197 * s) by
        unfold u3Base; norm_num; omega,
    shortcutIterate_add_pow,
    show shortcutStep^[15] 3009610530079937891458562748161592144458593261332564907816355 =
      2 ^ 197 - 1 by decide +kernel,
    show shortcutSlope 15 3009610530079937891458562748161592144458593261332564907816355 =
      2187 by decide +kernel]
  norm_num
  omega

private theorem upper216_mul3 (s : ℕ) :
    shortcutStep^[216] (192 * (2 ^ 210 * s + u3Base) - 1) = 6561 * s + 1 := by
  have pre :
      shortcutStep^[21] (192 * (2 ^ 210 * s + u3Base) - 1) = 2 ^ 195 * (6561 * s + 1) := by
    rw [show 192 * (2 ^ 210 * s + u3Base) - 1 =
        48153768481279006263337003970585474311337492181321038525061695 + 2 ^ 21 * (3 * 2 ^ 195 * s) by
          unfold u3Base; norm_num; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[21] 48153768481279006263337003970585474311337492181321038525061695 =
        2 ^ 195 by decide +kernel,
      show shortcutSlope 21 48153768481279006263337003970585474311337492181321038525061695 =
        2187 by decide +kernel]
    norm_num
    omega
  rw [show 216 = 195 + 21 by decide, Function.iterate_add_apply, pre, even_iter]

private theorem order_two_6561 :
    orderOf (ZMod.unitOfCoprime (n := 6561) 2 (by decide)) = 4374 := by
  let a := ZMod.unitOfCoprime (n := 6561) 2 (by decide)
  have card : Nat.card (ZMod 6561)ˣ = 4374 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide +kernel
  have dvd : orderOf a ∣ 4374 := card ▸ orderOf_dvd_natCard a
  have cases : ∀ d : ℕ, d ∣ 4374 → d = 4374 ∨ d ∣ 2187 ∨ d ∣ 1458 := by
    intro d hd
    obtain ⟨q, hq⟩ := hd
    by_cases hq1 : q = 1
    · left; subst hq1; simpa using hq.symm
    · by_cases h2 : 2 ∣ q
      · right; left; obtain ⟨r, rfl⟩ := h2; refine ⟨r, ?_⟩; ring_nf at hq ⊢; omega
      · by_cases h3 : 3 ∣ q
        · right; right; obtain ⟨r, rfl⟩ := h3; refine ⟨r, ?_⟩; ring_nf at hq ⊢; omega
        · exfalso
          have hc2 : q.Coprime 2 :=
            ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h2).symm
          have hc3 : q.Coprime 3 :=
            ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).symm
          have hc : q.Coprime 4374 := by
            rw [show (4374 : ℕ) = 2 * 3 ^ 7 by decide]
            exact hc2.mul_right (hc3.pow_right 7)
          have hqd : q ∣ 4374 := ⟨d, by linarith⟩
          have h1 : q = 1 := Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqd)
          exact hq1 h1
  rcases cases (orderOf a) dvd with eq | d2187 | d1458
  · exact eq
  · have eq := orderOf_dvd_iff_pow_eq_one.mp d2187
    have val := congrArg (fun v : (ZMod 6561)ˣ => v.val) eq
    change (2 : ZMod 6561) ^ 2187 = 1 at val
    exact False.elim ((by decide +kernel : (2 : ZMod 6561) ^ 2187 ≠ 1) val)
  · have eq := orderOf_dvd_iff_pow_eq_one.mp d1458
    have val := congrArg (fun v : (ZMod 6561)ˣ => v.val) eq
    change (2 : ZMod 6561) ^ 1458 = 1 at val
    exact False.elim ((by decide +kernel : (2 : ZMod 6561) ^ 1458 ≠ 1) val)

private theorem mul_pow_two_mod_6561 {x : ℕ} (hx : x % 3 ≠ 0) :
    ∃ j : ℕ, (2 ^ j * x) % 6561 = 1 := by
  let a := ZMod.unitOfCoprime (n := 6561) 2 (by decide)
  have cop : x.Coprime 6561 := by
    rw [show 6561 = 3 ^ 8 by decide]
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun d => hx (Nat.mod_eq_zero_of_dvd d))).symm.pow_right 8
  let b := ZMod.unitOfCoprime (n := 6561) x cop
  have card : Nat.card (ZMod 6561)ˣ = 4374 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide +kernel
  have all : Subgroup.zpowers a = ⊤ := Subgroup.eq_top_of_card_eq (Subgroup.zpowers a)
    ((Nat.card_zpowers a).trans (order_two_6561.trans card.symm))
  have mem : b⁻¹ ∈ Subgroup.zpowers a := by rw [all]; trivial
  obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).mp ((mem_powers_iff_mem_zpowers (x := a)).mpr mem)
  refine ⟨j, ?_⟩
  have assign : a ^ j * b = 1 := by rw [hj, inv_mul_cancel]
  have val := congrArg (fun v : (ZMod 6561)ˣ => v.val) assign
  have cast : ((2 ^ j * x : ℕ) : ZMod 6561) = 1 := by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one, a, b,
      ZMod.coe_unitOfCoprime, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using val
  simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod] using congrArg ZMod.val cast

private theorem rise_even {P : ℕ → Prop} (fwd : ForwardEven P) {x h : ℕ}
    (xp : 0 < x) (hh : 3 ≤ h) (k : ℕ) :
    P (2 ^ h * x - 1) → P (2 ^ (h + 4 * k) * x - 1) := by
  intro good
  induction k with
  | zero => simpa using good
  | succ k ih =>
    have hstep := @up_even P fwd x (h + 4 * k) xp (by omega) ih
    simpa only [AtHeight, show h + 4 * k + 4 = h + 4 * (k + 1) by omega] using hstep

/-- `ForwardEven P` implies `DownUnit 3 P`: descent from any binary height `h ≥ 3` to its
positive ternary-unit cofactor `W`. -/
theorem downUnit_of_forwardEven {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fwd : ForwardEven P) : DownUnit 3 P := by
  intro W h hW hunit hh good
  have fwd3 : ForwardMulThree P := (forwardEven_iff_mulThree inv).mp fwd
  obtain ⟨j, hj⟩ := mul_pow_two_mod_6561 hunit
  let y := 2 ^ j * W
  have yform : y = 6561 * (y / 6561) + 1 := by change y % 6561 = 1 at hj; omega
  let s := y / 6561
  let q := 2 ^ 210 * s + u3Base
  have label := OneFamilyChainEndToEnd.label_iterate inv
  have up := rise_even fwd hW hh (197 + j) good
  have hi := all_high_even inv fwd (w := W) (h := 197 + j) hW (by omega)
    (h + 4 * (197 + j) - (197 + j))
  rw [show 197 + j + (h + 4 * (197 + j) - (197 + j)) = h + 4 * (197 + j) by omega] at hi
  have lower : P (2 ^ 197 * y - 1) := by
    change P (2 ^ 197 * (2 ^ j * W) - 1)
    rw [← Nat.mul_assoc, ← pow_add]
    exact hi.mpr up
  have left : P (12 * q - 1) ↔ P (2 ^ 197 * y - 1) := by
    have e := label 15 (12 * q - 1)
    change P (12 * q - 1) ↔ P (shortcutStep^[15] (12 * (2 ^ 210 * s + u3Base) - 1)) at e
    rwa [lower216_mul3, ← yform] at e
  have right : P (192 * q - 1) ↔ P y := by
    have e := label 216 (192 * q - 1)
    change P (192 * q - 1) ↔ P (shortcutStep^[216] (192 * (2 ^ 210 * s + u3Base) - 1)) at e
    rwa [upper216_mul3, ← yform] at e
  have hy := right.mp (fwd3 q (by dsimp [q, u3Base]; positivity) (left.mpr lower))
  have finish := label j y
  rw [show shortcutStep^[j] y = W from even_iter W j] at finish
  exact finish.mp hy

/-! ## Section 4: 113-certificate closure from `DownUnit 3 P` to `10 + 144k ↔ 9(10 + 144k) - 1` -/

private theorem T4_B (k : ℕ) : shortcutStep^[4] (10 + 144 * k) = 2 + 27 * k := by
  rw [show 10 + 144 * k = 10 + 2 ^ 4 * (9 * k) by ring, shortcutIterate_add_pow,
    show shortcutStep^[4] 10 = 2 by decide, show shortcutSlope 4 10 = 3 by decide]
  ring

private theorem T4_U (k : ℕ) : shortcutStep^[4] (9 * (10 + 144 * k) - 1) = 152 + 2187 * k := by
  rw [show 9 * (10 + 144 * k) - 1 = 89 + 2 ^ 4 * (81 * k) by omega, shortcutIterate_add_pow,
    show shortcutStep^[4] 89 = 152 by decide, show shortcutSlope 4 89 = 27 by decide]
  ring

private theorem pow_mul_sub_one_add (h s W q t : ℕ) (hW : 0 < W) :
    2 ^ h * (W + 2 ^ s * (q * t)) - 1 = (2 ^ h * W - 1) + 2 ^ (s + h) * (q * t) := by
  have h1 : 1 ≤ 2 ^ h * W := Nat.mul_pos (by positivity) hW
  have h2 : 2 ^ h * (W + 2 ^ s * (q * t)) = 2 ^ h * W + 2 ^ (s + h) * (q * t) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_add, Nat.add_comm h s]
  omega

private theorem mod_three_ne_zero_add (W a q t : ℕ) (hW : W % 3 ≠ 0) (hq : 3 ∣ q) :
    (W + a * (q * t)) % 3 ≠ 0 := by
  obtain ⟨r, rfl⟩ := hq
  have h0 : (a * (3 * r * t)) % 3 = 0 := by
    rw [show a * (3 * r * t) = 3 * (a * r * t) by ring]
    exact Nat.mul_mod_right 3 _
  omega

/-- Downward parent comparison from `DownUnit 3 P` alone (every `10 + 144k` is even with
half `5 + 72k` prime to 3). -/
theorem down_parent {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (du : DownUnit 3 P) (k : ℕ) :
    P (9 * (10 + 144 * k) - 1) → P (10 + 144 * k) := by
  intro hU
  let m := 5 + 72 * k
  have hm : 0 < m := by dsimp [m]; omega
  have hm3 : m % 3 ≠ 0 := by dsimp [m]; omega
  have hb : 10 + 144 * k = 2 * m := by dsimp [m]; omega
  have h4 : P (4 * (10 + 144 * k) - 1) := (swapFactors inv 2 (10 + 144 * k) (by omega)).mpr hU
  have h8 : 4 * (10 + 144 * k) - 1 = 2 ^ 3 * m - 1 := by rw [hb]; omega
  rw [h8] at h4
  have pm : P m := du m 3 hm hm3 le_rfl h4
  have heven : shortcutStep (2 * m) = m := by
    unfold shortcutStep
    rw [ite_eq_left (even_two_mul m)]
    omega
  rw [hb]
  exact (inv (2 * m)).mpr (by rw [heven]; exact pm)

/-- One-step `DownUnit 3` certificate on `k ≡ k0 (mod m)`. -/
structure Cert1 where
  k0 : ℕ
  m : ℕ
  W : ℕ
  s : ℕ
  h : ℕ
  q : ℕ

def Cert1.Valid (C : Cert1) : Prop :=
  0 < C.W ∧ C.W % 3 ≠ 0 ∧ 3 ≤ C.h ∧ 3 ∣ C.q ∧
  shortcutStep^[C.s + C.h] (2 ^ C.h * C.W - 1) = 2 + 27 * C.k0 ∧
  shortcutSlope (C.s + C.h) (2 ^ C.h * C.W - 1) * C.q = 27 * C.m ∧
  shortcutStep^[C.s] C.W = 152 + 2187 * C.k0 ∧
  shortcutSlope C.s C.W * C.q = 2187 * C.m

instance (C : Cert1) : Decidable C.Valid := by
  unfold Cert1.Valid; infer_instance

theorem Cert1.up {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (du : DownUnit 3 P) (C : Cert1) (hv : C.Valid) (t : ℕ) :
    P (10 + 144 * (C.k0 + C.m * t)) → P (9 * (10 + 144 * (C.k0 + C.m * t)) - 1) := by
  obtain ⟨hW, hW3, hh, hq, hL1, hL2, hR1, hR2⟩ := hv
  have label := OneFamilyChainEndToEnd.label_iterate inv
  let Wt := C.W + 2 ^ C.s * (C.q * t)
  have hWt_pos : 0 < Wt := by dsimp [Wt]; omega
  have hWt3 : Wt % 3 ≠ 0 := mod_three_ne_zero_add C.W (2 ^ C.s) C.q t hW3 hq
  have hLeft : shortcutStep^[C.s + C.h] (2 ^ C.h * Wt - 1) =
      shortcutStep^[4] (10 + 144 * (C.k0 + C.m * t)) := by
    rw [T4_B]
    dsimp only [Wt]
    rw [pow_mul_sub_one_add C.h C.s C.W C.q t hW, shortcutIterate_add_pow,
      hL1, ← Nat.mul_assoc, hL2]
    ring
  have hRight : shortcutStep^[C.s] Wt =
      shortcutStep^[4] (9 * (10 + 144 * (C.k0 + C.m * t)) - 1) := by
    rw [T4_U]
    dsimp only [Wt]
    rw [shortcutIterate_add_pow, hR1, ← Nat.mul_assoc, hR2]
    ring
  intro pB
  have pHi : P (2 ^ C.h * Wt - 1) :=
    (label (C.s + C.h) _).mpr (hLeft.symm ▸ (label 4 _).mp pB)
  have pW : P Wt := du Wt C.h hWt_pos hWt3 hh pHi
  exact (label 4 _).mpr (hRight ▸ (label C.s Wt).mp pW)

/-- Two-step `DownUnit 3` certificate on `k ≡ k0 (mod m)`. -/
structure Cert2 where
  k0 : ℕ
  m : ℕ
  W1 : ℕ
  s1 : ℕ
  h1 : ℕ
  q1 : ℕ
  W2 : ℕ
  s2 : ℕ
  h2 : ℕ
  q2 : ℕ

def Cert2.Valid (C : Cert2) : Prop :=
  0 < C.W1 ∧ C.W1 % 3 ≠ 0 ∧ 3 ≤ C.h1 ∧ 3 ∣ C.q1 ∧
  0 < C.W2 ∧ C.W2 % 3 ≠ 0 ∧ 3 ≤ C.h2 ∧ 3 ∣ C.q2 ∧
  shortcutStep^[C.s1 + C.h1] (2 ^ C.h1 * C.W1 - 1) = 2 + 27 * C.k0 ∧
  shortcutSlope (C.s1 + C.h1) (2 ^ C.h1 * C.W1 - 1) * C.q1 = 27 * C.m ∧
  shortcutStep^[C.s1] C.W1 = shortcutStep^[C.s2 + C.h2] (2 ^ C.h2 * C.W2 - 1) ∧
  shortcutSlope C.s1 C.W1 * C.q1 = shortcutSlope (C.s2 + C.h2) (2 ^ C.h2 * C.W2 - 1) * C.q2 ∧
  shortcutStep^[C.s2] C.W2 = 152 + 2187 * C.k0 ∧
  shortcutSlope C.s2 C.W2 * C.q2 = 2187 * C.m

instance (C : Cert2) : Decidable C.Valid := by
  unfold Cert2.Valid; infer_instance

theorem Cert2.up {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (du : DownUnit 3 P) (C : Cert2) (hv : C.Valid) (t : ℕ) :
    P (10 + 144 * (C.k0 + C.m * t)) → P (9 * (10 + 144 * (C.k0 + C.m * t)) - 1) := by
  obtain ⟨hW1, hW13, hh1, hq1, hW2, hW23, hh2, hq2, hL1, hL2, hM1, hM2, hR1, hR2⟩ := hv
  have label := OneFamilyChainEndToEnd.label_iterate inv
  let Wt1 := C.W1 + 2 ^ C.s1 * (C.q1 * t)
  let Wt2 := C.W2 + 2 ^ C.s2 * (C.q2 * t)
  have hLeft : shortcutStep^[C.s1 + C.h1] (2 ^ C.h1 * Wt1 - 1) =
      shortcutStep^[4] (10 + 144 * (C.k0 + C.m * t)) := by
    rw [T4_B]
    dsimp only [Wt1]
    rw [pow_mul_sub_one_add C.h1 C.s1 C.W1 C.q1 t hW1, shortcutIterate_add_pow,
      hL1, ← Nat.mul_assoc, hL2]
    ring
  have hMid : shortcutStep^[C.s1] Wt1 = shortcutStep^[C.s2 + C.h2] (2 ^ C.h2 * Wt2 - 1) := by
    dsimp only [Wt1, Wt2]
    rw [pow_mul_sub_one_add C.h2 C.s2 C.W2 C.q2 t hW2,
      shortcutIterate_add_pow, shortcutIterate_add_pow,
      hM1, ← Nat.mul_assoc, ← Nat.mul_assoc, hM2]
  have hRight : shortcutStep^[C.s2] Wt2 =
      shortcutStep^[4] (9 * (10 + 144 * (C.k0 + C.m * t)) - 1) := by
    rw [T4_U]
    dsimp only [Wt2]
    rw [shortcutIterate_add_pow, hR1, ← Nat.mul_assoc, hR2]
    ring
  intro pB
  have pHi1 : P (2 ^ C.h1 * Wt1 - 1) :=
    (label (C.s1 + C.h1) _).mpr (hLeft.symm ▸ (label 4 _).mp pB)
  have pW1 : P Wt1 := du Wt1 C.h1 (by dsimp [Wt1]; omega)
    (mod_three_ne_zero_add C.W1 (2 ^ C.s1) C.q1 t hW13 hq1) hh1 pHi1
  have pHi2 : P (2 ^ C.h2 * Wt2 - 1) :=
    (label (C.s2 + C.h2) _).mpr (hMid ▸ (label C.s1 Wt1).mp pW1)
  have pW2 : P Wt2 := du Wt2 C.h2 (by dsimp [Wt2]; omega)
    (mod_three_ne_zero_add C.W2 (2 ^ C.s2) C.q2 t hW23 hq2) hh2 pHi2
  exact (label 4 _).mpr (hRight ▸ (label C.s2 Wt2).mp pW2)

def certs1 : List Cert1 := [
  ⟨3, 81, 59569, 19, 3, 3⟩, ⟨5, 81, 18451, 15, 3, 9⟩, ⟨6, 81, 29459, 17, 3, 3⟩, ⟨7, 81, 68627, 18, 3, 3⟩,
  ⟨16, 243, 6656531, 25, 3, 3⟩, ⟨18, 81, 43855, 16, 3, 3⟩, ⟨20, 81, 3117587, 22, 3, 3⟩, ⟨21, 81, 204547, 18, 3, 3⟩,
  ⟨23, 81, 83987, 15, 3, 9⟩, ⟨26, 243, 5399539, 24, 3, 3⟩, ⟨32, 81, 116755, 15, 3, 9⟩, ⟨33, 81, 160531, 17, 3, 3⟩,
  ⟨36, 81, 175091, 17, 3, 3⟩, ⟨44, 81, 106963, 16, 3, 3⟩, ⟨45, 81, 109391, 16, 3, 3⟩, ⟨47, 81, 228491, 17, 3, 3⟩,
  ⟨48, 81, 466691, 18, 3, 3⟩, ⟨50, 81, 182291, 15, 3, 9⟩, ⟨56, 243, 11613323, 24, 3, 3⟩, ⟨57, 81, 1108145, 19, 3, 3⟩,
  ⟨59, 81, 215059, 15, 3, 9⟩, ⟨61, 81, 592915, 18, 3, 3⟩, ⟨62, 243, 100435, 17, 3, 3⟩, ⟨63, 81, 306163, 17, 3, 3⟩,
  ⟨71, 81, 172499, 16, 3, 3⟩, ⟨72, 243, 1865905, 21, 3, 3⟩, ⟨74, 81, 359563, 17, 3, 3⟩, ⟨77, 81, 280595, 15, 3, 9⟩,
  ⟨80, 243, 8292175, 23, 3, 3⟩, ⟨97, 243, 1256587, 20, 3, 3⟩, ⟨107, 243, 346507, 18, 3, 3⟩, ⟨111, 243, 1437814, 20, 3, 3⟩,
  ⟨122, 243, 1580209, 20, 3, 3⟩, ⟨124, 729, 2141483, 22, 3, 3⟩, ⟨143, 243, 926033, 19, 3, 3⟩, ⟨153, 243, 495379, 18, 3, 3⟩,
  ⟨178, 243, 2305163, 20, 3, 3⟩, ⟨188, 243, 608651, 18, 3, 3⟩, ⟨192, 243, 2486390, 20, 3, 3⟩, ⟨203, 243, 2628785, 20, 3, 3⟩,
  ⟨218, 243, 45167755, 24, 3, 3⟩, ⟨224, 243, 362579, 17, 3, 3⟩, ⟨234, 243, 757523, 18, 3, 3⟩, ⟨242, 243, 25069391, 23, 3, 3⟩,
  ⟨273, 729, 4713295, 22, 3, 3⟩, ⟨516, 729, 8907599, 22, 3, 3⟩, ⟨610, 729, 10530091, 22, 3, 3⟩
]

def certs2a : List Cert2 := [
  ⟨0, 81, 335, 17, 3, 3, 21491, 23, 3, 3⟩, ⟨1, 81, 186899, 19, 3, 27, 2339, 0, 4, 177147⟩, ⟨2, 81, 5023, 16, 3, 3, 4235, 11, 3, 81⟩,
  ⟨4, 81, 711187, 19, 3, 27, 8900, 0, 4, 177147⟩, ⟨8, 81, 626771, 21, 3, 3, 17648, 0, 4, 177147⟩, ⟨9, 81, 88051, 18, 3, 3, 1408847, 22, 3, 3⟩,
  ⟨10, 81, 1759763, 19, 3, 27, 22022, 0, 4, 177147⟩, ⟨11, 81, 1289683, 20, 3, 9, 24209, 0, 4, 177147⟩, ⟨12, 81, 937427, 21, 3, 3, 31283, 5, 4, 6561⟩,
  ⟨13, 81, 2284051, 19, 3, 27, 28583, 0, 4, 177147⟩, ⟨14, 81, 546323, 20, 3, 3, 25609, 14, 3, 9⟩, ⟨15, 81, 3511435, 21, 3, 9, 32957, 0, 4, 177147⟩,
  ⟨17, 243, 220931, 20, 3, 3, 34955, 11, 3, 243⟩, ⟨19, 81, 3332627, 19, 3, 27, 41705, 0, 4, 177147⟩, ⟨22, 81, 3856915, 19, 3, 27, 48266, 0, 4, 177147⟩,
  ⟨24, 81, 2804243, 20, 3, 9, 62387, 5, 4, 6561⟩, ⟨25, 81, 1947155, 21, 3, 3, 24367, 2, 4, 19683⟩, ⟨27, 81, 2102411, 21, 3, 3, 73913, 13, 3, 27⟩,
  ⟨28, 81, 4905491, 19, 3, 27, 61388, 0, 4, 177147⟩, ⟨29, 81, 70559, 16, 3, 3, 59531, 11, 3, 81⟩, ⟨30, 729, 9342251, 23, 3, 27, 65762, 0, 4, 1594323⟩,
  ⟨31, 81, 5429779, 19, 3, 27, 67949, 0, 4, 177147⟩, ⟨34, 243, 496147, 17, 3, 27, 110255, 18, 3, 3⟩, ⟨35, 81, 2723923, 21, 3, 3, 76697, 0, 4, 177147⟩,
  ⟨37, 81, 6478355, 19, 3, 27, 81071, 0, 4, 177147⟩, ⟨38, 81, 4435411, 20, 3, 9, 83258, 0, 4, 177147⟩, ⟨39, 81, 3034579, 21, 3, 3, 101267, 5, 4, 6561⟩,
  ⟨40, 81, 7002643, 19, 3, 27, 87632, 0, 4, 177147⟩, ⟨41, 243, 6379915, 22, 3, 9, 89819, 0, 4, 531441⟩, ⟨42, 81, 9802891, 21, 3, 9, 92006, 0, 4, 177147⟩,
  ⟨43, 243, 2508977, 19, 3, 27, 17841619, 25, 3, 3⟩, ⟨46, 81, 8051219, 19, 3, 27, 100754, 0, 4, 177147⟩, ⟨49, 81, 8575507, 19, 3, 27, 107315, 0, 4, 177147⟩
]

def certs2b : List Cert2 := [
  ⟨51, 81, 5949971, 20, 3, 9, 132371, 5, 4, 6561⟩, ⟨52, 81, 4044307, 21, 3, 3, 50611, 2, 4, 19683⟩, ⟨53, 243, 171751, 18, 3, 3, 108683, 11, 3, 243⟩,
  ⟨54, 81, 4199563, 21, 3, 3, 147641, 13, 3, 27⟩, ⟨55, 81, 9624083, 19, 3, 27, 120437, 0, 4, 177147⟩, ⟨58, 81, 10148371, 19, 3, 27, 126998, 0, 4, 177147⟩,
  ⟨60, 81, 13997195, 21, 3, 9, 131372, 0, 4, 177147⟩, ⟨64, 81, 11196947, 19, 3, 27, 140120, 0, 4, 177147⟩, ⟨65, 81, 7581139, 20, 3, 9, 142307, 0, 4, 177147⟩,
  ⟨66, 81, 3848723, 19, 3, 9, 180409, 13, 3, 27⟩, ⟨67, 81, 11721235, 19, 3, 27, 146681, 0, 4, 177147⟩, ⟨68, 81, 2643475, 20, 3, 3, 123913, 14, 3, 9⟩,
  ⟨69, 81, 16094347, 21, 3, 9, 151055, 0, 4, 177147⟩, ⟨70, 729, 2418827, 23, 3, 3, 2721187, 20, 8, 27⟩, ⟨73, 81, 12769811, 19, 3, 27, 159803, 0, 4, 177147⟩,
  ⟨75, 81, 1457683, 19, 3, 3, 86479, 7, 3, 729⟩, ⟨76, 81, 13294099, 19, 3, 27, 166364, 0, 4, 177147⟩, ⟨78, 81, 9095699, 20, 3, 9, 202355, 5, 4, 6561⟩,
  ⟨79, 81, 4606129, 19, 3, 9, 24566035, 23, 3, 3⟩, ⟨98, 243, 5078155, 22, 3, 3, 254195, 5, 3, 19683⟩, ⟨115, 243, 1675795, 17, 3, 27, 744799, 19, 4, 3⟩,
  ⟨134, 243, 433895, 18, 3, 3, 274571, 11, 3, 243⟩, ⟨137, 243, 31939091, 21, 3, 27, 887197, 19, 3, 3⟩, ⟨151, 243, 8800433, 19, 3, 27, 62580875, 25, 3, 3⟩,
  ⟨161, 243, 2085083, 20, 3, 3, 329867, 11, 3, 243⟩, ⟨179, 243, 9272459, 22, 3, 3, 464147, 5, 3, 19683⟩, ⟨196, 243, 2855443, 17, 3, 27, 634543, 18, 3, 3⟩,
  ⟨205, 243, 11946161, 19, 3, 27, 84950483, 25, 3, 3⟩, ⟨215, 243, 5568259, 21, 3, 3, 293639, 12, 3, 81⟩, ⟨232, 243, 13519025, 19, 3, 27, 96135307, 25, 3, 3⟩,
  ⟨313, 729, 10807439, 23, 3, 3, 360655, 7, 3, 6561⟩, ⟨367, 729, 38014723, 23, 3, 9, 422863, 7, 3, 6561⟩, ⟨556, 729, 19196047, 23, 3, 3, 640591, 7, 3, 6561⟩
]

def certs2 : List Cert2 := certs2a ++ certs2b

set_option maxRecDepth 200000 in
theorem certs1_valid : ∀ C ∈ certs1, C.Valid := by decide +kernel

set_option maxRecDepth 200000 in
theorem certs2a_valid : ∀ C ∈ certs2a, C.Valid := by decide +kernel

set_option maxRecDepth 200000 in
theorem certs2b_valid : ∀ C ∈ certs2b, C.Valid := by decide +kernel

theorem certs2_valid : ∀ C ∈ certs2, C.Valid := fun C h =>
  (List.mem_append.mp h).elim (certs2a_valid C) (certs2b_valid C)

private def covered729 : Bool :=
  (List.range 729).all fun r =>
    certs1.any (fun C => decide (r % C.m = C.k0)) ||
    certs2.any (fun C => decide (r % C.m = C.k0))

set_option maxRecDepth 200000 in
private theorem covered729_ok : covered729 = true := by decide +kernel

private theorem certs1_dvd729 : ∀ C ∈ certs1, C.m ∣ 729 := by decide +kernel

private theorem certs2_dvd729 : ∀ C ∈ certs2, C.m ∣ 729 := by decide +kernel

/-- Upward parent comparison for every `k : ℕ`, from `DownUnit 3 P` alone. -/
theorem up_parent {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (du : DownUnit 3 P) (k : ℕ) :
    P (10 + 144 * k) → P (9 * (10 + 144 * k) - 1) := by
  have hr : k % 729 ∈ List.range 729 := List.mem_range.mpr (Nat.mod_lt k (by decide))
  have hcov := List.all_eq_true.mp (by simpa only [covered729] using covered729_ok) (k % 729) hr
  simp only [Bool.or_eq_true] at hcov
  rcases hcov with h1 | h2
  · obtain ⟨C, hC, hmod⟩ := List.any_eq_true.mp h1
    have hmod' : (k % 729) % C.m = C.k0 := of_decide_eq_true hmod
    have hkm : k % C.m = C.k0 := by
      rwa [Nat.mod_mod_of_dvd k (certs1_dvd729 C hC)] at hmod'
    have ek : k = C.k0 + C.m * (k / C.m) := by rw [← hkm]; exact (Nat.mod_add_div k C.m).symm
    rw [ek]
    exact C.up inv du (certs1_valid C hC) (k / C.m)
  · obtain ⟨C, hC, hmod⟩ := List.any_eq_true.mp h2
    have hmod' : (k % 729) % C.m = C.k0 := of_decide_eq_true hmod
    have hkm : k % C.m = C.k0 := by
      rwa [Nat.mod_mod_of_dvd k (certs2_dvd729 C hC)] at hmod'
    have ek : k = C.k0 + C.m * (k / C.m) := by rw [← hkm]; exact (Nat.mod_add_div k C.m).symm
    rw [ek]
    exact C.up inv du (certs2_valid C hC) (k / C.m)

/-- Both parent comparisons on every `10 + 144k` follow from `DownUnit 3 P` alone. -/
theorem parent_agreement_of_downUnit_three {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (du : DownUnit 3 P) (k : ℕ) :
    P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1) :=
  ⟨up_parent inv du k, down_parent inv du k⟩

/-! ## Section 5: Main equivalences with the Collatz conjecture -/

/-- **`DownUnit 3` implies Collatz.** -/
theorem reachesOne_of_downUnit_three (du : DownUnit 3 ReachesOne) :
    ∀ n : ℕ, 0 < n → ReachesOne n := by
  apply OneFamilyPaperSourceRule.reachesOne_of_S
  intro b _ sp
  have eq : b = 10 + 144 * (b / 144) := TriplingSparsePivotWallet.sparse_index sp
  rw [eq]
  exact parent_agreement_of_downUnit_three
    OneFamilyChainEndToEnd.reachesOne_shortcut_invariant du (b / 144)

/-- **Collatz ⇔ `DownUnit 3 ReachesOne`.** -/
theorem collatz_iff_downUnit_three :
    (∀ n, 0 < n → ReachesOne n) ↔ DownUnit 3 ReachesOne :=
  ⟨fun h W _ hW _ _ _ => h W hW, reachesOne_of_downUnit_three⟩

/-- **Collatz ⇔ `Forward` on even indices `u = 2v` (`R (8v - 1) → R (128v - 1)`).** -/
theorem collatz_iff_forwardEven :
    (∀ n, 0 < n → ReachesOne n) ↔ ForwardEven ReachesOne :=
  ⟨fun h v hv _ => h (128 * v - 1) (by omega), fun fwd =>
    reachesOne_of_downUnit_three
      (downUnit_of_forwardEven OneFamilyChainEndToEnd.reachesOne_shortcut_invariant fwd)⟩

/-- **Collatz ⇔ `Forward` on multiples of 3 (`R (12q - 1) → R (192q - 1)`, complement of `3 ∤ u`).** -/
theorem collatz_iff_forwardMulThree :
    (∀ n, 0 < n → ReachesOne n) ↔ ForwardMulThree ReachesOne := by
  rw [collatz_iff_forwardEven,
    forwardEven_iff_mulThree OneFamilyChainEndToEnd.reachesOne_shortcut_invariant]

/-- **Collatz ⇔ `Forward` on `u ≡ 3 (mod 6)` (density `1/6`, 4× thinner than `ForwardThreeTransfer`).** -/
theorem collatz_iff_forwardThreeModSix :
    (∀ n, 0 < n → ReachesOne n) ↔ ForwardThreeModSix ReachesOne := by
  rw [collatz_iff_forwardEven,
    forwardEven_iff_threeModSix OneFamilyChainEndToEnd.reachesOne_shortcut_invariant]

/-- **Collatz ⇔ `Forward` on `E3` (`u ≡ 3 (mod 6)` and arms never meet at offset 4).** -/
theorem collatz_iff_forwardThreeModSix_on_E3 :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ u, E3 u → ReachesOne (4 * u - 1) → ReachesOne (64 * u - 1) := by
  rw [collatz_iff_forwardThreeModSix,
    forwardThreeModSix_iff_on_E3 OneFamilyChainEndToEnd.reachesOne_shortcut_invariant]

end CollatzConjecture.ForwardThreeModSix
