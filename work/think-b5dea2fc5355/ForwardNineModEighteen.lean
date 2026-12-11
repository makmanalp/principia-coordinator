import Collatz.Community.Ledger.ForwardThreeModSix

/-!
# Collatz ⇔ `DownUnit 4` ⇔ `Forward` restricted to `u ≡ 9 (mod 18)` (density 1/18)

Extends `ForwardThreeModSix` (`u ≡ 3 mod 6`, density `1/6`) by one full `{2, 3}`-orbit layer,
deleting 100% of both `v₂(u) + v₃(u) = 0` (`gcd(u, 6) = 1`) and `v₂(u) + v₃(u) = 1` orbits:

1. **Orbit equivalences (`ForwardFour ↔ ForwardMulNine ↔ ForwardNineModEighteen`)**:
   via `ForwardThreeTransfer.three_iff`, `Forward (2q) ↔ Forward (3q)` lifts any `4v` to
   `3^a m ≡ 9 (mod 18)` (`a = v₂(4v) ≥ 2`, `m` odd).
2. **Tower gap (`all_high_four`)**: `startFour u = 2^36 u - 7` gives a 7-grade down-shift
   from `ForwardFour` alone (`T^21 (16 * startFour u - 1) = 2^19 * 3^9 * u - 1`,
   `T^44 (256 * startFour u - 1) = 3^21 * u - 1`), yielding `AtHeight P w h ↔ AtHeight P w (h + d)`
   for all `h ≥ 21`.
3. **Cofactor descent (`downUnit_four_of_forwardFour`)**: restricting `DirectedFourCofactorTransfer`'s
   base `u(t)` to `t = 9s + 6` (where `9 ∣ u(9s + 6)`) and using `ord_(19683)(2) = 13122` yields
   `DownUnit 4 P`: `∀ W > 0, W % 3 ≠ 0 → ∀ h ≥ 4, P (2^h W - 1) → P W`.
4. **78-certificate step-down (`downUnit_three_of_four`)**:
   for even `W = 2V`, `2^3 W - 1 = 2^4 V - 1` drops directly via `DownUnit 4`; for odd `W` with
   `3 ∤ W`, 20 one-step, 33 two-step, and 25 three-step `DownUnit 4` certificates partition all
   odd ternary units mod `1458 = 2 * 3^6` to prove `P (8W - 1) → P W`, recovering `DownUnit 3 P`
   and hence Collatz via `ForwardThreeModSix.reachesOne_of_downUnit_three`.

Main exported equivalences (all sorry-free, standard axioms only):
* `collatz_iff_downUnit_four`
* `collatz_iff_forwardFour` (`∀ v > 0, R (16v - 1) → R (256v - 1)`)
* `collatz_iff_forwardMulNine` (`∀ q > 0, R (36q - 1) → R (576q - 1)`)
* `collatz_iff_forwardNineModEighteen` (`∀ u > 0, u % 18 = 9 → R (4u - 1) → R (64u - 1)`)
* `collatz_iff_forwardNineModEighteen_on_E9` (further excluding offset-4 arm meetings)
-/

namespace CollatzConjecture.ForwardNineModEighteen

open Function ForwardThreeModSix

/-- Directed gap-four rule restricted to multiples of 4 (`P (16v - 1) → P (256v - 1)`). -/
def ForwardFour (P : ℕ → Prop) : Prop :=
  ∀ v : ℕ, 0 < v → P (16 * v - 1) → P (256 * v - 1)

/-- Directed gap-four rule restricted to multiples of 9 (`P (36q - 1) → P (576q - 1)`). -/
def ForwardMulNine (P : ℕ → Prop) : Prop :=
  ∀ q : ℕ, 0 < q → P (36 * q - 1) → P (576 * q - 1)

set_option linter.dupNamespace false in
/-- Directed gap-four rule restricted to `u ≡ 9 (mod 18)` (density `1/18`). -/
def ForwardNineModEighteen (P : ℕ → Prop) : Prop :=
  ∀ u : ℕ, 0 < u → u % 18 = 9 → P (4 * u - 1) → P (64 * u - 1)

/-- Residual `u ≡ 9 (mod 18)` sources whose two arms never meet at offset 4. -/
def E9 (u : ℕ) : Prop :=
  0 < u ∧ u % 18 = 9 ∧
    ∀ t : ℕ, shortcutStep^[t + 2] (4 * u - 1) ≠ shortcutStep^[t + 6] (64 * u - 1)

/-! ## Section 1: Orbit equivalences `ForwardFour ↔ ForwardMulNine ↔ ForwardNineModEighteen` -/

private theorem transfer_pow {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (a : ℕ) :
    ∀ m : ℕ, 0 < m →
      ((P (4 * (2 ^ a * m) - 1) → P (64 * (2 ^ a * m) - 1)) ↔
       (P (4 * (3 ^ a * m) - 1) → P (64 * (3 ^ a * m) - 1))) := by
  induction a with
  | zero =>
    intro m _; simp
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
  | succ b ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem three_pow_mul_odd_mod_18 (a m : ℕ) (ha : 2 ≤ a) (hm : m % 2 = 1) :
    (3 ^ a * m) % 18 = 9 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have hodd : (3 ^ b * m) % 2 = 1 := by
    rw [Nat.mul_mod, three_pow_mod_two, hm]
  have hmul : 3 ^ (b + 2) * m = 9 * (3 ^ b * m) := by rw [pow_add]; ring
  rw [hmul]
  omega

theorem forwardFour_iff_mulNine {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ForwardFour P ↔ ForwardMulNine P := by
  constructor
  · intro h q hq
    have e := transfer_pow inv 2 q hq
    have h4 : P (4 * (2 ^ 2 * q) - 1) → P (64 * (2 ^ 2 * q) - 1) := by
      simpa only [show 4 * (2 ^ 2 * q) = 16 * q by ring, show 64 * (2 ^ 2 * q) = 256 * q by ring] using h q hq
    have h9 := e.mp h4
    simpa only [show 4 * (3 ^ 2 * q) = 36 * q by ring, show 64 * (3 ^ 2 * q) = 576 * q by ring] using h9
  · intro h v hv
    have e := transfer_pow inv 2 v hv
    have h9 : P (4 * (3 ^ 2 * v) - 1) → P (64 * (3 ^ 2 * v) - 1) := by
      simpa only [show 4 * (3 ^ 2 * v) = 36 * v by ring, show 64 * (3 ^ 2 * v) = 576 * v by ring] using h v hv
    have h4 := e.mpr h9
    simpa only [show 4 * (2 ^ 2 * v) = 16 * v by ring, show 64 * (2 ^ 2 * v) = 256 * v by ring] using h4

theorem forwardFour_iff_nineModEighteen {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ForwardFour P ↔ ForwardNineModEighteen P := by
  rw [forwardFour_iff_mulNine inv]
  constructor
  · intro h u hu h18
    have eq : u = 9 * (u / 9) := by omega
    have hq : 0 < u / 9 := by omega
    rw [eq]
    simpa only [show 4 * (9 * (u / 9)) = 36 * (u / 9) by ring,
      show 64 * (9 * (u / 9)) = 576 * (u / 9) by ring] using h (u / 9) hq
  · intro h q hq
    have e := transfer_pow inv 2 q hq
    suffices h4 : P (4 * (4 * q) - 1) → P (64 * (4 * q) - 1) by
      have h9 := e.mp (by simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using h4)
      simpa only [show 4 * (3 ^ 2 * q) = 36 * q by ring, show 64 * (3 ^ 2 * q) = 576 * q by ring] using h9
    obtain ⟨a, m, hm, hmo, heq⟩ := exists_two_pow_mul_odd (4 * q) (by omega)
    have ha : 2 ≤ a := by
      by_contra hlt
      have hcases : a = 0 ∨ a = 1 := by omega
      rcases hcases with rfl | rfl
      · simp at heq; omega
      · simp at heq; omega
    rw [heq]
    refine (transfer_pow inv a m hm).mpr ?_
    exact h (3 ^ a * m) (by positivity) (three_pow_mul_odd_mod_18 a m ha hmo)

theorem forwardNineModEighteen_iff_on_E9 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ForwardNineModEighteen P ↔ ∀ u, E9 u → P (4 * u - 1) → P (64 * u - 1) := by
  constructor
  · intro h u hE
    exact h u hE.1 hE.2.1
  · intro h u hu h18 hp
    by_cases hm : ∃ t, shortcutStep^[t + 2] (4 * u - 1) = shortcutStep^[t + 6] (64 * u - 1)
    · obtain ⟨t, ht⟩ := hm
      exact (ForwardOnE.merge_iff inv u t ht).mp hp
    · push Not at hm
      exact h u ⟨hu, h18, hm⟩ hp

/-! ## Section 2: Tower gap from `ForwardFour` (`h ≥ 21`) -/

private theorem swapFactors {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k u : ℕ) (hu : 0 < u) : P (2 ^ k * u - 1) ↔ P (3 ^ k * u - 1) := by
  have h := OneFamilyChainEndToEnd.label_iterate inv k (2 ^ k * u - 1)
  rwa [TowerJumpMod3.odd_run_carry k u hu] at h

private def startFour (u : ℕ) : ℕ := 2 ^ 36 * u - 7

private theorem traces_four {u : ℕ} (pos : 0 < u) :
    shortcutStep^[44] (256 * startFour u - 1) = 3 ^ 21 * u - 1 ∧
      shortcutStep^[21] (16 * startFour u - 1) = 2 ^ 19 * 3 ^ 9 * u - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, u = t + 1 := ⟨u - 1, by omega⟩
  constructor
  · rw [show 256 * startFour (t + 1) - 1 = 17592186042623 + 2 ^ 44 * t by unfold startFour; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[44] 17592186042623 = 10460353202 by decide +kernel,
      show shortcutSlope 44 17592186042623 = 10460353203 by decide +kernel]
    omega
  · rw [show 16 * startFour (t + 1) - 1 = 1099511627663 + 2 ^ 21 * (2 ^ 19 * t) by unfold startFour; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[21] 1099511627663 = 10319560703 by decide +kernel,
      show shortcutSlope 21 1099511627663 = 19683 by decide +kernel]
    omega

private abbrev AtHeight (P : ℕ → Prop) (w h : ℕ) := P (2 ^ h * w - 1)

private theorem up_four {P : ℕ → Prop} (fwd : ForwardFour P) {w h : ℕ}
    (wp : 0 < w) (floor : 4 ≤ h) : AtHeight P w h → AtHeight P w (h + 4) := by
  have step := fwd (2 ^ (h - 4) * w) (by positivity)
  have small : 16 * (2 ^ (h - 4) * w) = 2 ^ h * w := by
    rw [← show (2 : ℕ) ^ 4 = 16 by decide, ← Nat.mul_assoc, ← pow_add, show 4 + (h - 4) = h by omega]
  have big : 256 * (2 ^ (h - 4) * w) = 2 ^ (h + 4) * w := by
    rw [← show (2 : ℕ) ^ 8 = 256 by decide, ← Nat.mul_assoc, ← pow_add, show 8 + (h - 4) = h + 4 by omega]
  simpa only [AtHeight, small, big] using step

private theorem down_seven_four {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fwd : ForwardFour P) {w h : ℕ} (wp : 0 < w) (floor : 21 ≤ h) :
    AtHeight P w (h + 7) → AtHeight P w h := by
  let u := 2 ^ (h - 21) * w
  have pu : 0 < u := by dsimp [u]; positivity
  obtain ⟨upper, lower⟩ := traces_four pu
  have left := OneFamilyChainEndToEnd.label_iterate inv 21 (16 * startFour u - 1)
  have right := OneFamilyChainEndToEnd.label_iterate inv 44 (256 * startFour u - 1)
  rw [lower] at left
  rw [upper] at right
  have lo := swapFactors inv 9 (2 ^ 19 * u) (by positivity)
  have hi := swapFactors inv 21 u pu
  rw [show 2 ^ 9 * (2 ^ 19 * u) = 2 ^ 28 * u by ring,
    show 3 ^ 9 * (2 ^ 19 * u) = 2 ^ 19 * 3 ^ 9 * u by ring] at lo
  have transfer : P (2 ^ 28 * u - 1) → P (2 ^ 21 * u - 1) := fun l =>
    hi.mpr (right.mp (fwd _ (by unfold startFour; omega) (left.mpr (lo.mp l))))
  have small : 2 ^ 21 * u = 2 ^ h * w := by
    change 2 ^ 21 * (2 ^ (h - 21) * w) = _
    rw [← Nat.mul_assoc, ← pow_add, show 21 + (h - 21) = h by omega]
  have big : 2 ^ 28 * u = 2 ^ (h + 7) * w := by
    change 2 ^ 28 * (2 ^ (h - 21) * w) = _
    rw [← Nat.mul_assoc, ← pow_add, show 28 + (h - 21) = h + 7 by omega]
  simpa only [AtHeight, big, small] using transfer

theorem adjacent_high_four {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fwd : ForwardFour P) {w h : ℕ} (wp : 0 < w) (floor : 21 ≤ h) :
    AtHeight P w h ↔ AtHeight P w (h + 1) := by
  have rise (j : ℕ) (hj : 4 ≤ j) := @up_four P fwd w j wp hj
  have fall (j : ℕ) (hj : 21 ≤ j) := @down_seven_four P inv fwd w j wp hj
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

theorem all_high_four {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fwd : ForwardFour P) {w h : ℕ} (wp : 0 < w) (floor : 21 ≤ h) (d : ℕ) :
    AtHeight P w h ↔ AtHeight P w (h + d) := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih.trans (adjacent_high_four inv fwd wp (by omega))

/-! ## Section 3: Cofactor descent `ForwardFour P → DownUnit 4 P` -/

private theorem even_iter (a k : ℕ) : shortcutStep^[k] (2 ^ k * a) = a :=
  (CarryFreeShortcut.iterate_on_two_pow_mul a k).1

private def u9Base : ℕ := 1097086638506639581933631081781238158659169982457423591257623137

private theorem lower216_mul9 (s : ℕ) :
    shortcutStep^[15] (36 * (2 ^ 210 * s + u9Base) - 1) = 2 ^ 197 * (19683 * s + 13123) - 1 := by
  rw [show 36 * (2 ^ 210 * s + u9Base) - 1 =
      39495118986239024949610718944124573711730119368467249285274432931 + 2 ^ 15 * (9 * 2 ^ 197 * s) by
        unfold u9Base; norm_num; omega,
    shortcutIterate_add_pow,
    show shortcutStep^[15] 39495118986239024949610718944124573711730119368467249285274432931 = 2 ^ 197 * 13123 - 1 by decide +kernel,
    show shortcutSlope 15 39495118986239024949610718944124573711730119368467249285274432931 = 2187 by decide +kernel]
  norm_num
  omega

private theorem upper216_mul9 (s : ℕ) :
    shortcutStep^[216] (576 * (2 ^ 210 * s + u9Base) - 1) = 19683 * s + 13123 := by
  have pre :
      shortcutStep^[21] (576 * (2 ^ 210 * s + u9Base) - 1) = 2 ^ 195 * (19683 * s + 13123) := by
    rw [show 576 * (2 ^ 210 * s + u9Base) - 1 =
        631921903779824399193771503105993179387681909895475988564390926911 + 2 ^ 21 * (9 * 2 ^ 195 * s) by
          unfold u9Base; norm_num; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[21] 631921903779824399193771503105993179387681909895475988564390926911 = 2 ^ 195 * 13123 by decide +kernel,
      show shortcutSlope 21 631921903779824399193771503105993179387681909895475988564390926911 = 2187 by decide +kernel]
    norm_num
    omega
  rw [show 216 = 195 + 21 by decide, Function.iterate_add_apply, pre, even_iter]

private theorem order_two_19683 :
    orderOf (ZMod.unitOfCoprime (n := 19683) 2 (by decide)) = 13122 := by
  let a := ZMod.unitOfCoprime (n := 19683) 2 (by decide)
  have card : Nat.card (ZMod 19683)ˣ = 13122 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide +kernel
  have dvd : orderOf a ∣ 13122 := card ▸ orderOf_dvd_natCard a
  have cases : ∀ d : ℕ, d ∣ 13122 → d = 13122 ∨ d ∣ 6561 ∨ d ∣ 4374 := by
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
          have hc : q.Coprime 13122 := by
            rw [show (13122 : ℕ) = 2 * 3 ^ 8 by decide]
            exact hc2.mul_right (hc3.pow_right 8)
          have hqd : q ∣ 13122 := ⟨d, by linarith⟩
          have h1 : q = 1 := Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqd)
          exact hq1 h1
  rcases cases (orderOf a) dvd with eq | d6561 | d4374
  · exact eq
  · have eq := orderOf_dvd_iff_pow_eq_one.mp d6561
    have val := congrArg (fun v : (ZMod 19683)ˣ => v.val) eq
    change (2 : ZMod 19683) ^ 6561 = 1 at val
    exact False.elim ((by decide +kernel : (2 : ZMod 19683) ^ 6561 ≠ 1) val)
  · have eq := orderOf_dvd_iff_pow_eq_one.mp d4374
    have val := congrArg (fun v : (ZMod 19683)ˣ => v.val) eq
    change (2 : ZMod 19683) ^ 4374 = 1 at val
    exact False.elim ((by decide +kernel : (2 : ZMod 19683) ^ 4374 ≠ 1) val)

private theorem mul_pow_two_mod_19683 {x : ℕ} (hx : x % 3 ≠ 0) :
    ∃ j : ℕ, (2 ^ j * x) % 19683 = 13123 := by
  let a := ZMod.unitOfCoprime (n := 19683) 2 (by decide)
  have cop : x.Coprime 19683 := by
    rw [show 19683 = 3 ^ 9 by decide]
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      (fun d => hx (Nat.mod_eq_zero_of_dvd d))).symm.pow_right 9
  let b := ZMod.unitOfCoprime (n := 19683) x cop
  let c := ZMod.unitOfCoprime (n := 19683) 13123 (by decide)
  have card : Nat.card (ZMod 19683)ˣ = 13122 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide +kernel
  have all : Subgroup.zpowers a = ⊤ := Subgroup.eq_top_of_card_eq (Subgroup.zpowers a)
    ((Nat.card_zpowers a).trans (order_two_19683.trans card.symm))
  have mem : c * b⁻¹ ∈ Subgroup.zpowers a := by rw [all]; trivial
  obtain ⟨j, hj⟩ := (Submonoid.mem_powers_iff _ _).mp ((mem_powers_iff_mem_zpowers (x := a)).mpr mem)
  refine ⟨j, ?_⟩
  have assign : a ^ j * b = c := by rw [hj, mul_assoc, inv_mul_cancel, mul_one]
  have val := congrArg (fun v : (ZMod 19683)ˣ => v.val) assign
  have cast : ((2 ^ j * x : ℕ) : ZMod 19683) = ((13123 : ℕ) : ZMod 19683) := by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, a, b, c,
      ZMod.coe_unitOfCoprime, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using val
  have hv := congrArg ZMod.val cast
  simpa only [ZMod.val_natCast, show 13123 % 19683 = 13123 by decide] using hv

private theorem rise_four {P : ℕ → Prop} (fwd : ForwardFour P) {x h : ℕ}
    (xp : 0 < x) (hh : 4 ≤ h) (k : ℕ) :
    P (2 ^ h * x - 1) → P (2 ^ (h + 4 * k) * x - 1) := by
  intro good
  induction k with
  | zero => simpa using good
  | succ k ih =>
    have hstep := @up_four P fwd x (h + 4 * k) xp (by omega) ih
    simpa only [AtHeight, show h + 4 * k + 4 = h + 4 * (k + 1) by omega] using hstep

/-- `ForwardFour P` implies `DownUnit 4 P`. -/
theorem downUnit_four_of_forwardFour {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fwd : ForwardFour P) : DownUnit 4 P := by
  intro W h hW hunit hh good
  have fwd9 : ForwardMulNine P := (forwardFour_iff_mulNine inv).mp fwd
  obtain ⟨j, hj⟩ := mul_pow_two_mod_19683 hunit
  let y := 2 ^ j * W
  have yform : y = 19683 * (y / 19683) + 13123 := by change y % 19683 = 13123 at hj; omega
  let s := y / 19683
  let q := 2 ^ 210 * s + u9Base
  have label := OneFamilyChainEndToEnd.label_iterate inv
  have up := rise_four fwd hW hh (197 + j) good
  have hi := all_high_four inv fwd (w := W) (h := 197 + j) hW (by omega)
    (h + 4 * (197 + j) - (197 + j))
  rw [show 197 + j + (h + 4 * (197 + j) - (197 + j)) = h + 4 * (197 + j) by omega] at hi
  have lower : P (2 ^ 197 * y - 1) := by
    change P (2 ^ 197 * (2 ^ j * W) - 1)
    rw [← Nat.mul_assoc, ← pow_add]
    exact hi.mpr up
  have left : P (36 * q - 1) ↔ P (2 ^ 197 * y - 1) := by
    have e := label 15 (36 * q - 1)
    change P (36 * q - 1) ↔ P (shortcutStep^[15] (36 * (2 ^ 210 * s + u9Base) - 1)) at e
    rwa [lower216_mul9, ← yform] at e
  have right : P (576 * q - 1) ↔ P y := by
    have e := label 216 (576 * q - 1)
    change P (576 * q - 1) ↔ P (shortcutStep^[216] (576 * (2 ^ 210 * s + u9Base) - 1)) at e
    rwa [upper216_mul9, ← yform] at e
  have hy := right.mp (fwd9 q (by dsimp [q, u9Base]; positivity) (left.mpr lower))
  have finish := label j y
  rw [show shortcutStep^[j] y = W from even_iter W j] at finish
  exact finish.mp hy

/-! ## Section 4: 78-certificate step-down `DownUnit 4 P → DownUnit 3 P` -/

private theorem T4_eight_sub_one {w0 m : ℕ} (ho : w0 % 2 = 1) (t : ℕ) :
    shortcutStep^[4] (8 * (w0 + 2 * m * t) - 1) = (27 * w0 - 1) / 2 + 27 * m * t := by
  rw [show 2 * m * t = 2 * (m * t) by ring, show 27 * m * t = 27 * (m * t) by ring]
  generalize m * t = k
  have h1 : shortcutStep^[3] (2 ^ 3 * (w0 + 2 * k) - 1) = 3 ^ 3 * (w0 + 2 * k) - 1 :=
    TowerJumpMod3.odd_run_carry 3 (w0 + 2 * k) (by omega)
  have h4 : shortcutStep^[4] (8 * (w0 + 2 * k) - 1) =
      shortcutStep (3 ^ 3 * (w0 + 2 * k) - 1) := by
    rw [show (4 : ℕ) = 3 + 1 by decide, Function.iterate_succ_apply']
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using congrArg shortcutStep h1
  rw [h4]
  have hev : Even (3 ^ 3 * (w0 + 2 * k) - 1) := by
    rw [Nat.even_iff]; omega
  unfold shortcutStep
  rw [ite_eq_left hev]
  omega

private theorem T1_odd {w0 m : ℕ} (ho : w0 % 2 = 1) (t : ℕ) :
    shortcutStep (w0 + 2 * m * t) = (3 * w0 + 1) / 2 + 3 * m * t := by
  rw [show 2 * m * t = 2 * (m * t) by ring, show 3 * m * t = 3 * (m * t) by ring]
  generalize m * t = k
  have hodd : ¬ Even (w0 + 2 * k) := by
    rw [Nat.even_iff]; omega
  unfold shortcutStep
  rw [ite_eq_right hodd]
  omega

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

structure D1Cert where
  w0 : ℕ
  m : ℕ
  U1 : ℕ
  s1 : ℕ
  h1 : ℕ
  q1 : ℕ

def D1Cert.Valid (C : D1Cert) : Prop :=
  C.w0 % 2 = 1 ∧ 0 < C.U1 ∧ C.U1 % 3 ≠ 0 ∧ 4 ≤ C.h1 ∧ 3 ∣ C.q1 ∧
  shortcutStep^[C.s1 + C.h1] (2 ^ C.h1 * C.U1 - 1) = (27 * C.w0 - 1) / 2 ∧
  shortcutSlope (C.s1 + C.h1) (2 ^ C.h1 * C.U1 - 1) * C.q1 = 27 * C.m ∧
  shortcutStep^[C.s1] C.U1 = (3 * C.w0 + 1) / 2 ∧
  shortcutSlope C.s1 C.U1 * C.q1 = 3 * C.m

instance (C : D1Cert) : Decidable C.Valid := by unfold D1Cert.Valid; infer_instance

theorem D1Cert.step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (du : DownUnit 4 P) (C : D1Cert) (hv : C.Valid) (t : ℕ) :
    P (8 * (C.w0 + 2 * C.m * t) - 1) → P (C.w0 + 2 * C.m * t) := by
  obtain ⟨ho, hU, hU3, hh, hq, hL1, hL2, hR1, hR2⟩ := hv
  have label := OneFamilyChainEndToEnd.label_iterate inv
  let Ut := C.U1 + 2 ^ C.s1 * (C.q1 * t)
  have hLeft : shortcutStep^[C.s1 + C.h1] (2 ^ C.h1 * Ut - 1) =
      shortcutStep^[4] (8 * (C.w0 + 2 * C.m * t) - 1) := by
    rw [T4_eight_sub_one ho t]
    dsimp only [Ut]
    rw [pow_mul_sub_one_add C.h1 C.s1 C.U1 C.q1 t hU, shortcutIterate_add_pow,
      hL1, ← Nat.mul_assoc, hL2]
  have hRight : shortcutStep^[C.s1] Ut = shortcutStep (C.w0 + 2 * C.m * t) := by
    rw [T1_odd ho t]
    dsimp only [Ut]
    rw [shortcutIterate_add_pow, hR1, ← Nat.mul_assoc, hR2]
  intro p8
  have pHi : P (2 ^ C.h1 * Ut - 1) :=
    (label (C.s1 + C.h1) _).mpr (hLeft.symm ▸ (label 4 _).mp p8)
  have pU : P Ut := du Ut C.h1 (by dsimp [Ut]; omega)
    (mod_three_ne_zero_add C.U1 (2 ^ C.s1) C.q1 t hU3 hq) hh pHi
  exact (inv _).mpr (hRight ▸ (label C.s1 Ut).mp pU)

structure D2Cert where
  w0 : ℕ
  m : ℕ
  U1 : ℕ
  s1 : ℕ
  h1 : ℕ
  q1 : ℕ
  U2 : ℕ
  s2 : ℕ
  h2 : ℕ
  q2 : ℕ

def D2Cert.Valid (C : D2Cert) : Prop :=
  C.w0 % 2 = 1 ∧
  0 < C.U1 ∧ C.U1 % 3 ≠ 0 ∧ 4 ≤ C.h1 ∧ 3 ∣ C.q1 ∧
  0 < C.U2 ∧ C.U2 % 3 ≠ 0 ∧ 4 ≤ C.h2 ∧ 3 ∣ C.q2 ∧
  shortcutStep^[C.s1 + C.h1] (2 ^ C.h1 * C.U1 - 1) = (27 * C.w0 - 1) / 2 ∧
  shortcutSlope (C.s1 + C.h1) (2 ^ C.h1 * C.U1 - 1) * C.q1 = 27 * C.m ∧
  shortcutStep^[C.s1] C.U1 = shortcutStep^[C.s2 + C.h2] (2 ^ C.h2 * C.U2 - 1) ∧
  shortcutSlope C.s1 C.U1 * C.q1 = shortcutSlope (C.s2 + C.h2) (2 ^ C.h2 * C.U2 - 1) * C.q2 ∧
  shortcutStep^[C.s2] C.U2 = (3 * C.w0 + 1) / 2 ∧
  shortcutSlope C.s2 C.U2 * C.q2 = 3 * C.m

instance (C : D2Cert) : Decidable C.Valid := by unfold D2Cert.Valid; infer_instance

theorem D2Cert.step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (du : DownUnit 4 P) (C : D2Cert) (hv : C.Valid) (t : ℕ) :
    P (8 * (C.w0 + 2 * C.m * t) - 1) → P (C.w0 + 2 * C.m * t) := by
  obtain ⟨ho, hU1, hU13, hh1, hq1, hU2, hU23, hh2, hq2, hL1, hL2, hM1, hM2, hR1, hR2⟩ := hv
  have label := OneFamilyChainEndToEnd.label_iterate inv
  let Ut1 := C.U1 + 2 ^ C.s1 * (C.q1 * t)
  let Ut2 := C.U2 + 2 ^ C.s2 * (C.q2 * t)
  have hLeft : shortcutStep^[C.s1 + C.h1] (2 ^ C.h1 * Ut1 - 1) =
      shortcutStep^[4] (8 * (C.w0 + 2 * C.m * t) - 1) := by
    rw [T4_eight_sub_one ho t]
    dsimp only [Ut1]
    rw [pow_mul_sub_one_add C.h1 C.s1 C.U1 C.q1 t hU1, shortcutIterate_add_pow,
      hL1, ← Nat.mul_assoc, hL2]
  have hMid : shortcutStep^[C.s1] Ut1 = shortcutStep^[C.s2 + C.h2] (2 ^ C.h2 * Ut2 - 1) := by
    dsimp only [Ut1, Ut2]
    rw [pow_mul_sub_one_add C.h2 C.s2 C.U2 C.q2 t hU2,
      shortcutIterate_add_pow, shortcutIterate_add_pow,
      hM1, ← Nat.mul_assoc, ← Nat.mul_assoc, hM2]
  have hRight : shortcutStep^[C.s2] Ut2 = shortcutStep (C.w0 + 2 * C.m * t) := by
    rw [T1_odd ho t]
    dsimp only [Ut2]
    rw [shortcutIterate_add_pow, hR1, ← Nat.mul_assoc, hR2]
  intro p8
  have pHi1 : P (2 ^ C.h1 * Ut1 - 1) :=
    (label (C.s1 + C.h1) _).mpr (hLeft.symm ▸ (label 4 _).mp p8)
  have pU1 : P Ut1 := du Ut1 C.h1 (by dsimp [Ut1]; omega)
    (mod_three_ne_zero_add C.U1 (2 ^ C.s1) C.q1 t hU13 hq1) hh1 pHi1
  have pHi2 : P (2 ^ C.h2 * Ut2 - 1) :=
    (label (C.s2 + C.h2) _).mpr (hMid ▸ (label C.s1 Ut1).mp pU1)
  have pU2 : P Ut2 := du Ut2 C.h2 (by dsimp [Ut2]; omega)
    (mod_three_ne_zero_add C.U2 (2 ^ C.s2) C.q2 t hU23 hq2) hh2 pHi2
  exact (inv _).mpr (hRight ▸ (label C.s2 Ut2).mp pU2)

structure D3Cert where
  w0 : ℕ
  m : ℕ
  U1 : ℕ
  s1 : ℕ
  h1 : ℕ
  q1 : ℕ
  U2 : ℕ
  s2 : ℕ
  h2 : ℕ
  q2 : ℕ
  U3 : ℕ
  s3 : ℕ
  h3 : ℕ
  q3 : ℕ

def D3Cert.Valid (C : D3Cert) : Prop :=
  C.w0 % 2 = 1 ∧
  0 < C.U1 ∧ C.U1 % 3 ≠ 0 ∧ 4 ≤ C.h1 ∧ 3 ∣ C.q1 ∧
  0 < C.U2 ∧ C.U2 % 3 ≠ 0 ∧ 4 ≤ C.h2 ∧ 3 ∣ C.q2 ∧
  0 < C.U3 ∧ C.U3 % 3 ≠ 0 ∧ 4 ≤ C.h3 ∧ 3 ∣ C.q3 ∧
  shortcutStep^[C.s1 + C.h1] (2 ^ C.h1 * C.U1 - 1) = (27 * C.w0 - 1) / 2 ∧
  shortcutSlope (C.s1 + C.h1) (2 ^ C.h1 * C.U1 - 1) * C.q1 = 27 * C.m ∧
  shortcutStep^[C.s1] C.U1 = shortcutStep^[C.s2 + C.h2] (2 ^ C.h2 * C.U2 - 1) ∧
  shortcutSlope C.s1 C.U1 * C.q1 = shortcutSlope (C.s2 + C.h2) (2 ^ C.h2 * C.U2 - 1) * C.q2 ∧
  shortcutStep^[C.s2] C.U2 = shortcutStep^[C.s3 + C.h3] (2 ^ C.h3 * C.U3 - 1) ∧
  shortcutSlope C.s2 C.U2 * C.q2 = shortcutSlope (C.s3 + C.h3) (2 ^ C.h3 * C.U3 - 1) * C.q3 ∧
  shortcutStep^[C.s3] C.U3 = (3 * C.w0 + 1) / 2 ∧
  shortcutSlope C.s3 C.U3 * C.q3 = 3 * C.m

instance (C : D3Cert) : Decidable C.Valid := by unfold D3Cert.Valid; infer_instance

theorem D3Cert.step {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (du : DownUnit 4 P) (C : D3Cert) (hv : C.Valid) (t : ℕ) :
    P (8 * (C.w0 + 2 * C.m * t) - 1) → P (C.w0 + 2 * C.m * t) := by
  obtain ⟨ho, hU1, hU13, hh1, hq1, hU2, hU23, hh2, hq2, hU3, hU33, hh3, hq3,
    hL1, hL2, hM1, hM2, hN1, hN2, hR1, hR2⟩ := hv
  have label := OneFamilyChainEndToEnd.label_iterate inv
  let Ut1 := C.U1 + 2 ^ C.s1 * (C.q1 * t)
  let Ut2 := C.U2 + 2 ^ C.s2 * (C.q2 * t)
  let Ut3 := C.U3 + 2 ^ C.s3 * (C.q3 * t)
  have hLeft : shortcutStep^[C.s1 + C.h1] (2 ^ C.h1 * Ut1 - 1) =
      shortcutStep^[4] (8 * (C.w0 + 2 * C.m * t) - 1) := by
    rw [T4_eight_sub_one ho t]
    dsimp only [Ut1]
    rw [pow_mul_sub_one_add C.h1 C.s1 C.U1 C.q1 t hU1, shortcutIterate_add_pow,
      hL1, ← Nat.mul_assoc, hL2]
  have hMid1 : shortcutStep^[C.s1] Ut1 = shortcutStep^[C.s2 + C.h2] (2 ^ C.h2 * Ut2 - 1) := by
    dsimp only [Ut1, Ut2]
    rw [pow_mul_sub_one_add C.h2 C.s2 C.U2 C.q2 t hU2,
      shortcutIterate_add_pow, shortcutIterate_add_pow,
      hM1, ← Nat.mul_assoc, ← Nat.mul_assoc, hM2]
  have hMid2 : shortcutStep^[C.s2] Ut2 = shortcutStep^[C.s3 + C.h3] (2 ^ C.h3 * Ut3 - 1) := by
    dsimp only [Ut2, Ut3]
    rw [pow_mul_sub_one_add C.h3 C.s3 C.U3 C.q3 t hU3,
      shortcutIterate_add_pow, shortcutIterate_add_pow,
      hN1, ← Nat.mul_assoc, ← Nat.mul_assoc, hN2]
  have hRight : shortcutStep^[C.s3] Ut3 = shortcutStep (C.w0 + 2 * C.m * t) := by
    rw [T1_odd ho t]
    dsimp only [Ut3]
    rw [shortcutIterate_add_pow, hR1, ← Nat.mul_assoc, hR2]
  intro p8
  have pHi1 : P (2 ^ C.h1 * Ut1 - 1) :=
    (label (C.s1 + C.h1) _).mpr (hLeft.symm ▸ (label 4 _).mp p8)
  have pU1 : P Ut1 := du Ut1 C.h1 (by dsimp [Ut1]; omega)
    (mod_three_ne_zero_add C.U1 (2 ^ C.s1) C.q1 t hU13 hq1) hh1 pHi1
  have pHi2 : P (2 ^ C.h2 * Ut2 - 1) :=
    (label (C.s2 + C.h2) _).mpr (hMid1 ▸ (label C.s1 Ut1).mp pU1)
  have pU2 : P Ut2 := du Ut2 C.h2 (by dsimp [Ut2]; omega)
    (mod_three_ne_zero_add C.U2 (2 ^ C.s2) C.q2 t hU23 hq2) hh2 pHi2
  have pHi3 : P (2 ^ C.h3 * Ut3 - 1) :=
    (label (C.s3 + C.h3) _).mpr (hMid2 ▸ (label C.s2 Ut2).mp pU2)
  have pU3 : P Ut3 := du Ut3 C.h3 (by dsimp [Ut3]; omega)
    (mod_three_ne_zero_add C.U3 (2 ^ C.s3) C.q3 t hU33 hq3) hh3 pHi3
  exact (inv _).mpr (hRight ▸ (label C.s3 Ut3).mp pU3)

def d1Certs : List D1Cert := [
  ⟨5, 243, 497, 14, 4, 3⟩, ⟨17, 81, 241, 8, 4, 9⟩, ⟨25, 81, 473, 10, 4, 3⟩, ⟨35, 81, 497, 8, 4, 9⟩,
  ⟨53, 81, 3013, 10, 4, 9⟩, ⟨71, 81, 1009, 8, 4, 9⟩, ⟨79, 81, 2993, 11, 4, 3⟩, ⟨89, 81, 1265, 8, 4, 9⟩,
  ⟨107, 81, 6085, 10, 4, 9⟩, ⟨113, 243, 22849, 15, 4, 3⟩, ⟨121, 243, 12229, 14, 4, 3⟩, ⟨125, 81, 1777, 8, 4, 9⟩,
  ⟨133, 81, 2521, 10, 4, 3⟩, ⟨143, 81, 2033, 8, 4, 9⟩, ⟨161, 81, 9157, 10, 4, 9⟩, ⟨167, 243, 67525, 16, 4, 3⟩,
  ⟨283, 243, 7153, 12, 4, 3⟩, ⟨329, 243, 33265, 14, 4, 3⟩, ⟨437, 243, 88385, 15, 4, 3⟩, ⟨445, 243, 11249, 12, 4, 3⟩
]

def d2Certs : List D2Cert := [
  ⟨1, 81, 73, 12, 4, 3, 1, 1, 5, 81⟩, ⟨11, 81, 6641, 15, 4, 3, 11, 1, 4, 81⟩, ⟨23, 81, 6961, 14, 4, 3, 23, 1, 4, 81⟩,
  ⟨31, 81, 4697, 13, 4, 3, 31, 1, 5, 81⟩, ⟨41, 243, 16571, 16, 4, 3, 437, 6, 4, 81⟩, ⟨55, 81, 4169, 12, 4, 3, 55, 1, 5, 81⟩,
  ⟨59, 243, 47705, 17, 4, 3, 629, 6, 4, 81⟩, ⟨65, 81, 39409, 15, 4, 3, 65, 1, 4, 81⟩, ⟨67, 243, 27089, 16, 4, 3, 67, 1, 5, 243⟩,
  ⟨77, 81, 23345, 14, 4, 3, 77, 1, 4, 81⟩, ⟨83, 729, 178997, 20, 4, 3, 2105, 12, 4, 9⟩, ⟨85, 81, 12889, 13, 4, 3, 85, 1, 5, 81⟩,
  ⟨95, 81, 115249, 16, 4, 3, 1013, 6, 4, 27⟩, ⟨103, 81, 15617, 13, 4, 3, 103, 1, 4, 81⟩, ⟨119, 81, 288709, 17, 4, 3, 119, 1, 4, 81⟩,
  ⟨131, 81, 317881, 17, 4, 3, 1397, 6, 4, 27⟩, ⟨139, 81, 168625, 16, 4, 3, 2635, 10, 4, 3⟩, ⟨149, 81, 180785, 16, 4, 3, 1589, 6, 4, 27⟩,
  ⟨157, 81, 23809, 13, 4, 3, 157, 1, 4, 81⟩, ⟨203, 243, 656857, 19, 4, 3, 2165, 6, 4, 81⟩, ⟨211, 243, 10667, 13, 4, 3, 211, 1, 5, 243⟩,
  ⟨221, 243, 178777, 17, 4, 3, 2357, 6, 4, 81⟩, ⟨229, 243, 370501, 18, 4, 3, 229, 1, 5, 243⟩, ⟨337, 243, 272561, 17, 4, 3, 2129, 10, 4, 3⟩,
  ⟨365, 243, 147643, 16, 4, 3, 3893, 6, 4, 81⟩, ⟨373, 243, 18859, 13, 4, 3, 373, 1, 5, 243⟩, ⟨383, 243, 1239217, 19, 4, 3, 38725, 14, 4, 3⟩,
  ⟨391, 243, 158161, 16, 4, 3, 391, 1, 5, 243⟩, ⟨407, 729, 439001, 19, 4, 3, 407, 1, 4, 729⟩, ⟨569, 729, 306865, 18, 4, 3, 569, 1, 4, 729⟩,
  ⟨893, 729, 963289, 19, 4, 3, 893, 1, 4, 729⟩, ⟨1055, 729, 569009, 18, 4, 3, 1055, 1, 4, 729⟩, ⟨1379, 729, 2975153, 20, 4, 3, 1379, 1, 4, 729⟩
]

def d3Certs : List D3Cert := [
  ⟨7, 81, 4225, 15, 4, 3, 3569, 10, 4, 81, 7, 1, 4, 81⟩, ⟨13, 243, 83905, 20, 4, 3, 6641, 10, 4, 243, 13, 1, 4, 243⟩,
  ⟨19, 81, 11507, 15, 4, 3, 9713, 10, 4, 81, 19, 1, 4, 81⟩, ⟨29, 81, 280753, 19, 4, 3, 17548, 15, 4, 3, 29, 1, 4, 81⟩,
  ⟨37, 81, 67289, 15, 4, 9, 18929, 10, 4, 81, 37, 1, 4, 81⟩, ⟨43, 81, 208561, 18, 4, 3, 22001, 10, 4, 81, 43, 1, 4, 81⟩,
  ⟨47, 243, 593, 11, 4, 3, 5377, 11, 4, 27, 1009, 7, 4, 81⟩, ⟨49, 243, 316913, 20, 4, 3, 25073, 10, 4, 243, 49, 1, 4, 243⟩,
  ⟨61, 81, 73985, 16, 4, 3, 31217, 10, 4, 81, 61, 1, 4, 81⟩, ⟨73, 81, 44275, 15, 4, 3, 37361, 10, 4, 81, 73, 1, 4, 81⟩,
  ⟨91, 81, 165593, 15, 4, 9, 46577, 10, 4, 81, 91, 1, 4, 81⟩, ⟨97, 81, 470705, 18, 4, 3, 49649, 10, 4, 81, 97, 1, 4, 81⟩,
  ⟨101, 81, 61265, 15, 4, 3, 51697, 10, 4, 81, 101, 1, 4, 81⟩, ⟨109, 81, 198361, 15, 4, 9, 55793, 10, 4, 81, 109, 1, 4, 81⟩,
  ⟨115, 81, 69761, 15, 4, 3, 58865, 10, 4, 81, 115, 1, 4, 81⟩, ⟨127, 81, 462257, 16, 4, 9, 65009, 10, 4, 81, 127, 1, 4, 81⟩,
  ⟨137, 81, 1329329, 19, 4, 3, 83084, 15, 4, 3, 137, 1, 4, 81⟩, ⟨145, 81, 263897, 15, 4, 9, 74225, 10, 4, 81, 145, 1, 4, 81⟩,
  ⟨151, 81, 137393, 14, 4, 9, 549629, 16, 4, 9, 2147, 8, 6, 9⟩, ⟨155, 81, 94033, 15, 4, 3, 79345, 10, 4, 81, 155, 1, 4, 81⟩,
  ⟨175, 243, 1132481, 20, 4, 3, 89585, 10, 4, 243, 175, 1, 4, 243⟩, ⟨209, 243, 2641, 11, 4, 3, 23809, 11, 4, 27, 4465, 7, 4, 81⟩,
  ⟨245, 243, 792635, 19, 4, 3, 99080, 16, 4, 3, 245, 1, 4, 243⟩, ⟨275, 243, 32035505, 21, 4, 27, 950273, 8, 4, 6561, 222469, 17, 4, 3⟩,
  ⟨371, 243, 600281, 18, 4, 3, 189937, 10, 4, 243, 371, 1, 4, 243⟩
]

set_option maxRecDepth 200000 in
theorem d1Certs_valid : ∀ C ∈ d1Certs, C.Valid := by decide +kernel

set_option maxRecDepth 200000 in
theorem d2Certs_valid : ∀ C ∈ d2Certs, C.Valid := by decide +kernel

set_option maxRecDepth 200000 in
theorem d3Certs_valid : ∀ C ∈ d3Certs, C.Valid := by decide +kernel

private def covered1458 : Bool :=
  (List.range 1458).all fun r =>
    if r % 2 = 1 ∧ r % 3 ≠ 0 then
      d1Certs.any (fun C => decide (r % (2 * C.m) = C.w0)) ||
      d2Certs.any (fun C => decide (r % (2 * C.m) = C.w0)) ||
      d3Certs.any (fun C => decide (r % (2 * C.m) = C.w0))
    else true

set_option maxRecDepth 200000 in
private theorem covered1458_ok : covered1458 = true := by decide +kernel

private theorem d1_dvd1458 : ∀ C ∈ d1Certs, 2 * C.m ∣ 1458 := by decide +kernel
private theorem d2_dvd1458 : ∀ C ∈ d2Certs, 2 * C.m ∣ 1458 := by decide +kernel
private theorem d3_dvd1458 : ∀ C ∈ d3Certs, 2 * C.m ∣ 1458 := by decide +kernel

/-- **`DownUnit 4` implies `DownUnit 3` for every shortcut-invariant `P`.** -/
theorem downUnit_three_of_four {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (du : DownUnit 4 P) : DownUnit 3 P := by
  intro W h hW hW3 hh pHi
  by_cases hh4 : 4 ≤ h
  · exact du W h hW hW3 hh4 pHi
  · have hh3 : h = 3 := by omega
    subst hh3
    by_cases hev : W % 2 = 0
    · let V := W / 2
      have hW2 : W = 2 * V := by dsimp [V]; omega
      have hV : 0 < V := by dsimp [V]; omega
      have hV3 : V % 3 ≠ 0 := by omega
      have h16 : 2 ^ 3 * W - 1 = 2 ^ 4 * V - 1 := by rw [hW2]; omega
      rw [h16] at pHi
      have pV : P V := du V 4 hV hV3 le_rfl pHi
      have hs : shortcutStep (2 * V) = V := by
        unfold shortcutStep; rw [ite_eq_left (even_two_mul V)]; omega
      rw [hW2]
      exact (inv (2 * V)).mpr (by rw [hs]; exact pV)
    · have hodd : W % 2 = 1 := by omega
      have hr : W % 1458 ∈ List.range 1458 := List.mem_range.mpr (Nat.mod_lt W (by decide))
      have hcov := List.all_eq_true.mp (by simpa only [covered1458] using covered1458_ok) (W % 1458) hr
      have hcond : (W % 1458) % 2 = 1 ∧ (W % 1458) % 3 ≠ 0 := by omega
      rw [ite_eq_left hcond] at hcov
      simp only [Bool.or_eq_true] at hcov
      have p8 : P (8 * W - 1) := by simpa only [show (2 : ℕ) ^ 3 = 8 by decide] using pHi
      rcases hcov with (h1 | h2) | h3
      · obtain ⟨C, hC, hmod⟩ := List.any_eq_true.mp h1
        have hmod' : (W % 1458) % (2 * C.m) = C.w0 := of_decide_eq_true hmod
        have hWm : W % (2 * C.m) = C.w0 := by
          rwa [Nat.mod_mod_of_dvd W (d1_dvd1458 C hC)] at hmod'
        have eW : W = C.w0 + 2 * C.m * (W / (2 * C.m)) := by
          rw [← hWm]; exact (Nat.mod_add_div W (2 * C.m)).symm
        rw [eW] at p8 ⊢
        exact C.step inv du (d1Certs_valid C hC) (W / (2 * C.m)) p8
      · obtain ⟨C, hC, hmod⟩ := List.any_eq_true.mp h2
        have hmod' : (W % 1458) % (2 * C.m) = C.w0 := of_decide_eq_true hmod
        have hWm : W % (2 * C.m) = C.w0 := by
          rwa [Nat.mod_mod_of_dvd W (d2_dvd1458 C hC)] at hmod'
        have eW : W = C.w0 + 2 * C.m * (W / (2 * C.m)) := by
          rw [← hWm]; exact (Nat.mod_add_div W (2 * C.m)).symm
        rw [eW] at p8 ⊢
        exact C.step inv du (d2Certs_valid C hC) (W / (2 * C.m)) p8
      · obtain ⟨C, hC, hmod⟩ := List.any_eq_true.mp h3
        have hmod' : (W % 1458) % (2 * C.m) = C.w0 := of_decide_eq_true hmod
        have hWm : W % (2 * C.m) = C.w0 := by
          rwa [Nat.mod_mod_of_dvd W (d3_dvd1458 C hC)] at hmod'
        have eW : W = C.w0 + 2 * C.m * (W / (2 * C.m)) := by
          rw [← hWm]; exact (Nat.mod_add_div W (2 * C.m)).symm
        rw [eW] at p8 ⊢
        exact C.step inv du (d3Certs_valid C hC) (W / (2 * C.m)) p8

/-! ## Section 5: Main equivalences with the Collatz conjecture -/

/-- **Collatz ⇔ `DownUnit 4 ReachesOne`.** -/
theorem collatz_iff_downUnit_four :
    (∀ n, 0 < n → ReachesOne n) ↔ DownUnit 4 ReachesOne :=
  ⟨fun h W _ hW _ _ _ => h W hW, fun du =>
    reachesOne_of_downUnit_three
      (downUnit_three_of_four OneFamilyChainEndToEnd.reachesOne_shortcut_invariant du)⟩

/-- **Collatz ⇔ `Forward` on multiples of 4 (`R (16v - 1) → R (256v - 1)`).** -/
theorem collatz_iff_forwardFour :
    (∀ n, 0 < n → ReachesOne n) ↔ ForwardFour ReachesOne :=
  ⟨fun h v hv _ => h (256 * v - 1) (by omega), fun fwd =>
    collatz_iff_downUnit_four.mpr
      (downUnit_four_of_forwardFour OneFamilyChainEndToEnd.reachesOne_shortcut_invariant fwd)⟩

/-- **Collatz ⇔ `Forward` on multiples of 9 (`R (36q - 1) → R (576q - 1)`).** -/
theorem collatz_iff_forwardMulNine :
    (∀ n, 0 < n → ReachesOne n) ↔ ForwardMulNine ReachesOne := by
  rw [collatz_iff_forwardFour,
    forwardFour_iff_mulNine OneFamilyChainEndToEnd.reachesOne_shortcut_invariant]

/-- **Collatz ⇔ `Forward` on `u ≡ 9 (mod 18)` (density `1/18`, 12× thinner than `ForwardThreeTransfer`).** -/
theorem collatz_iff_forwardNineModEighteen :
    (∀ n, 0 < n → ReachesOne n) ↔ ForwardNineModEighteen ReachesOne := by
  rw [collatz_iff_forwardFour,
    forwardFour_iff_nineModEighteen OneFamilyChainEndToEnd.reachesOne_shortcut_invariant]

/-- **Collatz ⇔ `Forward` on `E9` (`u ≡ 9 (mod 18)` and arms never meet at offset 4).** -/
theorem collatz_iff_forwardNineModEighteen_on_E9 :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ u, E9 u → ReachesOne (4 * u - 1) → ReachesOne (64 * u - 1) := by
  rw [collatz_iff_forwardNineModEighteen,
    forwardNineModEighteen_iff_on_E9 OneFamilyChainEndToEnd.reachesOne_shortcut_invariant]

end CollatzConjecture.ForwardNineModEighteen
