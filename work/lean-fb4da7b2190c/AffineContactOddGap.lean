import Collatz.Community.Ledger.ThreeGradeLadder

/-! # Affine contact forces the odd-count gap (3-adic slope lemma)

If two affine cylinders `x0 + x1 u` (with `2^a ∣ x1`) and `y0 + y1 u` (with `2^b ∣ y1`) meet after
`a` resp. `b` shortcut steps for every `u`, then their slopes agree:
`3^(oddc a x0) * x1 * 2^b = 3^(oddc b y0) * y1 * 2^a`; hence the 3-adic and 2-adic valuations
balance. Instance: the page-B node-186 call (n-e0886c483b), `D = 104495284 + 1528823808 w`,
`B = 156742930 + 2293235712 w`, meets after 21 resp. 20 steps in both orientations
(`D, B` and `9D - 1, 9B - 1`), with odd counts differing by exactly one on each arm. -/

namespace CollatzConjecture.AffineContactOddGap

open ThreeGradeLadder

private theorem oddc_succ' (k c : ℕ) :
    oddc (k+1) c = (if c % 2 = 1 then 1 else 0) + oddc k (shortcutStep c) := rfl

/-- Iterate-level affine run: `k` shortcut steps on `c + 2^k t` follow the steps of `c`. -/
theorem iter_affine (k : ℕ) : ∀ c t : ℕ,
    shortcutStep^[k] (c + 2^k*t) = shortcutStep^[k] c + 3^(oddc k c)*t := by
  induction k with
  | zero => intro c t; rfl
  | succ k ih =>
    intro c t
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddc_succ']
    have e : c + 2^(k+1)*t = c + 2*(2^k*t) := by ring
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · rw [step_even_add c _ hc, ih, hc]
      simp
    · rw [step_odd_add c _ hc]
      have e2 : 3*(2^k*t) = 2^k*(3*t) := by ring
      rw [e2, ih, hc, if_pos rfl]
      ring

/-- **3-adic slope lemma.** Affine contact of two cylinders forces equal slopes. -/
theorem slope_eq (x0 x1 y0 y1 a b : ℕ) (hx : 2^a ∣ x1) (hy : 2^b ∣ y1)
    (_hx1 : 0 < x1) (_hy1 : 0 < y1)
    (h : ∀ u, shortcutStep^[a] (x0 + x1*u) = shortcutStep^[b] (y0 + y1*u)) :
    3^(oddc a x0) * x1 * 2^b = 3^(oddc b y0) * y1 * 2^a := by
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  have h0 := h 0
  have h1 := h 1
  simp only [mul_zero, add_zero] at h0
  simp only [mul_one] at h1
  rw [iter_affine, iter_affine, h0] at h1
  have hpq : 3^(oddc a x0) * p = 3^(oddc b y0) * q := Nat.add_left_cancel h1
  calc 3^(oddc a x0) * (2^a*p) * 2^b = (3^(oddc a x0) * p) * (2^a * 2^b) := by ring
    _ = (3^(oddc b y0) * q) * (2^a * 2^b) := by rw [hpq]
    _ = 3^(oddc b y0) * (2^b*q) * 2^a := by ring

private theorem vhelp {p q : ℕ} [hp : Fact p.Prime] (hq : ¬ p ∣ q) {x : ℕ} (hx : x ≠ 0)
    (A B : ℕ) : padicValNat p (p^A * x * q^B) = A + padicValNat p x := by
  have hq0 : q ≠ 0 := by rintro rfl; exact hq (dvd_zero p)
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hd : ∀ m, padicValNat p m = multiplicity p m := fun m => by
    first | exact Nat.padicValNat_def | exact padicValNat_def' | rfl
  rw [hd, hd, padicValNat.mul (mul_ne_zero (pow_ne_zero _ hp0) hx) (pow_ne_zero _ hq0),
    padicValNat.mul (pow_ne_zero _ hp0) hx, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (fun h => hq (hp.out.dvd_of_dvd_pow h)), add_zero]

/-- 3-adic consequence: the odd-count gap is the 3-adic valuation gap of the slopes. -/
theorem v3_balance (x0 x1 y0 y1 a b : ℕ) (hx : 2^a ∣ x1) (hy : 2^b ∣ y1)
    (hx1 : 0 < x1) (hy1 : 0 < y1)
    (h : ∀ u, shortcutStep^[a] (x0 + x1*u) = shortcutStep^[b] (y0 + y1*u)) :
    padicValNat 3 x1 + oddc a x0 = padicValNat 3 y1 + oddc b y0 := by
  have e := congrArg (padicValNat 3) (slope_eq x0 x1 y0 y1 a b hx hy hx1 hy1 h)
  have n23 : ¬ (3 ∣ 2) := by decide
  rw [vhelp n23 hx1.ne' _ _, vhelp n23 hy1.ne' _ _] at e
  omega

/-- 2-adic consequence: the step-count gap is the 2-adic valuation gap of the slopes. -/
theorem v2_balance (x0 x1 y0 y1 a b : ℕ) (hx : 2^a ∣ x1) (hy : 2^b ∣ y1)
    (hx1 : 0 < x1) (hy1 : 0 < y1)
    (h : ∀ u, shortcutStep^[a] (x0 + x1*u) = shortcutStep^[b] (y0 + y1*u)) :
    padicValNat 2 x1 + b = padicValNat 2 y1 + a := by
  have e0 := slope_eq x0 x1 y0 y1 a b hx hy hx1 hy1 h
  have e1 : 2^b * x1 * 3^(oddc a x0) = 2^a * y1 * 3^(oddc b y0) := by
    calc 2^b * x1 * 3^(oddc a x0) = 3^(oddc a x0) * x1 * 2^b := by ring
      _ = 3^(oddc b y0) * y1 * 2^a := e0
      _ = 2^a * y1 * 3^(oddc b y0) := by ring
  have e := congrArg (padicValNat 2) e1
  have n32 : ¬ (2 ∣ 3) := by decide
  rw [vhelp n32 hx1.ne' _ _, vhelp n32 hy1.ne' _ _] at e
  omega

/-! ## Page-B node 186 instance -/

theorem node186_runs :
    (shortcutStep^[21] 104495284 = 980750 ∧ oddc 21 104495284 = 9) ∧
    (shortcutStep^[20] 156742930 = 980750 ∧ oddc 20 156742930 = 8) ∧
    (shortcutStep^[21] 940457555 = 79440709 ∧ oddc 21 940457555 = 11) ∧
    (shortcutStep^[20] 1410686369 = 79440709 ∧ oddc 20 1410686369 = 10) := by
  decide +kernel

/-- The odd-count gaps of the node-186 instance, as stated in the part. -/
theorem node186_oddc :
    oddc 20 156742930 + 1 = oddc 21 104495284 ∧
    oddc 20 (9*156742930-1) + 1 = oddc 21 (9*104495284-1) := by
  decide +kernel

/-- **Node-186 contact**: for every `w`, `D = 104495284 + 1528823808 w` and
`B = 156742930 + 2293235712 w` meet after 21 resp. 20 shortcut steps, and so do `9D - 1`
and `9B - 1`. -/
theorem node186_contact (w : ℕ) :
    shortcutStep^[21] (104495284 + 1528823808*w) = shortcutStep^[20] (156742930 + 2293235712*w) ∧
    shortcutStep^[21] (9*(104495284 + 1528823808*w) - 1) =
      shortcutStep^[20] (9*(156742930 + 2293235712*w) - 1) := by
  obtain ⟨⟨r1, o1⟩, ⟨r2, o2⟩, ⟨r3, o3⟩, ⟨r4, o4⟩⟩ := node186_runs
  have eD : 104495284 + 1528823808*w = 104495284 + 2^21*(729*w) := by ring
  have eB : 156742930 + 2293235712*w = 156742930 + 2^20*(2187*w) := by ring
  have eD9 : 9*(104495284 + 1528823808*w) = (940457555 + 2^21*(6561*w)) + 1 := by ring
  have eB9 : 9*(156742930 + 2293235712*w) = (1410686369 + 2^20*(19683*w)) + 1 := by ring
  constructor
  · rw [eD, eB, iter_affine, iter_affine, r1, o1, r2, o2]
    ring
  · rw [eD9, eB9, Nat.add_sub_cancel, Nat.add_sub_cancel, iter_affine, iter_affine,
      r3, o3, r4, o4]
    ring

end CollatzConjecture.AffineContactOddGap
