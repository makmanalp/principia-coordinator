import Collatz.Ledger.ShortcutBlockTransport

/-!
# Odd-count obstruction for an initially all-odd target

The proof works on natural-number shortcut iterates. After splitting a
visitor at the length of the all-odd target word, an exact block subtraction
reduces comparison with the target to a bounded terminal remainder.
-/

namespace CollatzConjecture

open Function

/-- The odd inputs of the first `k` shortcut steps. -/
def shortcutOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => shortcutOddCount k (shortcutStep n) + if Even n then 0 else 1

theorem shortcutOddCount_le (k n : ℕ) : shortcutOddCount k n ≤ k := by
  induction k generalizing n with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    have h := ih (shortcutStep n)
    rw [shortcutOddCount]
    split_ifs <;> omega

theorem shortcutSlope_eq_three_pow (k n : ℕ) :
    shortcutSlope k n = 3 ^ shortcutOddCount k n := by
  induction k generalizing n with
  | zero => simp [shortcutSlope, shortcutOddCount]
  | succ k ih =>
    rw [shortcutSlope, shortcutOddCount, ih]
    split_ifs
    · simp
    · rw [pow_succ, Nat.mul_comm]

theorem shortcutSlope_le_three_pow (k n : ℕ) : shortcutSlope k n ≤ 3 ^ k := by
  rw [shortcutSlope_eq_three_pow]
  exact Nat.pow_le_pow_right (by decide) (shortcutOddCount_le k n)

theorem shortcutSlope_add (i f n : ℕ) :
    shortcutSlope (i + f) n = shortcutSlope i n * shortcutSlope f (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => simp [shortcutSlope]
  | succ i ih =>
    rw [Nat.succ_add, shortcutSlope, shortcutSlope, ih, iterate_succ_apply]
    ac_rfl

private theorem shortcutSlope_zero_start (k : ℕ) : shortcutSlope k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [shortcutSlope, shortcutStep, ih]

private theorem shortcutStep_mul_bounds (n : ℕ) :
    let c : ℕ := if Even n then 1 else 3
    c * n ≤ 2 * shortcutStep n ∧ 2 * shortcutStep n ≤ c * n + 1 ∧
      c * (n + 1) ≤ 2 * (shortcutStep n + 1) := by
  by_cases he : Even n
  · simp only [shortcutStep, ite_eq_left he, one_mul]
    rw [Nat.even_iff] at he
    omega
  · simp only [shortcutStep, ite_eq_right he]
    rw [Nat.even_iff] at he
    omega

theorem shortcutSlope_mul_le_shortcutIterate (k n : ℕ) :
    shortcutSlope k n * n ≤ 2 ^ k * shortcutStep^[k] n := by
  induction k generalizing n with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    let m := shortcutStep n
    let c : ℕ := if Even n then 1 else 3
    have hstep : c * n ≤ 2 * m := (shortcutStep_mul_bounds n).1
    calc
      shortcutSlope (k + 1) n * n = shortcutSlope k m * (c * n) := by
        rw [shortcutSlope]
        change (c * shortcutSlope k m) * n = _
        ring
      _ ≤ shortcutSlope k m * (2 * m) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (shortcutSlope k m * m) := by ring
      _ ≤ 2 * (2 ^ k * shortcutStep^[k] m) := Nat.mul_le_mul_left _ (ih m)
      _ = _ := by
        rw [pow_succ, iterate_succ_apply]
        change 2 * (2 ^ k * shortcutStep^[k] m) = 2 ^ k * 2 * shortcutStep^[k] m
        ring

theorem shortcutIterate_add_one_bounds (k n : ℕ) :
    shortcutSlope k n * (n + 1) ≤ 2 ^ k * (shortcutStep^[k] n + 1) ∧
      2 ^ k * (shortcutStep^[k] n + 1) ≤ shortcutSlope k n * n + 3 ^ k := by
  induction k generalizing n with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    let m := shortcutStep n
    let c : ℕ := if Even n then 1 else 3
    let b := shortcutSlope k m
    have hupper : 2 * m ≤ c * n + 1 := (shortcutStep_mul_bounds n).2.1
    have hlower : c * (n + 1) ≤ 2 * (m + 1) := (shortcutStep_mul_bounds n).2.2
    have hshift : 2 ^ (k + 1) * (shortcutStep^[k + 1] n + 1) =
        2 * (2 ^ k * (shortcutStep^[k] m + 1)) := by
      rw [pow_succ, iterate_succ_apply]
      change 2 ^ k * 2 * (shortcutStep^[k] m + 1) = _
      ring
    have hs : shortcutSlope (k + 1) n = c * b := rfl
    obtain ⟨hl, hu⟩ := ih m
    constructor
    · calc
        shortcutSlope (k + 1) n * (n + 1) = b * (c * (n + 1)) := by rw [hs]; ring
        _ ≤ b * (2 * (m + 1)) := Nat.mul_le_mul_left _ hlower
        _ = 2 * (b * (m + 1)) := by ring
        _ ≤ 2 * (2 ^ k * (shortcutStep^[k] m + 1)) := Nat.mul_le_mul_left _ hl
        _ = _ := hshift.symm
    · calc
        2 ^ (k + 1) * (shortcutStep^[k + 1] n + 1) =
          2 * (2 ^ k * (shortcutStep^[k] m + 1)) := hshift
        _ ≤ 2 * (b * m + 3 ^ k) := Nat.mul_le_mul_left _ hu
        _ = b * (2 * m) + 2 * 3 ^ k := by ring
        _ ≤ b * (c * n + 1) + 2 * 3 ^ k :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hupper) _
        _ = (c * b) * n + (b + 2 * 3 ^ k) := by ring
        _ ≤ (c * b) * n + (3 ^ k + 2 * 3 ^ k) :=
          Nat.add_le_add_left (Nat.add_le_add_right (shortcutSlope_le_three_pow k m) _) _
        _ = _ := by rw [hs, pow_succ]; ring

/-- Every input before the indicated shortcut time is odd. -/
def AllOddShortcutPrefix (f n : ℕ) : Prop :=
  ∀ j < f, ¬Even (shortcutStep^[j] n)

theorem shortcutIterate_add_one_of_allOdd {f n : ℕ} (h : AllOddShortcutPrefix f n) :
    2 ^ f * (shortcutStep^[f] n + 1) = 3 ^ f * (n + 1) := by
  induction f with
  | zero => simp
  | succ f ih =>
    have hinit : AllOddShortcutPrefix f n := fun j hj => h j (by omega)
    let q := shortcutStep^[f] n
    have hodd : ¬Even q := h f (by omega)
    have hstep : 2 * (shortcutStep q + 1) = 3 * (q + 1) := by
      simp only [shortcutStep, ite_eq_right hodd]
      rw [Nat.even_iff] at hodd
      omega
    calc
      2 ^ (f + 1) * (shortcutStep^[f + 1] n + 1) =
          2 ^ f * (2 * (shortcutStep q + 1)) := by
        rw [pow_succ, iterate_succ_apply']
        change 2 ^ f * 2 * (shortcutStep q + 1) = _
        ring
      _ = 3 * (2 ^ f * (q + 1)) := by rw [hstep]; ring
      _ = _ := by
        change 3 * (2 ^ f * (shortcutStep^[f] n + 1)) = _
        rw [ih hinit, pow_succ]
        ring

/-- A visitor whose slope divides the all-odd target's slope times its start is at least that start. -/
theorem le_of_shortcutMerger_allOdd_of_dvd {f i n z : ℕ}
    (hodd : AllOddShortcutPrefix f n) (hmeet : shortcutStep^[i] z = shortcutStep^[f] n)
    (hdiv : shortcutSlope i z ∣ 3 ^ f * n) : n ≤ z := by
  have hmax := shortcutIterate_add_one_of_allOdd hodd
  by_cases hfi : f ≤ i
  · let k := i - f
    have hk : k + f = i := Nat.sub_add_cancel hfi
    let x := shortcutStep^[k] z
    let a := shortcutSlope k z
    let b := shortcutSlope f x
    let d := 3 ^ (f - shortcutOddCount f x)
    have hb : 0 < b := shortcutSlope_pos f x
    have hd : 0 < d := by dsimp [d]; positivity
    have hbd : b * d = 3 ^ f := by
      dsimp [b, d]
      rw [shortcutSlope_eq_three_pow, ← pow_add, Nat.add_sub_of_le (shortcutOddCount_le f x)]
    have hcommon : 2 ^ f * (shortcutStep^[f] x + 1) = 3 ^ f * (n + 1) := by
      dsimp [x]
      rw [← iterate_add_apply, Nat.add_comm f k, hk, hmeet]
      exact hmax
    obtain ⟨u, huFull⟩ := hdiv
    have hu : d * n = a * u := by
      apply Nat.eq_of_mul_eq_mul_left hb
      calc
        b * (d * n) = 3 ^ f * n := by rw [← Nat.mul_assoc, hbd]
        _ = shortcutSlope i z * u := huFull
        _ = b * (a * u) := by
          rw [← hk, shortcutSlope_add]
          change (a * b) * u = b * (a * u)
          ac_rfl
    obtain ⟨hxlow, hxhigh⟩ := shortcutIterate_add_one_bounds f x
    rw [hcommon] at hxlow hxhigh
    change b * (x + 1) ≤ 3 ^ f * (n + 1) at hxlow
    change 3 ^ f * (n + 1) ≤ b * x + 3 ^ f at hxhigh
    have hx₁ : d * n ≤ x := by
      apply Nat.le_of_mul_le_mul_left _ hb
      rw [← Nat.mul_assoc, hbd]
      rw [Nat.mul_add, Nat.mul_one] at hxhigh
      omega
    have hx₂ : x + 1 ≤ d * (n + 1) := by
      apply Nat.le_of_mul_le_mul_left _ hb
      rw [← Nat.mul_assoc, hbd]
      exact hxlow
    have hcap : a * u ≤ shortcutStep^[k] z := by
      rw [← hu]
      exact hx₁
    have hzBlock : 2 ^ k * u ≤ z :=
      Nat.le_of_not_gt fun hz => (Nat.not_lt_of_ge hcap)
        ((shortcutIterate_lt_slope_mul_iff k z u).mpr hz)
    let w := z - 2 ^ k * u
    obtain ⟨hs, hw⟩ := shortcutIterate_sub_pow_block k z u hcap
    change shortcutSlope k w = a at hs
    change shortcutStep^[k] w = x - a * u at hw
    by_cases hw₀ : w = 0
    · have ha : a = 1 := by rw [← hs, hw₀, shortcutSlope_zero_start]
      rw [ha, one_mul] at hu
      calc
        n ≤ d * n := Nat.le_mul_of_pos_left n hd
        _ = u := hu
        _ ≤ 2 ^ k * u := Nat.le_mul_of_pos_left u (by positivity)
        _ ≤ z := hzBlock
    · have he : shortcutStep^[k] w ≤ d := by
        rw [hw, ← hu]
        rw [Nat.mul_add, Nat.mul_one] at hx₂
        omega
      have ha : a ≤ 2 ^ k * d := by
        calc
          a ≤ a * w := Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hw₀)
          _ ≤ 2 ^ k * shortcutStep^[k] w := by
            simpa only [hs] using shortcutSlope_mul_le_shortcutIterate k w
          _ ≤ 2 ^ k * d := Nat.mul_le_mul_left _ he
      apply Nat.le_of_mul_le_mul_left _ (shortcutSlope_pos k z)
      change a * n ≤ a * z
      calc
        a * n ≤ (2 ^ k * d) * n := Nat.mul_le_mul_right n ha
        _ = 2 ^ k * (d * n) := by ring
        _ = a * (2 ^ k * u) := by rw [hu]; ring
        _ ≤ a * z := Nat.mul_le_mul_left _ hzBlock
  · have hif : i ≤ f := by omega
    let j := f - i
    have hj : i + j = f := Nat.add_sub_of_le hif
    have hp (p : ℕ) : p ^ f = p ^ i * p ^ j := by
      rw [← pow_add, hj]
    have hbound : 2 ^ i * (shortcutStep^[i] z + 1) ≤ 3 ^ i * (z + 1) := by
      calc
        _ ≤ shortcutSlope i z * z + 3 ^ i := (shortcutIterate_add_one_bounds i z).2
        _ ≤ 3 ^ i * z + 3 ^ i :=
          Nat.add_le_add_right (Nat.mul_le_mul_right z (shortcutSlope_le_three_pow i z)) _
        _ = _ := by ring
    have hwide : 3 ^ f * (n + 1) ≤ 3 ^ f * (z + 1) := by
      calc
        3 ^ f * (n + 1) = 2 ^ f * (shortcutStep^[f] n + 1) := hmax.symm
        _ = 2 ^ j * (2 ^ i * (shortcutStep^[i] z + 1)) := by rw [hmeet, hp]; ring
        _ ≤ 2 ^ j * (3 ^ i * (z + 1)) := Nat.mul_le_mul_left _ hbound
        _ ≤ 3 ^ j * (3 ^ i * (z + 1)) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
        _ = 3 ^ f * (z + 1) := by rw [hp]; ring
    have h := Nat.le_of_mul_le_mul_left hwide (by positivity : 0 < (3 : ℕ) ^ f)
    omega

/-- A smaller visitor to an all-odd target needs more odd steps than the target time plus
the ternary valuation of its start. -/
theorem oddCount_gt_of_smaller_shortcutMerger_allOdd {f i n z : ℕ}
    (hn : 0 < n) (hz : z < n) (hodd : AllOddShortcutPrefix f n)
    (hmeet : shortcutStep^[i] z = shortcutStep^[f] n) :
    f + multiplicity 3 n < shortcutOddCount i z := by
  by_contra h
  have hcount : shortcutOddCount i z ≤ f + multiplicity 3 n := by omega
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hmul : multiplicity 3 (3 ^ f * n) = f + multiplicity 3 n := by
    rw [Nat.multiplicity_mul (by positivity : (3 : ℕ) ^ f ≠ 0) (Nat.ne_of_gt hn),
      Nat.multiplicity_prime_pow]
  have hdiv : shortcutSlope i z ∣ 3 ^ f * n := by
    rw [shortcutSlope_eq_three_pow, Nat.pow_dvd_iff_le_multiplicity (by decide : (3 : ℕ) ≠ 1)
      (by positivity : 3 ^ f * n ≠ 0), hmul]
    exact hcount
  exact (Nat.not_le_of_gt hz) (le_of_shortcutMerger_allOdd_of_dvd hodd hmeet hdiv)

private theorem shortcutStep_mod_three_of_odd {x : ℕ} (h : ¬Even x) :
    shortcutStep x % 3 = 2 := by
  rw [shortcutStep, ite_eq_right h]
  rw [Nat.even_iff] at h
  omega

private theorem shortcutOddCount_le_succ (k n : ℕ) :
    shortcutOddCount k n ≤ shortcutOddCount (k + 1) n := by
  induction k generalizing n with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    change shortcutOddCount k (shortcutStep n) + (if Even n then 0 else 1) ≤
      shortcutOddCount (k + 1) (shortcutStep n) + (if Even n then 0 else 1)
    exact Nat.add_le_add_right (ih (shortcutStep n)) _

/-- The same visitor restriction holds through the first even shortcut after the all-odd prefix. -/
theorem oddCount_gt_of_smaller_shortcutMerger_allOdd_then_even {f i n z : ℕ}
    (hf : 2 ≤ f) (hn : 0 < n) (hz : z < n) (hodd : AllOddShortcutPrefix f n)
    (he : Even (shortcutStep^[f] n))
    (hmeet : shortcutStep^[i] z = shortcutStep^[f + 1] n) :
    f + multiplicity 3 n < shortcutOddCount i z := by
  let q := shortcutStep^[f] n
  let j := f - 1
  have hj : j < f := by dsimp [j]; omega
  have hfEq : f = j + 1 := by dsimp [j]; omega
  have hqeq : q = shortcutStep (shortcutStep^[j] n) := by
    dsimp [q]
    rw [hfEq, iterate_succ_apply']
  have hqmod : q % 3 = 2 := by
    rw [hqeq]
    exact shortcutStep_mod_three_of_odd (hodd j hj)
  have heq : Even q := he
  have hymod : shortcutStep q % 3 = 1 := by
    rw [shortcutStep, ite_eq_left heq]
    rw [Nat.even_iff] at heq
    omega
  have hp : 2 ^ f * 2 ≤ 3 ^ f := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hf
    calc
      2 ^ (2 + u) * 2 = 8 * 2 ^ u := by rw [pow_add]; norm_num; ring
      _ ≤ 9 * 3 ^ u := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ (2 + u) := by rw [pow_add]; norm_num
  have hqsize : 2 * (n + 1) ≤ q + 1 := by
    have hfund : 2 ^ f * (q + 1) = 3 ^ f * (n + 1) := shortcutIterate_add_one_of_allOdd hodd
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ f)
    rw [hfund, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hp
  have hnq : n ≤ shortcutStep q := by
    rw [shortcutStep, ite_eq_left heq]
    omega
  cases i with
  | zero =>
    have hzero : z = shortcutStep q := by simpa [q, iterate_succ_apply'] using hmeet
    rw [hzero] at hz
    exact False.elim (Nat.not_lt_of_ge hnq hz)
  | succ i =>
    let v := shortcutStep^[i] z
    have hv : shortcutStep v = shortcutStep q := by
      simpa only [iterate_succ_apply', q, v] using hmeet
    have hev : Even v := by
      by_contra ho
      have h := shortcutStep_mod_three_of_odd ho
      rw [hv, hymod] at h
      omega
    have hvq : v = q := by
      have hdiv : v / 2 = q / 2 := by simpa only [shortcutStep, hev, heq, ite_true] using hv
      rw [Nat.even_iff] at hev heq
      omega
    have hprefix := oddCount_gt_of_smaller_shortcutMerger_allOdd hn hz hodd hvq
    exact lt_of_lt_of_le hprefix (shortcutOddCount_le_succ i z)

end CollatzConjecture
