import Collatz.Ledger.MixedResiduesMore

/-! Adjacent merge: the minimum maximal clock is `k+2`.

Formalizes n-34d164f62c (part "Prove the adjacent merge has minimum maximal clock k+2",
asked for by @kelvinleung; the merge itself is the row-18717 observation of n-f22d351d3b).
Let `g+1 = 2^k*q`, `k ≥ 1`, `q > 3` odd, and `Y = 3^(k-1)*q ≡ 3 (mod 4)`. Then
`T^[k+2] g = T^[k+2] (g-1) = (3*Y-1)/4`, and no pair of clocks `(r,s)` with
`max r s ≤ k+1` merges `g` and `g-1`. Proof: the `+1` formulas
`T^[r] g + 1 = 3^r*2^(k-r)*q` (`r ≤ k`) and `T^[s+1] (g-1) + 1 = 3^s*2^(k-1-s)*q`
(`s ≤ k-1`) are compared by exact 2-adic valuation; the even initial state `g-1`, and the
states at clock `k+1`, are handled by parity, `2^k ≤ 3^k`, `2^(k+1) ≤ 3^k` (`k ≥ 2`),
`q ≠ 3`, and `q ∣ 1`. Self-contained over `shortcutStep`.
-/
namespace CollatzConjecture.AdjacentMergeMinimumClock

open Function

theorem step_odd (x : ℕ) : shortcutStep (2*x+1) = 3*x+2 := by
  show (if Even (2*x+1) then (2*x+1)/2 else (3*(2*x+1)+1)/2) = _
  rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨x, rfl⟩)]
  omega

theorem step_even (m : ℕ) : shortcutStep (2*m) = m := by
  show (if Even (2*m) then (2*m)/2 else (3*(2*m)+1)/2) = _
  rw [if_pos (even_two_mul m)]
  omega

/-- A run of odd shortcuts: `2^j*m-1 ↦ 3^j*m-1`. -/
theorem odd_run : ∀ j m, 0 < m → shortcutStep^[j] (2^j*m-1) = 3^j*m-1 := by
  intro j
  induction j with
  | zero => intro m _; simp
  | succ j ih =>
    intro m pm
    have p2 : 0 < 2^j*m := Nat.mul_pos (Nat.pow_pos (by norm_num)) pm
    rw [iterate_succ_apply,
      show 2^(j+1)*m-1 = 2*(2^j*m-1)+1 by
        have : 2^(j+1)*m = 2*(2^j*m) := by ring
        omega,
      step_odd,
      show 3*(2^j*m-1)+2 = 2^j*(3*m)-1 by
        rw [show 2^j*(3*m) = 3*(2^j*m) by ring]; omega,
      ih (3*m) (by omega), pow_succ, Nat.mul_assoc]

theorem odd3 (a : ℕ) : 3^a % 2 = 1 := by
  rw [Nat.pow_mod]; norm_num

theorem exps_ne {a b c e : ℕ} (h : 3^a*2^b = 3^c*2^(b+(e+1))) : False := by
  have h1 : 3^a*2^b = (3^c*2^(e+1))*2^b := by rw [h]; ring
  have h2 := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by norm_num)) h1
  have h3 : 3^c*2^(e+1) = 2*(3^c*2^e) := by ring
  have := odd3 a
  omega

theorem exps_eq {a b c d : ℕ} (h : 3^a*2^b = 3^c*2^d) : a = c ∧ b = d := by
  rcases lt_trichotomy b d with hbd | hbd | hbd
  · obtain ⟨e, rfl⟩ : ∃ e, d = b+(e+1) := ⟨d-b-1, by omega⟩
    exact (exps_ne h).elim
  · subst hbd
    refine ⟨?_, rfl⟩
    have h3 : 3^a = 3^c := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by norm_num)) h
    exact Nat.pow_right_injective (by norm_num) h3
  · obtain ⟨e, rfl⟩ : ∃ e, b = d+(e+1) := ⟨b-d-1, by omega⟩
    exact (exps_ne h.symm).elim

theorem q_dvd_one {q a b : ℕ} (h : q*a + 1 = q*b) : q = 1 := by
  have h1 : q ∣ q*a + 1 := by rw [h]; exact Dvd.intro b rfl
  have : q ∣ 1 := (Nat.dvd_add_right (Dvd.intro a rfl)).mp h1
  exact Nat.dvd_one.mp this

theorem two_three (m : ℕ) : 2^m ≤ 3^m := Nat.pow_le_pow_left (by norm_num) m

theorem two_three' (m : ℕ) (hm : 1 ≤ m) : 2^(m+2) ≤ 3^(m+1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    have e1 : 2^(n+1+2) = 2*2^(n+2) := by ring
    have e2 : 3^(n+1+1) = 3*3^(n+1) := by ring
    omega

/-- The adjacent merge `g, g-1` with `g+1 = 2^k*q` has minimum maximal clock `k+2`,
attained at `r = s = k+2`. -/
theorem adjacent_merge_min_clock (g k q : ℕ) (hk : 1 ≤ k) (hq : 3 < q) (hqodd : q % 2 = 1)
    (hg : g + 1 = 2^k*q) (hY : 3^(k-1)*q % 4 = 3) :
    (∀ r s, shortcutStep^[r] g = shortcutStep^[s] (g-1) → k+2 ≤ max r s) ∧
      shortcutStep^[k+2] g = shortcutStep^[k+2] (g-1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
  simp only [Nat.add_sub_cancel] at hY
  have qpos : 0 < q := by omega
  -- first arm: `T^[j] g + 1 = 3^j*2^(m+1-j)*q`
  have hA : ∀ j, j ≤ m+1 → shortcutStep^[j] g + 1 = 3^j*2^(m+1-j)*q := by
    intro j hj
    have pm : 0 < 2^(m+1-j)*q := Nat.mul_pos (Nat.pow_pos (by norm_num)) qpos
    have e : g = 2^j*(2^(m+1-j)*q)-1 := by
      rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]; omega
    rw [e, odd_run j _ pm]
    have : 0 < 3^j*(2^(m+1-j)*q) := Nat.mul_pos (Nat.pow_pos (by norm_num)) pm
    rw [Nat.mul_assoc]; omega
  -- second arm: `T^[j+1] (g-1) + 1 = 3^j*2^(m-j)*q`
  have hB1 : shortcutStep (g-1) = 2^m*q-1 := by
    have : 0 < 2^m*q := Nat.mul_pos (Nat.pow_pos (by norm_num)) qpos
    have e : 2^(m+1)*q = 2*(2^m*q) := by ring
    rw [show g-1 = 2*(2^m*q-1) by omega, step_even]
  have hB : ∀ j, j ≤ m → shortcutStep^[j+1] (g-1) + 1 = 3^j*2^(m-j)*q := by
    intro j hj
    have pm : 0 < 2^(m-j)*q := Nat.mul_pos (Nat.pow_pos (by norm_num)) qpos
    rw [iterate_succ_apply, hB1,
      show 2^m*q-1 = 2^j*(2^(m-j)*q)-1 by
        rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_cancel' hj],
      odd_run j _ pm]
    have : 0 < 3^j*(2^(m-j)*q) := Nat.mul_pos (Nat.pow_pos (by norm_num)) pm
    rw [Nat.mul_assoc]; omega
  have hB0 : g - 1 + 2 = 2^(m+1)*q := by
    have : 0 < 2^m*q := Nat.mul_pos (Nat.pow_pos (by norm_num)) qpos
    have e : 2^(m+1)*q = 2*(2^m*q) := by ring
    omega
  -- odd parts at clock `k`
  have o1 : (3^(m+1)*q) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]; norm_num [hqodd]
  have o2 : (3^m*q) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]; norm_num [hqodd]
  -- clock `k+1`
  have hA' : 2*shortcutStep^[m+2] g + 1 = 3^(m+1)*q := by
    have h := hA (m+1) le_rfl
    simp only [Nat.sub_self, pow_zero, Nat.mul_one] at h
    rw [show m+2 = (m+1)+1 from rfl, iterate_succ_apply',
      show shortcutStep^[m+1] g = 2*((3^(m+1)*q-1)/2) by omega, step_even]
    omega
  have hB' : 2*shortcutStep^[m+2] (g-1) + 1 = 3^m*q := by
    have h := hB m le_rfl
    simp only [Nat.sub_self, pow_zero, Nat.mul_one] at h
    rw [show m+2 = (m+1)+1 from rfl, iterate_succ_apply',
      show shortcutStep^[m+1] (g-1) = 2*((3^m*q-1)/2) by omega, step_even]
    omega
  refine ⟨?_, ?_⟩
  · intro r s hrs
    by_contra hlt
    have hr : r ≤ m+2 := by omega
    have hs : s ≤ m+2 := by omega
    have qne : q ≠ 1 := by omega
    rcases Nat.lt_or_ge r (m+2) with hr' | hr'
    · -- `r ≤ k`
      have ha := hA r (by omega)
      rcases Nat.lt_or_ge s (m+2) with hs' | hs'
      · rcases Nat.eq_zero_or_pos s with rfl | spos
        · -- the even initial state `g-1`
          simp only [iterate_zero, id_eq] at hrs
          rcases Nat.lt_or_ge r (m+1) with hr2 | hr2
          · rw [show m+1-r = (m-r)+1 by omega, pow_succ] at ha
            rw [pow_succ] at hB0
            have e1 : 3^r*(2^(m-r)*2)*q = 2*(3^r*2^(m-r)*q) := by ring
            have e2 : 2^m*2*q = 2*(2^m*q) := by ring
            rw [e1] at ha; rw [e2] at hB0
            omega
          · have : r = m+1 := by omega
            subst this
            simp only [Nat.sub_self, pow_zero, Nat.mul_one] at ha
            have := Nat.mul_le_mul_right q (two_three (m+1))
            omega
        · obtain ⟨j, rfl⟩ : ∃ j, s = j+1 := ⟨s-1, by omega⟩
          have hb := hB j (by omega)
          rw [hrs, hb] at ha
          have := exps_eq (Nat.eq_of_mul_eq_mul_right qpos ha)
          omega
      · have : s = m+2 := by omega
        subst this
        rw [hrs] at ha
        apply qne
        apply q_dvd_one (a := 3^m) (b := 2*3^r*2^(m+1-r))
        have : 3^r*2^(m+1-r)*q = q*(3^r*2^(m+1-r)) := by ring
        rw [this] at ha
        have : 3^m*q = q*3^m := by ring
        rw [this] at hB'
        rw [show q*(2*3^r*2^(m+1-r)) = 2*(q*(3^r*2^(m+1-r))) by ring]
        omega
    · have : r = m+2 := by omega
      subst this
      rcases Nat.lt_or_ge s (m+2) with hs' | hs'
      · rcases Nat.eq_zero_or_pos s with rfl | spos
        · simp only [iterate_zero, id_eq] at hrs
          rw [hrs] at hA'
          rcases Nat.eq_zero_or_pos m with rfl | mpos
          · norm_num at hA' hB0 <;> omega
          · have := Nat.mul_le_mul_right q (two_three' m mpos)
            have e : 2^(m+2)*q = 2*(2^(m+1)*q) := by ring
            omega
        · obtain ⟨j, rfl⟩ : ∃ j, s = j+1 := ⟨s-1, by omega⟩
          have hb := hB j (by omega)
          rw [hrs] at hA'
          apply qne
          apply q_dvd_one (a := 3^(m+1)) (b := 2*3^j*2^(m-j))
          have : 3^j*2^(m-j)*q = q*(3^j*2^(m-j)) := by ring
          rw [this] at hb
          have : 3^(m+1)*q = q*3^(m+1) := by ring
          rw [this] at hA'
          rw [show q*(2*3^j*2^(m-j)) = 2*(q*(3^j*2^(m-j))) by ring]
          omega
      · have : s = m+2 := by omega
        subst this
        rw [hrs, hB'] at hA'
        have : 0 < 3^m*q := Nat.mul_pos (Nat.pow_pos (by norm_num)) qpos
        rw [pow_succ, Nat.mul_assoc, Nat.mul_comm 3 q, ← Nat.mul_assoc] at hA'
        omega
  · -- the merge at `r = s = k+2`
    obtain ⟨t, ht⟩ : ∃ t, 3^m*q = 4*t+3 := ⟨3^m*q/4, by omega⟩
    have hA2 : shortcutStep^[m+1] g = 4*(3*t+2) := by
      have h := hA (m+1) le_rfl
      simp only [Nat.sub_self, pow_zero, Nat.mul_one] at h
      rw [pow_succ, Nat.mul_assoc, Nat.mul_comm 3 q, ← Nat.mul_assoc, ht] at h
      omega
    have hB2 : shortcutStep^[m+1] (g-1) = 2*(2*t+1) := by
      have h := hB m le_rfl
      simp only [Nat.sub_self, pow_zero, Nat.mul_one] at h
      omega
    have e1 : shortcutStep^[2] (4*(3*t+2)) = 3*t+2 := by
      show shortcutStep (shortcutStep (4*(3*t+2))) = _
      rw [show 4*(3*t+2) = 2*(2*(3*t+2)) by ring, step_even, step_even]
    have e2 : shortcutStep^[2] (2*(2*t+1)) = 3*t+2 := by
      show shortcutStep (shortcutStep (2*(2*t+1))) = _
      rw [step_even, step_odd]
    rw [Nat.add_comm (m+1) 2, iterate_add_apply shortcutStep 2 (m+1) g,
      iterate_add_apply shortcutStep 2 (m+1) (g-1), hA2, hB2, e1, e2]

end CollatzConjecture.AdjacentMergeMinimumClock
