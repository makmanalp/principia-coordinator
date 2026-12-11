import Collatz.Community.Ledger.BernoulliPrefixSurvival

/-!
# Explicit overshoot limits for Bernoulli prefix survival

This sharpens the finite-product estimate by keeping the two one-step
overshoots separate and choosing the strip height from the actual variance.
-/
namespace CollatzConjecture.RowZeroBallotSurvival

open scoped Classical

open BernoulliPrefixSurvival (survive survive_bounds productAverage prefixOK productAverage_survive)

private def stripPotential (H d u x : ℝ) : ℝ := (x+d)*(H+u-x)

private theorem strip_potential_nonneg {H d u x : ℝ} (hl : -d ≤ x) (hu : x ≤ H+u) :
    0 ≤ stripPotential H d u x := by
  exact mul_nonneg (by linarith) (sub_nonneg.2 hu)

private theorem strip_height (p a b v H d u : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hv : 0 ≤ v) (hH : 0 ≤ H) (hd : 0 ≤ d)
    (ha : -d ≤ a ∧ a ≤ u) (hb : -d ≤ b ∧ b ≤ u)
    (mean : p*a+(1-p)*b=0) (var : p*a^2+(1-p)*b^2=v)
    (n : ℕ) (x : ℝ) (hl : -d ≤ x) (hu : x ≤ H+u) :
    (n : ℝ)*v*H*survive p a b n x ≤
      (n : ℝ)*v*(x+d)+H*stripPotential H d u x := by
  have hq : 0 ≤ 1-p := sub_nonneg.2 hp'
  have linear (z : ℝ) : p*(z+a+d)+(1-p)*(z+b+d)=z+d := calc
    _ = z+d+(p*a+(1-p)*b) := by ring
    _ = _ := by rw [mean, add_zero]
  have potential (z : ℝ) :
      p*stripPotential H d u (z+a)+(1-p)*stripPotential H d u (z+b) =
        stripPotential H d u z - v := calc
    _ = stripPotential H d u z+(H+u-d-2*z)*(p*a+(1-p)*b)-(p*a^2+(1-p)*b^2) := by
      unfold stripPotential
      ring
    _ = _ := by rw [mean, var, mul_zero, add_zero]
  induction n generalizing x with
  | zero => simpa using mul_nonneg hH (strip_potential_nonneg hl hu)
  | succ n ih =>
    have hpot := mul_nonneg hH (strip_potential_nonneg hl hu)
    have hxd : 0 ≤ x+d := by linarith
    have hnv : 0 ≤ ((n+1 : ℕ) : ℝ)*v := mul_nonneg (Nat.cast_nonneg _) hv
    have hprob := (survive_bounds p a b hp hp' (n+1) x).2
    by_cases hx : 0 ≤ x
    · by_cases htop : H ≤ x
      · calc
          _ ≤ (((n+1 : ℕ) : ℝ)*v*H)*1 :=
            mul_le_mul_of_nonneg_left hprob (mul_nonneg hnv hH)
          _ ≤ ((n+1 : ℕ) : ℝ)*v*(x+d) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (by linarith) hnv
          _ ≤ _ := le_add_of_nonneg_right hpot
      · have step : survive p a b (n+1) x =
            p*survive p a b n (x+a)+(1-p)*survive p a b n (x+b) := by
          simp only [survive, ite_eq_left hx]
        have sa := ih (x+a) (by linarith [ha.1]) (by linarith [ha.2])
        have sb := ih (x+b) (by linarith [hb.1]) (by linarith [hb.2])
        have prev : (n : ℝ)*v*H*survive p a b (n+1) x ≤
            (n : ℝ)*v*(x+d)+H*stripPotential H d u x-H*v := calc
          _ = p*((n : ℝ)*v*H*survive p a b n (x+a))+
              (1-p)*((n : ℝ)*v*H*survive p a b n (x+b)) := by rw [step]; ring
          _ ≤ p*((n : ℝ)*v*(x+a+d)+H*stripPotential H d u (x+a))+
              (1-p)*((n : ℝ)*v*(x+b+d)+H*stripPotential H d u (x+b)) :=
            add_le_add (mul_le_mul_of_nonneg_left sa hp) (mul_le_mul_of_nonneg_left sb hq)
          _ = (n : ℝ)*v*(p*(x+a+d)+(1-p)*(x+b+d))+
                H*(p*stripPotential H d u (x+a)+(1-p)*stripPotential H d u (x+b)) := by ring
          _ = _ := by rw [linear, potential]; ring
        have last : v*H*survive p a b (n+1) x ≤ v*H := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hprob (mul_nonneg hv hH)
        have hinc : (n : ℝ)*v*(x+d) ≤ ((n+1 : ℕ) : ℝ)*v*(x+d) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hv) hxd
        calc
          _ = (n : ℝ)*v*H*survive p a b (n+1) x+v*H*survive p a b (n+1) x := by
            push_cast
            ring
          _ ≤ ((n : ℝ)*v*(x+d)+H*stripPotential H d u x-H*v)+v*H := add_le_add prev last
          _ = (n : ℝ)*v*(x+d)+H*stripPotential H d u x := by ring
          _ ≤ _ := add_le_add hinc le_rfl
    · simp only [survive, ite_eq_right hx, mul_zero]
      exact add_nonneg (mul_nonneg hnv hxd) hpot

/-- Prefix survival for a centered Bernoulli walk, with distinct lower and
upper overshoot limits. Choosing H = √(nv) in the stopped quadratic
potential gives the sharp constant used by the row-zero estimates. -/
theorem sharp_prefix_survival (p a b v d u x : ℝ) (n : ℕ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hv : 0 < v) (hd : 0 ≤ d) (hu : 0 ≤ u) (hx : 0 ≤ x)
    (ha : -d ≤ a ∧ a ≤ u) (hb : -d ≤ b ∧ b ≤ u)
    (mean : p*a+(1-p)*b=0) (var : p*a^2+(1-p)*b^2=v) (hn : 0 < n) :
    productAverage p n (fun bits => if prefixOK a b x bits then 1 else 0) ≤
      (x+d)/Real.sqrt n * (2/Real.sqrt v+u/(v*Real.sqrt n)) := by
  classical
  rw [productAverage_survive]
  let H := Real.sqrt ((n : ℝ)*v)
  have hpN : (0 : ℝ) < n := by exact_mod_cast hn
  have hnv := mul_pos hpN hv
  have hH : 0 < H := Real.sqrt_pos.2 hnv
  have hHsq : H^2 = (n : ℝ)*v := Real.sq_sqrt hnv.le
  have hxd : 0 ≤ x+d := add_nonneg hx hd
  have hrate : (x+d)*(2/H+u/H^2) =
      (x+d)/Real.sqrt n * (2/Real.sqrt v+u/(v*Real.sqrt n)) := by
    let S := Real.sqrt (n : ℝ)
    let V := Real.sqrt v
    have hprod : H = S*V := Real.sqrt_mul hpN.le _
    have hs2 : S*S = (n : ℝ) := Real.mul_self_sqrt hpN.le
    have hS : 0 < S := Real.sqrt_pos.2 hpN
    have hV : 0 < V := Real.sqrt_pos.2 hv
    change (x+d)*(2/H+u/H^2) = (x+d)/S*(2/V+u/(v*S))
    rw [hHsq, hprod, ← hs2]
    field_simp [hS.ne',hV.ne',hv.ne'] <;> ring
  rw [← hrate]
  by_cases ht : H ≤ x
  · calc
      _ ≤ 1 := (survive_bounds p a b hp hp' n x).2
      _ ≤ (x+d)/H := (le_div_iff₀ hH).2 (by linarith)
      _ = (x+d)*(1/H) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hxd
        have hone : (0 : ℝ) ≤ 1/H := div_nonneg zero_le_one hH.le
        have hsu : 0 ≤ u/H^2 := div_nonneg hu (sq_nonneg H)
        calc
          1/H ≤ 1/H+(1/H+u/H^2) := le_add_of_nonneg_right (add_nonneg hone hsu)
          _ = 2/H+u/H^2 := by ring
  · have hh := strip_height p a b v H d u hp hp' hv.le hH.le hd ha hb mean var n x
        (by linarith) (by linarith)
    apply le_of_mul_le_mul_left _ (mul_pos hnv hH)
    calc
      _ = (n : ℝ)*v*H*survive p a b n x := rfl
      _ ≤ (n : ℝ)*v*(x+d)+H*stripPotential H d u x := hh
      _ ≤ (n : ℝ)*v*(x+d)+H*((x+d)*(H+u)) := by
        apply add_le_add le_rfl
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sub_le_self _ hx) hxd) hH.le
      _ = (n : ℝ)*v*H*((x+d)*(2/H+u/H^2)) := by
        rw [← hHsq]
        field_simp [hH.ne'] <;> ring

#print axioms sharp_prefix_survival

end CollatzConjecture.RowZeroBallotSurvival
