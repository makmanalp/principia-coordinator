import Collatz.Community.Ledger.TriplingNineStackedThree

/-! # Positive-grade ladders (n-c407df3af1, items 1 and 2)

`X_G(n) := P(1 + 2^G n)` for any shortcut-invariant `P`. Item 1: ordinary grade transport
`P(1 + 2^h 3^e n) ↔ X_(h+2e)(n)`, together with the affine run lemma. Item 2: the two centre
ladders, on 4411 (row 303) and 7444 (row 224). Each ladder gives
`Q(centre + 2^H 3^E n) ↔ (X_G(n) ↔ X_(G+1)(n))` for every grade `G`. No Low0, no scaling
law and no 214 comparison are used. -/

namespace CollatzConjecture.ThreeGradeLadder

/-- Number of odd letters in the first `k` shortcut steps from `c`. -/
def oddc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, c => (if c % 2 = 1 then 1 else 0) + oddc k (shortcutStep c)

theorem step_even_add (c s : ℕ) (hc : c % 2 = 0) :
    shortcutStep (c + 2*s) = shortcutStep c + s := by
  unfold shortcutStep; split <;> split <;> first | omega | (simp_all [Nat.even_iff])

theorem step_odd_add (c s : ℕ) (hc : c % 2 = 1) :
    shortcutStep (c + 2*s) = shortcutStep c + 3*s := by
  unfold shortcutStep; split <;> split <;> first | omega | (simp_all [Nat.even_iff])

theorem step_one_two (m : ℕ) : shortcutStep (1 + 2*m) = 2 + 3*m := by
  rw [step_odd_add 1 m (by decide)]; rfl

theorem step_two_six (m : ℕ) : shortcutStep (2 + 6*m) = 1 + 3*m := by
  have : 2 + 6*m = 2 + 2*(3*m) := by ring
  rw [this, step_even_add 2 (3*m) (by decide)]; rfl

/-! ## Centre runs (checked by `decide`). Row 303 centre 4411: lower 33 steps / 13 odd, upper
39698 = 9·4411 − 1: 35 steps to 2, 36 steps to 1. Row 224 centre 7444: lower 29 / 10 odd, upper
66995: 31 steps to 2, 32 steps to 1. -/

theorem run4411 : shortcutStep^[33] 4411 = 1 ∧ oddc 33 4411 = 13 := by decide
theorem run39698a : shortcutStep^[35] 39698 = 2 ∧ oddc 35 39698 = 12 + 1 := by decide
theorem run39698b : shortcutStep^[36] 39698 = 1 ∧ oddc 36 39698 = 13 := by decide
theorem run7444 : shortcutStep^[29] 7444 = 1 ∧ oddc 29 7444 = 10 := by decide
theorem run66995a : shortcutStep^[31] 66995 = 2 ∧ oddc 31 66995 = 9 + 1 := by decide
theorem run66995b : shortcutStep^[32] 66995 = 1 ∧ oddc 32 66995 = 10 := by decide

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- Affine run: `k` shortcut steps on `c + 2^k t` follow the steps of `c`. -/
theorem affine_run (k : ℕ) : ∀ c t : ℕ,
    P (c + 2^k*t) ↔ P (shortcutStep^[k] c + 3^(oddc k c)*t) := by
  induction k with
  | zero => intro c t; simp [oddc]
  | succ k ih =>
    intro c t
    rw [hp (c + 2^(k+1)*t), Function.iterate_succ_apply]
    have e : c + 2^(k+1)*t = c + 2*(2^k*t) := by ring
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc
    · rw [step_even_add c _ hc, ih]
      simp [oddc, hc]
    · rw [step_odd_add c _ hc]
      have e2 : 3*(2^k*t) = 2^k*(3*t) := by ring
      rw [e2, ih]
      have e3 : 3^(oddc (k+1) c)*t = 3^(oddc k (shortcutStep c))*(3*t) := by
        simp only [oddc, hc, ite_true]; ring
      rw [e3]

/-- Two shortcut steps: `1 + 2^(h+2) 3^e n ↦ 1 + 2^h 3^(e+1) n`. -/
theorem two_step (h e n : ℕ) :
    P (1 + 2^(h+2)*3^e*n) ↔ P (1 + 2^h*3^(e+1)*n) := by
  have e1 : 1 + 2^(h+2)*3^e*n = 1 + 2^2*(2^h*3^e*n) := by ring
  have e2 : 1 + 2^h*3^(e+1)*n = 1 + 3*(2^h*3^e*n) := by ring
  rw [e1, e2, affine_run hp 2]
  have : shortcutStep^[2] 1 = 1 := by decide
  have h2 : oddc 2 1 = 1 := by decide
  rw [this, h2, pow_one]

/-- Item 1, ordinary grade transport: `P(1 + 2^h 3^e n) ↔ X_(h+2e)(n)`. -/
theorem grade_transport (e : ℕ) : ∀ h n : ℕ,
    P (1 + 2^h*3^e*n) ↔ P (1 + 2^(h+2*e)*n) := by
  induction e with
  | zero => intro h n; simp
  | succ e ih =>
    intro h n
    rw [← two_step hp h e n, ih (h+2) n]
    have : h + 2 + 2*e = h + 2*(e+1) := by ring
    rw [this]

/-- A centre run reaching 1: `k` steps from `c` with `o` odd letters. -/
theorem centre_one {c k o : ℕ} (hr : shortcutStep^[k] c = 1) (ho : oddc k c = o) (a e n : ℕ) :
    P (c + 2^(k+a)*3^e*n) ↔ P (1 + 2^(a+2*(e+o))*n) := by
  have h1 : c + 2^(k+a)*3^e*n = c + 2^k*(2^a*3^e*n) := by ring
  rw [h1, affine_run hp k, hr, ho]
  have h2 : 1 + 3^o*(2^a*3^e*n) = 1 + 2^a*3^(e+o)*n := by ring
  rw [h2, grade_transport hp]

/-- A centre run stopping at 2; the last odd letter is reversed from `1 + 2·3^(e+o) n`. -/
theorem centre_two {c k o : ℕ} (hr : shortcutStep^[k] c = 2) (ho : oddc k c = o + 1) (e n : ℕ) :
    P (c + 2^k*3^e*n) ↔ P (1 + 2^(1+2*(e+o))*n) := by
  have h1 : c + 2^k*3^e*n = c + 2^k*(3^e*n) := by ring
  rw [h1, affine_run hp k, hr, ho]
  have h2 : 2 + 3^(o+1)*(3^e*n) = 2 + 3*(3^(e+o)*n) := by ring
  rw [h2, ← step_one_two, ← hp]
  have h3 : 1 + 2*(3^(e+o)*n) = 1 + 2^1*3^(e+o)*n := by ring
  rw [h3, grade_transport hp]

omit hp in
theorem ninefold (c X : ℕ) (hc : 1 ≤ c) : 9*(c + X) - 1 = (9*c - 1) + 9*X := by omega

/-- Item 1 (centre 4411, row 303): for `G ≥ 28`, `H = 35 + G%2`, `2E + 28 + G%2 = G`
(i.e. `E = (G+7-H)/2`), `C_G = 4411 + 2^H 3^E n` satisfies `Q(C_G) ↔ (X_G(n) ↔ X_(G+1)(n))`.
At `H = 35` the upper arm stops at 2 and reverses the legal odd letter from `1 + 2·3^(E+14) n`. -/
theorem ladder4411 (G H E n : ℕ) (hH : H = 35 + G % 2) (hE : 2*E + 28 + G % 2 = G) :
    (P (4411 + 2^H*3^E*n) ↔ P (9*(4411 + 2^H*3^E*n) - 1)) ↔
      (P (1 + 2^G*n) ↔ P (1 + 2^(G+1)*n)) := by
  subst hH
  have lo : P (4411 + 2^(35 + G % 2)*3^E*n) ↔ P (1 + 2^G*n) := by
    rw [show 35 + G % 2 = 33 + (2 + G % 2) by omega, centre_one hp run4411.1 run4411.2]
    rw [show 2 + G % 2 + 2*(E+13) = G by omega]
  have up : P (9*(4411 + 2^(35 + G % 2)*3^E*n) - 1) ↔ P (1 + 2^(G+1)*n) := by
    rw [ninefold 4411 _ (by decide), show 9*4411 - 1 = 39698 by norm_num,
      show 9*(2^(35 + G % 2)*3^E*n) = 2^(35 + G % 2)*3^(E+2)*n by ring]
    rcases Nat.mod_two_eq_zero_or_one G with h | h
    · rw [h, Nat.add_zero, centre_two hp run39698a.1 run39698a.2]
      rw [show 1 + 2*(E+2+12) = G+1 by omega]
    · rw [h, show (35:ℕ) + 1 = 36 + 0 from rfl, centre_one hp run39698b.1 run39698b.2]
      rw [show 0 + 2*(E+2+13) = G+1 by omega]
  rw [lo, up]

/-- Item 2 (centre 7444, row 224): for `G ≥ 26`, `J = 31 + G%2`, `2F + 22 + G%2 = G`
(i.e. `F = (G+9-J)/2`), `D_G = 7444 + 2^J 3^F n` satisfies `Q(D_G) ↔ (X_G(n) ↔ X_(G+1)(n))`. -/
theorem ladder7444 (G J F n : ℕ) (hJ : J = 31 + G % 2) (hF : 2*F + 22 + G % 2 = G) :
    (P (7444 + 2^J*3^F*n) ↔ P (9*(7444 + 2^J*3^F*n) - 1)) ↔
      (P (1 + 2^G*n) ↔ P (1 + 2^(G+1)*n)) := by
  subst hJ
  have lo : P (7444 + 2^(31 + G % 2)*3^F*n) ↔ P (1 + 2^G*n) := by
    rw [show 31 + G % 2 = 29 + (2 + G % 2) by omega, centre_one hp run7444.1 run7444.2]
    rw [show 2 + G % 2 + 2*(F+10) = G by omega]
  have up : P (9*(7444 + 2^(31 + G % 2)*3^F*n) - 1) ↔ P (1 + 2^(G+1)*n) := by
    rw [ninefold 7444 _ (by decide), show 9*7444 - 1 = 66995 by norm_num,
      show 9*(2^(31 + G % 2)*3^F*n) = 2^(31 + G % 2)*3^(F+2)*n by ring]
    rcases Nat.mod_two_eq_zero_or_one G with h | h
    · rw [h, Nat.add_zero, centre_two hp run66995a.1 run66995a.2]
      rw [show 1 + 2*(F+2+9) = G+1 by omega]
    · rw [h, show (31:ℕ) + 1 = 32 + 0 from rfl, centre_one hp run66995b.1 run66995b.2]
      rw [show 0 + 2*(F+2+10) = G+1 by omega]
  rw [lo, up]

omit hp in
/-- Row membership: `C_G` lies in row 303 (91 mod 144) once `E ≥ 2`; `D_G` lies in row 224
(244 mod 288) once `F ≥ 2`. -/
theorem rows (H E J F n : ℕ) (hH : 4 ≤ H) (hE : 2 ≤ E) (hJ : 5 ≤ J) (hF : 2 ≤ F) :
    (4411 + 2^H*3^E*n) % 144 = 91 ∧ (7444 + 2^J*3^F*n) % 288 = 244 := by
  obtain ⟨a, rfl⟩ : ∃ a, H = a + 4 := ⟨H-4, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, E = b + 2 := ⟨E-2, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, J = c + 5 := ⟨J-5, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, F = d + 2 := ⟨F-2, by omega⟩
  have e1 : 2^(a+4)*3^(b+2)*n = 144*(2^a*3^b*n) := by ring
  have e2 : 2^(c+5)*3^(d+2)*n = 288*(2^c*3^d*n) := by ring
  rw [e1, e2]; omega

end CollatzConjecture.ThreeGradeLadder
