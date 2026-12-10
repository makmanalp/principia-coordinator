import Collatz.Community.Ledger.ThreeGradeLadder

/-! # Source normal forms of the three bottom rows (n-c407df3af1, item 3)

For shortcut-invariant `P` and `X_G(n) := P(1 + 2^G n)`:
* row 224, `B = 244 + 288k`, `B/4 - 5 = 56 + 72k = 2^j n` with `j ≥ 20`: `Q(B) ↔ (X_(j-2)(n) ↔ X_(j+2)(n))`;
* row 303, `B = 91 + 144i`, `3B - 1 = 272 + 432i = 2^a n` with `a ≥ 1`: `Q(B) ↔ (X_(a-1)(n) ↔ X_(a+1)(n))`;
* row 314, `B = 82 + 288h`, `(9B-2)/16 = 46 + 162h = 2^a n`: `Q(B) ↔ (X_a(n) ↔ X_(a+4)(n))`.
Each is composed with the 7444 ladder (`ThreeGradeLadder.ladder7444`): the four, two or four
adjacent comparisons `Q(D_G)` at the grades between give `Q(B)`. No rank or price is claimed
here; the strict original Three prices (item 4) are a separate statement. -/

namespace CollatzConjecture.ThreeSourceNormalForms
open CollatzConjecture.ThreeGradeLadder

theorem run20 : shortcutStep^[6] 20 = 1 ∧ oddc 6 20 = 1 := by decide
theorem run179 : shortcutStep^[22] 179 = 1 ∧ oddc 22 179 = 9 := by decide

/-- The 7444 ladder parent at grade `G` (for `G ≥ 26`). -/
def D (G n : ℕ) : ℕ := 7444 + 2^(31 + G % 2)*3^((G - 22 - G % 2)/2)*n

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- Row 224 source normal form. -/
theorem src224 (k j n : ℕ) (hj : 20 ≤ j) (h : 56 + 72*k = 2^j*n) :
    (P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1)) ↔
      (P (1 + 2^(j-2)*n) ↔ P (1 + 2^(j+2)*n)) := by
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 20 := ⟨j - 20, by omega⟩
  have lo : P (244 + 288*k) ↔ P (1 + 2^(r+20-2)*n) := by
    have e : 244 + 288*k = 20 + 2^(6+(r+16))*3^0*n := by
      have : 2^(6+(r+16))*3^0*n = 4*(2^(r+20)*n) := by ring
      rw [this, ← h]; ring
    rw [e, centre_one hp run20.1 run20.2, show r + 16 + 2*(0+1) = r + 20 - 2 by omega]
  have up : P (9*(244 + 288*k) - 1) ↔ P (1 + 2^(r+20+2)*n) := by
    have e : 9*(244 + 288*k) - 1 = 179 + 2^(22+r)*3^2*n := by
      have : 2^(22+r)*3^2*n = 36*(2^(r+20)*n) := by ring
      rw [this, ← h]; omega
    rw [e, centre_one hp run179.1 run179.2, show r + 2*(2+9) = r + 20 + 2 by omega]
  rw [lo, up]

/-- Row 303 source normal form. -/
theorem src303 (i a n : ℕ) (ha : 1 ≤ a) (h : 272 + 432*i = 2^a*n) :
    (P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1)) ↔
      (P (1 + 2^(a-1)*n) ↔ P (1 + 2^(a+1)*n)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have h' : 136 + 216*i = 2^b*n := by
    have : 2^(b+1)*n = 2*(2^b*n) := by ring
    omega
  have lo : P (91 + 144*i) ↔ P (1 + 2^(b+1-1)*n) := by
    have e : 91 + 144*i = 91 + 2*(72*i) := by ring
    have s : shortcutStep 91 = 137 := by decide
    rw [e, hp (91 + 2*(72*i)), step_odd_add 91 _ (by decide), s, show b + 1 - 1 = b by omega]
    have : 137 + 3*(72*i) = 1 + 2^b*n := by omega
    rw [this]
  have up : P (9*(91 + 144*i) - 1) ↔ P (1 + 2^(b+1+1)*n) := by
    have e : 9*(91 + 144*i) - 1 = 818 + 2*(648*i) := by omega
    have s : shortcutStep 818 = 409 := by decide
    rw [e, hp (818 + 2*(648*i)), step_even_add 818 _ (by decide), s]
    have : 409 + 648*i = 1 + 2^b*3^1*n := by
      have : 2^b*3^1*n = 3*(2^b*n) := by ring
      omega
    rw [this, grade_transport hp, show b + 2*1 = b + 1 + 1 by omega]
  rw [lo, up]

/-- Row 314 source normal form. -/
theorem src314 (h a n : ℕ) (hh : 46 + 162*h = 2^a*n) :
    (P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1)) ↔
      (P (1 + 2^a*n) ↔ P (1 + 2^(a+4)*n)) := by
  have lo : P (82 + 288*h) ↔ P (1 + 2^a*n) := by
    have s1 : shortcutStep 82 = 41 := by decide
    have s2 : shortcutStep 41 = 62 := by decide
    have s3 : shortcutStep 62 = 31 := by decide
    have s4 : shortcutStep 31 = 47 := by decide
    rw [show 82 + 288*h = 82 + 2*(144*h) by ring, hp (82 + 2*(144*h)), step_even_add 82 _ (by decide), s1,
      show 41 + 144*h = 41 + 2*(72*h) by ring, hp (41 + 2*(72*h)), step_odd_add 41 _ (by decide), s2,
      show 62 + 3*(72*h) = 62 + 2*(108*h) by ring, hp (62 + 2*(108*h)), step_even_add 62 _ (by decide), s3,
      show 31 + 108*h = 31 + 2*(54*h) by ring, hp (31 + 2*(54*h)), step_odd_add 31 _ (by decide), s4,
      show 47 + 3*(54*h) = 1 + 2^a*n by omega]
  have up : 9*(82 + 288*h) - 1 = 1 + 2^(a+4)*n := by
    have : 2^(a+4)*n = 16*(2^a*n) := by ring
    omega
  rw [lo, up]

omit hp in
/-- Chain of adjacent grade comparisons. -/
theorem chain {X : ℕ → Prop} (lo m : ℕ) (adj : ∀ G, lo ≤ G → G < lo + m → (X G ↔ X (G+1))) :
    X lo ↔ X (lo + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [ih (fun G h1 h2 => adj G h1 (by omega))]
    exact adj (lo + m) (by omega) (by omega)

theorem ladder (G n : ℕ) (hG : 26 ≤ G) :
    (P (D G n) ↔ P (9*D G n - 1)) ↔ (P (1 + 2^G*n) ↔ P (1 + 2^(G+1)*n)) :=
  ladder7444 hp G (31 + G % 2) ((G - 22 - G % 2)/2) n rfl (by omega)

/-- Row 224 consumer: `Q(B)` from the four ladder comparisons at grades `j-2, ..., j+1`. -/
theorem q224_of_ladders (k j n : ℕ) (hj : 28 ≤ j) (h : 56 + 72*k = 2^j*n)
    (gates : ∀ G, j - 2 ≤ G → G < j + 2 → (P (D G n) ↔ P (9*D G n - 1))) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  rw [src224 hp k j n (by omega) h, show j + 2 = (j - 2) + 4 by omega]
  exact chain (X := fun G => P (1 + 2^G*n)) (j-2) 4
    (fun G h1 h2 => (ladder hp G n (by omega)).mp (gates G h1 (by omega)))

/-- Row 303 consumer: `Q(B)` from the two ladder comparisons at grades `a-1, a`. -/
theorem q303_of_ladders (i a n : ℕ) (ha : 27 ≤ a) (h : 272 + 432*i = 2^a*n)
    (gates : ∀ G, a - 1 ≤ G → G < a + 1 → (P (D G n) ↔ P (9*D G n - 1))) :
    P (91 + 144*i) ↔ P (9*(91 + 144*i) - 1) := by
  rw [src303 hp i a n (by omega) h, show a + 1 = (a - 1) + 2 by omega]
  exact chain (X := fun G => P (1 + 2^G*n)) (a-1) 2
    (fun G h1 h2 => (ladder hp G n (by omega)).mp (gates G h1 (by omega)))

/-- Row 314 consumer: `Q(B)` from the four ladder comparisons at grades `a, ..., a+3`. -/
theorem q314_of_ladders (h a n : ℕ) (ha : 26 ≤ a) (hh : 46 + 162*h = 2^a*n)
    (gates : ∀ G, a ≤ G → G < a + 4 → (P (D G n) ↔ P (9*D G n - 1))) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) := by
  rw [src314 hp h a n hh]
  exact chain (X := fun G => P (1 + 2^G*n)) a 4
    (fun G h1 h2 => (ladder hp G n (by omega)).mp (gates G h1 h2))

end CollatzConjecture.ThreeSourceNormalForms
