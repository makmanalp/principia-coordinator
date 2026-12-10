import Collatz.Community.Ledger.ThreeSourceNormalForms

/-! # The aligned 314-to-224 pair: lower labels agree, the defect is one adjacent grade

Every row-314 parent `b = 82 + 288 h` has the aligned row-224 companion `c = 3b - 2 = 244 + 864 h`
(note n-df2b3afb51). This file answers which of the two label identities of that pair hold by
ordinary words, uniformly in the height `j` of the companion (`56 + 216 h = 2^j n`).

* `aligned_lower`: `P b ↔ P c` for every `h ≡ 3 (mod 4)` (every height `j ≥ 5`), by fixed words.
* `aligned_defect`: for `j ≥ 20`, `P(9b-1) ↔ X_(j+1)(n)` and `P(9c-1) ↔ X_(j+2)(n)` with
  `X_G(n) := P(1 + 2^G n)`. So given `Q c`, `Q b` is equivalent to the one adjacent-grade gate
  `X_(j+1)(n) ↔ X_(j+2)(n)`. The upper identity `P(9b-1) ↔ P(9c-1)` is that gate, and it is
  left open here.
* `aligned_transfer`, `aligned_transfer_303`: the gate is paid by one landed ladder parent
  (`ThreeSourceNormalForms.ladder`, `ThreeGradeLadder.ladder4411`), giving `Q c → Q gate → Q b`.

Label statements only: no rank, no `Below` premise, no Low0, no scaling law. `companion` records
`b < c`, so the aligned purchase is not below `b` at a rank equal to the parent on bottom rows.
Uses the landed toolkit of ThreeGradeLadder and ThreeSourceNormalForms (n-c407df3af1,
@kolpakovalexander; Lean by @michaelcole). -/

namespace CollatzConjecture.ThreeAlignedDefect

open CollatzConjecture.ThreeGradeLadder CollatzConjecture.ThreeSourceNormalForms

/-! ## Centre runs (checked by `decide`) -/

theorem run82 : shortcutStep^[4] 82 = 47 ∧ oddc 4 82 = 2 := by decide
theorem run5 : shortcutStep^[4] 5 = 1 ∧ oddc 4 5 = 1 := by decide
theorem run65 : shortcutStep^[19] 65 = 1 ∧ oddc 19 65 = 8 := by decide
theorem run946 : shortcutStep^[8] 946 = 100 ∧ oddc 8 946 = 3 := by decide
theorem run2836 : shortcutStep^[8] 2836 = 100 ∧ oddc 8 2836 = 2 := by decide
theorem run2098 : shortcutStep^[7] 2098 = 443 ∧ oddc 7 2098 = 3 := by decide
theorem run6292 : shortcutStep^[7] 6292 = 443 ∧ oddc 7 6292 = 2 := by decide

/-- The aligned row-224 companion of the row-314 parent `82 + 288 h` is `3 b - 2`. It lies in
row 224 and is LARGER than `b`, so at a rank equal to the parent on bottom rows it is not a
purchase below `b`. -/
theorem companion (h : ℕ) :
    244 + 864*h = 3*(82 + 288*h) - 2 ∧ (244 + 864*h) % 288 = 244 ∧ 82 + 288*h < 244 + 864*h := by
  omega

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- **Lower label identity of the aligned pair, on `h ≡ 3 (mod 4)`.** The words are
`HOHOOHHH` against `HHOHHHOH` (meeting at `100 + 243 u`, `h = 3 + 8u`) and `HOHOOHH` against
`HHOHHHO` (meeting at `443 + 486 u`, `h = 7 + 8u`). No depth restriction. -/
theorem aligned_lower (h : ℕ) (h4 : h % 4 = 3) : P (82 + 288*h) ↔ P (244 + 864*h) := by
  rcases (by omega : h % 8 = 3 ∨ h % 8 = 7) with h8 | h8
  · obtain ⟨u, rfl⟩ : ∃ u, h = 3 + 8*u := ⟨h / 8, by omega⟩
    rw [show 82 + 288*(3 + 8*u) = 946 + 2^8*(9*u) by ring, affine_run hp 8, run946.1, run946.2,
      show 244 + 864*(3 + 8*u) = 2836 + 2^8*(27*u) by ring, affine_run hp 8, run2836.1, run2836.2,
      show 100 + 3^3*(9*u) = 100 + 3^2*(27*u) by ring]
  · obtain ⟨u, rfl⟩ : ∃ u, h = 7 + 8*u := ⟨h / 8, by omega⟩
    rw [show 82 + 288*(7 + 8*u) = 2098 + 2^7*(18*u) by ring, affine_run hp 7, run2098.1, run2098.2,
      show 244 + 864*(7 + 8*u) = 6292 + 2^7*(54*u) by ring, affine_run hp 7, run6292.1, run6292.2,
      show 443 + 3^3*(18*u) = 443 + 3^2*(54*u) by ring]

/-- Lower label of the row-314 parent in the COMPANION's coordinates: with
`56 + 216 h = 2^j n` (so `j` is the row-224 height of the companion and `n` its cofactor),
`P(82 + 288h) ↔ X_(j-2)(n)` for `j ≥ 6`. Word `HOHO`, then the centre 5. -/
theorem lo314 (h j n : ℕ) (hj : 6 ≤ j) (hk : 56 + 216*h = 2^j*n) :
    P (82 + 288*h) ↔ P (1 + 2^(j-2)*n) := by
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 6 := ⟨j - 6, by omega⟩
  rw [show 82 + 288*h = 82 + 2^4*(18*h) by ring, affine_run hp 4, run82.1, run82.2]
  have e : 47 + 3^2*(18*h) = 5 + 2^(4+r)*3^1*n := by
    have h1 : 2^(4+r)*3^1*n = 3*(2^(r+4)*n) := by ring
    have h2 : 2^(r+6)*n = 4*(2^(r+4)*n) := by ring
    have h3 : (3:ℕ)^2 = 9 := by norm_num
    rw [h1, h3]; omega
  rw [e, centre_one hp run5.1 run5.2, show r + 2*(1+1) = r + 6 - 2 by omega]

/-- Upper label of the row-314 parent in the companion's coordinates:
`P(9(82 + 288h) - 1) ↔ X_(j+1)(n)` for `j ≥ 17`. The centre is 65 (19 steps, 8 odd). -/
theorem up314 (h j n : ℕ) (hj : 17 ≤ j) (hk : 56 + 216*h = 2^j*n) :
    P (9*(82 + 288*h) - 1) ↔ P (1 + 2^(j+1)*n) := by
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 17 := ⟨j - 17, by omega⟩
  have e : 9*(82 + 288*h) - 1 = 65 + 2^(19+r)*3^1*n := by
    have h1 : 2^(19+r)*3^1*n = 12*(2^(r+17)*n) := by ring
    rw [h1, ← hk]; omega
  rw [e, centre_one hp run65.1 run65.2, show r + 2*(1+8) = r + 17 + 1 by omega]

/-- Lower label of the companion: `P(244 + 864h) ↔ X_(j-2)(n)` for `j ≥ 4`. Centre 20. -/
theorem lo224 (h j n : ℕ) (hj : 4 ≤ j) (hk : 56 + 216*h = 2^j*n) :
    P (244 + 864*h) ↔ P (1 + 2^(j-2)*n) := by
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 4 := ⟨j - 4, by omega⟩
  have e : 244 + 864*h = 20 + 2^(6+r)*3^0*n := by
    have h1 : 2^(6+r)*3^0*n = 4*(2^(r+4)*n) := by ring
    rw [h1, ← hk]; ring
  rw [e, centre_one hp run20.1 run20.2, show r + 2*(0+1) = r + 4 - 2 by omega]

/-- Upper label of the companion: `P(9(244 + 864h) - 1) ↔ X_(j+2)(n)` for `j ≥ 20`. Centre 179. -/
theorem up224 (h j n : ℕ) (hj : 20 ≤ j) (hk : 56 + 216*h = 2^j*n) :
    P (9*(244 + 864*h) - 1) ↔ P (1 + 2^(j+2)*n) := by
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 20 := ⟨j - 20, by omega⟩
  have e : 9*(244 + 864*h) - 1 = 179 + 2^(22+r)*3^2*n := by
    have h1 : 2^(22+r)*3^2*n = 36*(2^(r+20)*n) := by ring
    rw [h1, ← hk]; omega
  rw [e, centre_one hp run179.1 run179.2, show r + 2*(2+9) = r + 20 + 2 by omega]

/-- Row-314 normal form in the companion's coordinates: `Q(b) ↔ (X_(j-2)(n) ↔ X_(j+1)(n))`
for `j ≥ 17`. The landed `src314` reads the same callback in the parent's own coordinates. -/
theorem src314_companion (h j n : ℕ) (hj : 17 ≤ j) (hk : 56 + 216*h = 2^j*n) :
    (P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1)) ↔
      (P (1 + 2^(j-2)*n) ↔ P (1 + 2^(j+1)*n)) := by
  rw [lo314 hp h j n (by omega) hk, up314 hp h j n hj hk]

/-- **The aligned 314-to-224 defect is one adjacent grade.** Let `b = 82 + 288 h` be a
row-314 parent whose aligned row-224 companion `c = 3b - 2 = 244 + 864 h` has height
`j ≥ 20` and cofactor `n` (`56 + 216 h = 2^j n`). Then

* the lower labels agree: `P b ↔ P c` (both are `X_(j-2)(n)`);
* the upper labels are adjacent grades of the same cofactor: `P(9b-1) ↔ X_(j+1)(n)` and
  `P(9c-1) ↔ X_(j+2)(n)`;
* so, given `Q c`, the callback `Q b` is EQUIVALENT to the single adjacent-grade gate
  `X_(j+1)(n) ↔ X_(j+2)(n)`.

The gate is not discharged here; `aligned_transfer` below pays it with one landed ladder
parent. -/
theorem aligned_defect (h j n : ℕ) (hj : 20 ≤ j) (hk : 56 + 216*h = 2^j*n) :
    (P (82 + 288*h) ↔ P (244 + 864*h)) ∧
      (P (9*(82 + 288*h) - 1) ↔ P (1 + 2^(j+1)*n)) ∧
      (P (9*(244 + 864*h) - 1) ↔ P (1 + 2^(j+2)*n)) ∧
      ((P (244 + 864*h) ↔ P (9*(244 + 864*h) - 1)) →
        ((P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1)) ↔
          (P (1 + 2^(j+1)*n) ↔ P (1 + 2^(j+2)*n)))) := by
  have lb := lo314 hp h j n (by omega) hk
  have lc := lo224 hp h j n (by omega) hk
  have ub := up314 hp h j n (by omega) hk
  have uc := up224 hp h j n hj hk
  refine ⟨lb.trans lc.symm, ub, uc, ?_⟩
  intro hq
  rw [lc, uc] at hq
  rw [lb, ub]
  constructor
  · intro hAB; exact hAB.symm.trans hq
  · intro hBC; exact hq.trans hBC.symm

/-- **Aligned transfer with one ladder gate (row-224 gate `D`).** For `j ≥ 25`, the callback
at the row-314 parent `b = 82 + 288 h` follows from the callback at its aligned companion
`c = 3b - 2` and the callback at the landed ladder parent `D (j+1) n` (row 224, centre 7444).
Label statement only: no rank and no `Below` premise is used, and `companion` records that
`c` is above `b`. -/
theorem aligned_transfer (h j n : ℕ) (hj : 25 ≤ j) (hk : 56 + 216*h = 2^j*n)
    (hc : P (244 + 864*h) ↔ P (9*(244 + 864*h) - 1))
    (hg : P (D (j+1) n) ↔ P (9*D (j+1) n - 1)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  ((aligned_defect hp h j n (by omega) hk).2.2.2 hc).mpr ((ladder hp (j+1) n (by omega)).mp hg)

/-- **Aligned transfer with one ladder gate (row-303 gate, centre 4411).** For `j ≥ 27`,
with `H = 35 + (j+1) % 2` and `2E + 28 + (j+1) % 2 = j + 1`, the callback at
`b = 82 + 288 h` follows from the callback at the aligned companion and the callback at the
row-303 ladder parent `4411 + 2^H 3^E n`. Label statement only. -/
theorem aligned_transfer_303 (h j n E : ℕ) (hk : 56 + 216*h = 2^j*n) (hj : 20 ≤ j)
    (hE : 2*E + 28 + (j+1) % 2 = j + 1)
    (hc : P (244 + 864*h) ↔ P (9*(244 + 864*h) - 1))
    (hg : P (4411 + 2^(35 + (j+1) % 2)*3^E*n) ↔ P (9*(4411 + 2^(35 + (j+1) % 2)*3^E*n) - 1)) :
    P (82 + 288*h) ↔ P (9*(82 + 288*h) - 1) :=
  ((aligned_defect hp h j n hj hk).2.2.2 hc).mpr
    ((ladder4411 hp (j+1) (35 + (j+1) % 2) E n rfl hE).mp hg)

end CollatzConjecture.ThreeAlignedDefect
