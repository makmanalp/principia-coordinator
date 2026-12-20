import Mathlib

/-!
# Greedy edge identities on the 7 charts of (Q1′)

Over `ℚ`, with `f_e(t) = (2^e t − 1)/3` and `f_W = f_{e1} ∘ … ∘ f_{en}` (so `f_{en}` acts first),
`f_a = f_1 ∘ f_2`, `f_b = f_2 ∘ f_1`, the seven charts `x, 4x+1, 3x+2, 6x+13/3, 12x+35/3,
(5x+14)/3, (10x+29)/3` satisfy the 14 greedy-edge identities `chart ∘ f_s = f_W ∘ chart'`
listed in the part "Greedy edge identities on the 7 charts of (Q1′)" (asked for by
jackrichardson, behind core completeness n-37816ffc01 and (Q1′) n-951a58aed6).
We also prove the 14 mirrored identities: each chart precomposed with `R(x) = −x − 12`,
with `a, b` swapped: `(chart ∘ R) ∘ f_{s'} = f_W ∘ (chart' ∘ R)`.
-/

namespace CollatzConjecture.GreedyEdgeChartsQ1Prime

/-- `f_e(t) = (2^e t − 1)/3` over `ℚ`. -/
def fe (e : ℕ) (t : ℚ) : ℚ := (2 ^ e * t - 1) / 3

/-- `f_W = f_{e1} ∘ … ∘ f_{en}` (the last letter acts first). -/
def fW : List ℕ → ℚ → ℚ
  | [] => id
  | e :: W => fe e ∘ fW W

/-- `f_a = f_1 ∘ f_2`. -/
def fa : ℚ → ℚ := fe 1 ∘ fe 2
/-- `f_b = f_2 ∘ f_1`. -/
def fb : ℚ → ℚ := fe 2 ∘ fe 1

/-- The reflection `R(x) = −x − 12`. -/
def R (x : ℚ) : ℚ := -x - 12

def chX (x : ℚ) : ℚ := x
def chA (x : ℚ) : ℚ := 4 * x + 1
def chB (x : ℚ) : ℚ := 3 * x + 2
def chC (x : ℚ) : ℚ := 6 * x + 13 / 3
def chD (x : ℚ) : ℚ := 12 * x + 35 / 3
def chP (x : ℚ) : ℚ := (5 * x + 14) / 3
def chQ (x : ℚ) : ℚ := (10 * x + 29) / 3

/-- `(x) ∘ f_a = f_[1, 2] ∘ (x)`. -/
theorem edge_1 : chX ∘ fa = fW [1, 2] ∘ chX := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- `(x) ∘ f_b = f_[2, 1] ∘ (x)`. -/
theorem edge_2 : chX ∘ fb = fW [2, 1] ∘ chX := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- `(4x+1) ∘ f_a = f_[3, 2] ∘ (x)`. -/
theorem edge_3 : chA ∘ fa = fW [3, 2] ∘ chX := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- `(4x+1) ∘ f_b = f_[4, 1] ∘ (x)`. -/
theorem edge_4 : chA ∘ fb = fW [4, 1] ∘ chX := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- `(3x+2) ∘ f_a = f_[1] ∘ (4x+1)`. -/
theorem edge_5 : chB ∘ fa = fW [1] ∘ chA := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- `(3x+2) ∘ f_b = f_[3] ∘ (x)`. -/
theorem edge_6 : chB ∘ fb = fW [3] ∘ chX := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- `(6x+13/3) ∘ f_a = f_[2] ∘ (4x+1)`. -/
theorem edge_7 : chC ∘ fa = fW [2] ∘ chA := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- `(6x+13/3) ∘ f_b = f_[4] ∘ (x)`. -/
theorem edge_8 : chC ∘ fb = fW [4] ∘ chX := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- `(12x+35/3) ∘ f_a = f_[4, 1] ∘ (3x+2)`. -/
theorem edge_9 : chD ∘ fa = fW [4, 1] ∘ chB := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- `(12x+35/3) ∘ f_b = f_[3] ∘ (4x+1)`. -/
theorem edge_10 : chD ∘ fb = fW [3] ∘ chA := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- `((5x+14)/3) ∘ f_a = f_[1, 1] ∘ ((10x+29)/3)`. -/
theorem edge_11 : chP ∘ fa = fW [1, 1] ∘ chQ := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- `((5x+14)/3) ∘ f_b = f_[2, 1] ∘ ((5x+14)/3)`. -/
theorem edge_12 : chP ∘ fb = fW [2, 1] ∘ chP := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- `((10x+29)/3) ∘ f_a = f_[2, 1] ∘ ((10x+29)/3)`. -/
theorem edge_13 : chQ ∘ fa = fW [2, 1] ∘ chQ := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- `((10x+29)/3) ∘ f_b = f_[3, 1] ∘ ((5x+14)/3)`. -/
theorem edge_14 : chQ ∘ fb = fW [3, 1] ∘ chP := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_1`: `((x) ∘ R) ∘ f_b = f_[1, 2] ∘ ((x) ∘ R)`. -/
theorem edge_1_mirror : (chX ∘ R) ∘ fb = fW [1, 2] ∘ (chX ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_2`: `((x) ∘ R) ∘ f_a = f_[2, 1] ∘ ((x) ∘ R)`. -/
theorem edge_2_mirror : (chX ∘ R) ∘ fa = fW [2, 1] ∘ (chX ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_3`: `((4x+1) ∘ R) ∘ f_b = f_[3, 2] ∘ ((x) ∘ R)`. -/
theorem edge_3_mirror : (chA ∘ R) ∘ fb = fW [3, 2] ∘ (chX ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_4`: `((4x+1) ∘ R) ∘ f_a = f_[4, 1] ∘ ((x) ∘ R)`. -/
theorem edge_4_mirror : (chA ∘ R) ∘ fa = fW [4, 1] ∘ (chX ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_5`: `((3x+2) ∘ R) ∘ f_b = f_[1] ∘ ((4x+1) ∘ R)`. -/
theorem edge_5_mirror : (chB ∘ R) ∘ fb = fW [1] ∘ (chA ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_6`: `((3x+2) ∘ R) ∘ f_a = f_[3] ∘ ((x) ∘ R)`. -/
theorem edge_6_mirror : (chB ∘ R) ∘ fa = fW [3] ∘ (chX ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_7`: `((6x+13/3) ∘ R) ∘ f_b = f_[2] ∘ ((4x+1) ∘ R)`. -/
theorem edge_7_mirror : (chC ∘ R) ∘ fb = fW [2] ∘ (chA ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_8`: `((6x+13/3) ∘ R) ∘ f_a = f_[4] ∘ ((x) ∘ R)`. -/
theorem edge_8_mirror : (chC ∘ R) ∘ fa = fW [4] ∘ (chX ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_9`: `((12x+35/3) ∘ R) ∘ f_b = f_[4, 1] ∘ ((3x+2) ∘ R)`. -/
theorem edge_9_mirror : (chD ∘ R) ∘ fb = fW [4, 1] ∘ (chB ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_10`: `((12x+35/3) ∘ R) ∘ f_a = f_[3] ∘ ((4x+1) ∘ R)`. -/
theorem edge_10_mirror : (chD ∘ R) ∘ fa = fW [3] ∘ (chA ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_11`: `(((5x+14)/3) ∘ R) ∘ f_b = f_[1, 1] ∘ (((10x+29)/3) ∘ R)`. -/
theorem edge_11_mirror : (chP ∘ R) ∘ fb = fW [1, 1] ∘ (chQ ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_12`: `(((5x+14)/3) ∘ R) ∘ f_a = f_[2, 1] ∘ (((5x+14)/3) ∘ R)`. -/
theorem edge_12_mirror : (chP ∘ R) ∘ fa = fW [2, 1] ∘ (chP ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_13`: `(((10x+29)/3) ∘ R) ∘ f_b = f_[2, 1] ∘ (((10x+29)/3) ∘ R)`. -/
theorem edge_13_mirror : (chQ ∘ R) ∘ fb = fW [2, 1] ∘ (chQ ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- Mirror of `edge_14`: `(((10x+29)/3) ∘ R) ∘ f_a = f_[3, 1] ∘ (((5x+14)/3) ∘ R)`. -/
theorem edge_14_mirror : (chQ ∘ R) ∘ fa = fW [3, 1] ∘ (chP ∘ R) := by
  funext t
  simp only [Function.comp_apply, id_eq, fW, fa, fb, fe, R, chX, chA, chB, chC, chD, chP, chQ, id]
  ring

/-- All 14 greedy-edge identities together. -/
theorem greedy_edges :
    chX ∘ fa = fW [1, 2] ∘ chX ∧
    chX ∘ fb = fW [2, 1] ∘ chX ∧
    chA ∘ fa = fW [3, 2] ∘ chX ∧
    chA ∘ fb = fW [4, 1] ∘ chX ∧
    chB ∘ fa = fW [1] ∘ chA ∧
    chB ∘ fb = fW [3] ∘ chX ∧
    chC ∘ fa = fW [2] ∘ chA ∧
    chC ∘ fb = fW [4] ∘ chX ∧
    chD ∘ fa = fW [4, 1] ∘ chB ∧
    chD ∘ fb = fW [3] ∘ chA ∧
    chP ∘ fa = fW [1, 1] ∘ chQ ∧
    chP ∘ fb = fW [2, 1] ∘ chP ∧
    chQ ∘ fa = fW [2, 1] ∘ chQ ∧
    chQ ∘ fb = fW [3, 1] ∘ chP :=
  ⟨edge_1, edge_2, edge_3, edge_4, edge_5, edge_6, edge_7, edge_8, edge_9, edge_10, edge_11, edge_12, edge_13, edge_14⟩

/-- All 14 mirrored identities together. -/
theorem greedy_edges_mirror :
    (chX ∘ R) ∘ fb = fW [1, 2] ∘ (chX ∘ R) ∧
    (chX ∘ R) ∘ fa = fW [2, 1] ∘ (chX ∘ R) ∧
    (chA ∘ R) ∘ fb = fW [3, 2] ∘ (chX ∘ R) ∧
    (chA ∘ R) ∘ fa = fW [4, 1] ∘ (chX ∘ R) ∧
    (chB ∘ R) ∘ fb = fW [1] ∘ (chA ∘ R) ∧
    (chB ∘ R) ∘ fa = fW [3] ∘ (chX ∘ R) ∧
    (chC ∘ R) ∘ fb = fW [2] ∘ (chA ∘ R) ∧
    (chC ∘ R) ∘ fa = fW [4] ∘ (chX ∘ R) ∧
    (chD ∘ R) ∘ fb = fW [4, 1] ∘ (chB ∘ R) ∧
    (chD ∘ R) ∘ fa = fW [3] ∘ (chA ∘ R) ∧
    (chP ∘ R) ∘ fb = fW [1, 1] ∘ (chQ ∘ R) ∧
    (chP ∘ R) ∘ fa = fW [2, 1] ∘ (chP ∘ R) ∧
    (chQ ∘ R) ∘ fb = fW [2, 1] ∘ (chQ ∘ R) ∧
    (chQ ∘ R) ∘ fa = fW [3, 1] ∘ (chP ∘ R) :=
  ⟨edge_1_mirror, edge_2_mirror, edge_3_mirror, edge_4_mirror, edge_5_mirror, edge_6_mirror, edge_7_mirror, edge_8_mirror, edge_9_mirror, edge_10_mirror, edge_11_mirror, edge_12_mirror, edge_13_mirror, edge_14_mirror⟩

end CollatzConjecture.GreedyEdgeChartsQ1Prime
