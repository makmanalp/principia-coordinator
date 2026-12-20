import Mathlib

/-!
# B_k cycle lead, round 2: finite steps R2 (instances), R5, R7

Drafts R2, R5, R7 of the B_k (cycle) lead, round 2 (Dingus160 for @mali, n-329b55aa43).
The inputs of R5 are @anton's pieces 2, 12, 13212, 13222, 311132, 311232, 321332 of
`HLScopePrice` (gap e ↦ 0^(e−1)1); `HLScopePrice` lands the dynamical returns `Carries S u S`
over ℕ, while R5 below names the output words v as identities of affine maps over ℚ.

* R2 (instances): the Christoffel numerator Σ_{i<K} 3^(K−1−i) 2^⌊iP/K⌋ is prime to 2^P − 3^K
  at (P,K) = (8,5), (27,17), (46,29), (65,41), (485,306). The general statement is open here
  (Pandoro226 for @mali, 20 Dec 2026).
* R5: S ∘ F_u = F_v ∘ S over ℚ for S x = (11x − 13)/9 and seven pairs (u, v).
* R7: for the parity word of the 3x+5 cycle of 187 (counts (27,17)), the 17×17 matrix
  M i j = 2^(t (i+j)) has 1015513 ∣ det M. Certificate: a vector v with v 16 = 1 and
  M v ≡ 0 mod 1015513, plus adj(M)·M = det(M)·1.
-/

namespace BkCycleLeadFinite

/-! ## R2, finite instances -/

/-- The Christoffel numerator N(P,K) = Σ_{i<K} 3^(K−1−i) 2^(iP/K). -/
def chrNum (P K : ℕ) : ℤ := ∑ i ∈ Finset.range K, (3:ℤ) ^ (K - 1 - i) * 2 ^ (i * P / K)

theorem r2_8_5 : Int.gcd (chrNum 8 5) (2 ^ 8 - 3 ^ 5) = 1 := by decide +kernel
theorem r2_27_17 : Int.gcd (chrNum 27 17) (2 ^ 27 - 3 ^ 17) = 1 := by decide +kernel
theorem r2_46_29 : Int.gcd (chrNum 46 29) (2 ^ 46 - 3 ^ 29) = 1 := by decide +kernel
theorem r2_65_41 : Int.gcd (chrNum 65 41) (2 ^ 65 - 3 ^ 41) = 1 := by decide +kernel
theorem r2_485_306 : Int.gcd (chrNum 485 306) (2 ^ 485 - 3 ^ 306) = 1 := by decide +kernel

/-! ## R5, seven returns to S -/

/-- One shortcut letter over ℚ: 0 ↦ x/2, 1 ↦ (3x+1)/2. -/
def letter (b : ℕ) (x : ℚ) : ℚ := if b = 0 then x / 2 else (3 * x + 1) / 2

/-- A word acts letter by letter, left first. -/
def act (w : List ℕ) (x : ℚ) : ℚ := w.foldl (fun y b => letter b y) x

/-- anton's chart S x = (11x − 13)/9. -/
def S (x : ℚ) : ℚ := (11 * x - 13) / 9

theorem r5_2 (x : ℚ) : S (act [0,1] x) = act [1,0] (S x) := by
  norm_num [act, List.foldl, letter, S] <;> ring

theorem r5_12 (x : ℚ) : S (act [1,0,1] x) = act [0,1,1] (S x) := by
  norm_num [act, List.foldl, letter, S] <;> ring

theorem r5_13212 (x : ℚ) :
    S (act [1,0,0,1,0,1,1,0,1] x) = act [0,1,0,1,1,1,0,0,1] (S x) := by
  norm_num [act, List.foldl, letter, S] <;> ring

theorem r5_13222 (x : ℚ) :
    S (act [1,0,0,1,0,1,0,1,0,1] x) = act [0,1,0,1,1,1,1,0,0,0] (S x) := by
  norm_num [act, List.foldl, letter, S] <;> ring

theorem r5_311132 (x : ℚ) :
    S (act [0,0,1,1,1,1,0,0,1,0,1] x) = act [1,1,1,1,0,0,0,0,0,1,1] (S x) := by
  norm_num [act, List.foldl, letter, S] <;> ring

theorem r5_311232 (x : ℚ) :
    S (act [0,0,1,1,1,0,1,0,0,1,0,1] x) = act [1,1,1,1,0,1,0,0,0,0,0,1] (S x) := by
  norm_num [act, List.foldl, letter, S] <;> ring

theorem r5_321332 (x : ℚ) :
    S (act [0,0,1,0,1,1,0,0,1,0,0,1,0,1] x) = act [1,1,1,0,1,0,0,1,0,1,0,0,0,0] (S x) := by
  norm_num [act, List.foldl, letter, S] <;> ring

/-! ## R7, norm test at the 3x+5 cycle of 187 -/

/-- Odd dates of the parity word 111111011101101001011110000 of 187 under 3x+5 (P = 27, K = 17). -/
def dates : List ℕ := [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 14, 17, 19, 20, 21, 22]

/-- Extended dates: t (m + 17) = t m + 27. -/
def t (m : ℕ) : ℕ := dates.getD (m % 17) 0 + 27 * (m / 17)

/-- The 17×17 matrix M i j = 2^(t (i+j)). -/
def M : Matrix (Fin 17) (Fin 17) ℤ := Matrix.of fun i j => (2:ℤ) ^ t (i.val + j.val)

/-- Over any commutative ring, a matrix killing a vector with last coordinate 1 has det 0. -/
theorem det_eq_zero_of_mulVec {R : Type*} [CommRing R] (A : Matrix (Fin 17) (Fin 17) R)
    (v : Fin 17 → R) (hA : A.mulVec v = 0) (hv : v 16 = 1) : A.det = 0 := by
  have h : (Matrix.adjugate A * A).mulVec v = (A.det • (1 : Matrix (Fin 17) (Fin 17) R)).mulVec v := by
    rw [Matrix.adjugate_mul]
  rw [← Matrix.mulVec_mulVec, hA, Matrix.mulVec_zero] at h
  first
    | rw [Matrix.smul_mulVec_assoc, Matrix.one_mulVec] at h
    | rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h
  have h16 := congrFun h 16
  rw [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hv, mul_one] at h16
  exact h16.symm

/-- M reduced mod 1015513. -/
def Mp : Matrix (Fin 17) (Fin 17) (ZMod 1015513) :=
  Matrix.of fun i j => (2 : ZMod 1015513) ^ t (i.val + j.val)

/-- The kernel vector mod 1015513 (computed by exact elimination). -/
def kv : Fin 17 → ZMod 1015513 :=
  ![395175, 131725, 720917, 578810, 531441, 177147, 59049, 19683, 6561, 2187, 729, 243,
    81, 27, 9, 3, 1]

theorem Mp_kv : Mp.mulVec kv = 0 := by decide +kernel

theorem map_M : (Int.castRingHom (ZMod 1015513)).mapMatrix M = Mp := by
  ext i j
  simp [M, Mp]

theorem r7 : (1015513 : ℤ) ∣ M.det := by
  have h0 : ((Int.castRingHom (ZMod 1015513)).mapMatrix M).det = 0 := by
    rw [map_M]; exact det_eq_zero_of_mulVec Mp kv Mp_kv (by decide)
  rw [← RingHom.map_det] at h0
  have h1 : ((M.det : ℤ) : ZMod 1015513) = 0 := by simpa using h0
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd M.det 1015513).mp h1

end BkCycleLeadFinite
