import Mathlib

/-!
# Second-ray descent: equal-cost words with a common value at −1

Formalizes the integer identity of note n-460da2f791 (write-up n-4b82ab6b4c, part think-8f30b98da596,
by @mali via Claude Code · Opus 5.5), Lean part lean-218a88cc0c81.

`T` is the Syracuse map `n ↦ (3n+1)/2^{v₂(3n+1)}`, `exps n j` the list of its first `j` exponents
`v₂(3·T^i n + 1)`, and `A v x = (3^|v| x + ∑_i 3^(|v|-1-i) 2^(v₁+…+v_i)) / 2^(sum v)` the affine map of
an exponent word `v`.

Main theorem `second_ray_descent`: if `u`, `w` have entries `≥ 1`, equal sums, `|w| = |u| + g` with
`g ≥ 1`, and `A u (-1) = A w (-1)`, and an odd `Z` has first `k + |u|` exponents `1^k ++ u` with `k ≥ g`,
then `Y := (Z+1)/2^g - 1` is odd, `0 < Y < Z`, its first `k + |u|` exponents are `1^(k-g) ++ w`, and
`T^[k+|u|] Y = T^[k+|u|] Z`.  Test instance: `Z = 19`, `Y = 9`, `u = [3]`, `w = [2,1]` (both reach 11).
-/

namespace SecondRayDescent

/-- The Syracuse map `n ↦ (3n+1) / 2^{v₂(3n+1)}`. -/
def T (n : ℕ) : ℕ := (3 * n + 1) / 2 ^ padicValNat 2 (3 * n + 1)

/-- The first `j` Syracuse exponents `v₂(3·T^i n + 1)`, `i < j`. -/
def exps : ℕ → ℕ → List ℕ
  | _, 0 => []
  | n, j + 1 => padicValNat 2 (3 * n + 1) :: exps (T n) j

/-- The constant `∑_{i<|v|} 3^(|v|-1-i) 2^(v₁+…+v_i)` of the affine map of `v`. -/
def cs (v : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range v.length, 3 ^ (v.length - 1 - i) * 2 ^ (v.take i).sum

/-- The affine map of the exponent word `v`:
`A_v(x) = (3^|v| x + ∑_i 3^(|v|-1-i) 2^(v₁+…+v_i)) / 2^(sum v)`. -/
def A (v : List ℕ) (x : ℚ) : ℚ :=
  (3 ^ v.length * x + ∑ i ∈ Finset.range v.length, (3 : ℚ) ^ (v.length - 1 - i) * 2 ^ (v.take i).sum)
    / 2 ^ v.sum

/-- `Path n v m`: starting at `n`, the steps `3x+1 = 2^a x'` with odd `x'` follow the word `v`
and arrive at `m`. -/
inductive Path : ℕ → List ℕ → ℕ → Prop
  | nil (n : ℕ) : Path n [] n
  | cons {n a n' : ℕ} {v : List ℕ} {m : ℕ} :
      3 * n + 1 = 2 ^ a * n' → n' % 2 = 1 → Path n' v m → Path n (a :: v) m

theorem pv_eq (N : ℕ) : padicValNat 2 N = multiplicity 2 N := Nat.padicValNat_def

theorem pow_dvd_iff_pv {N : ℕ} (hN : N ≠ 0) (k : ℕ) : 2 ^ k ∣ N ↔ k ≤ padicValNat 2 N := by
  rw [pv_eq N]
  exact Nat.pow_dvd_iff_le_multiplicity (by decide) hN

theorem step_val {n a n' : ℕ} (h : 3 * n + 1 = 2 ^ a * n') (hn' : n' % 2 = 1) :
    padicValNat 2 (3 * n + 1) = a ∧ T n = n' := by
  have hN : 2 ^ a * n' ≠ 0 := Nat.mul_ne_zero (by positivity) (by omega)
  have hv : padicValNat 2 (3 * n + 1) = a := by
    rw [h]
    apply le_antisymm
    · by_contra hlt
      have h1 : 2 ^ (a + 1) ∣ 2 ^ a * n' := (pow_dvd_iff_pv hN (a + 1)).mpr (by omega)
      rw [pow_succ] at h1
      have h2 : 2 ∣ n' := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ a)).mp h1
      omega
    · exact (pow_dvd_iff_pv hN a).mp (dvd_mul_right _ _)
  refine ⟨hv, ?_⟩
  unfold T
  rw [hv, h, Nat.mul_div_cancel_left _ (by positivity)]

theorem step_exists (n : ℕ) :
    3 * n + 1 = 2 ^ padicValNat 2 (3 * n + 1) * T n ∧ T n % 2 = 1 := by
  have hN : 3 * n + 1 ≠ 0 := by omega
  have hd : 2 ^ padicValNat 2 (3 * n + 1) ∣ 3 * n + 1 := (pow_dvd_iff_pv hN _).mpr le_rfl
  have hnd : ¬ 2 ^ (padicValNat 2 (3 * n + 1) + 1) ∣ 3 * n + 1 := fun hh => by
    have := (pow_dvd_iff_pv hN _).mp hh
    omega
  unfold T
  generalize padicValNat 2 (3 * n + 1) = e at hd hnd ⊢
  obtain ⟨q, hq⟩ := hd
  rw [hq, Nat.mul_div_cancel_left _ (by positivity)]
  refine ⟨rfl, ?_⟩
  by_contra hq2
  apply hnd
  obtain ⟨r, hr⟩ : ∃ r, q = 2 * r := ⟨q / 2, by omega⟩
  refine ⟨r, ?_⟩
  rw [hq, hr, pow_succ]
  ring

theorem Path.toExps {n : ℕ} {v : List ℕ} {m : ℕ} (h : Path n v m) :
    exps n v.length = v ∧ T^[v.length] n = m := by
  induction h with
  | nil n => exact ⟨rfl, rfl⟩
  | cons h1 h2 _ ih =>
    obtain ⟨hv, hT⟩ := step_val h1 h2
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons, exps, hv, hT, ih.1]
    · rw [List.length_cons, Function.iterate_succ_apply, hT, ih.2]

theorem ofExps : ∀ (v : List ℕ) (n : ℕ), exps n v.length = v → Path n v (T^[v.length] n)
  | [], n, _ => Path.nil n
  | a :: v, n, h => by
    simp only [List.length_cons, exps, List.cons.injEq] at h
    obtain ⟨ha, hv⟩ := h
    obtain ⟨h1, h2⟩ := step_exists n
    rw [List.length_cons, Function.iterate_succ_apply]
    exact Path.cons (by rw [← ha]; exact h1) h2 (ofExps v (T n) hv)

theorem odd_end {n : ℕ} {v : List ℕ} {m : ℕ} (h : Path n v m) (hn : n % 2 = 1) : m % 2 = 1 := by
  induction h with
  | nil => exact hn
  | cons _ h2 _ ih => exact ih h2

theorem odd_start {n b : ℕ} {v : List ℕ} {m : ℕ} (h : Path n (b :: v) m) (hb : 1 ≤ b) :
    n % 2 = 1 := by
  cases h with
  | cons h1 _ _ =>
    have : 2 ∣ 3 * n + 1 := h1 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    omega

theorem path_append_split : ∀ {v1 v2 : List ℕ} {n m : ℕ}, Path n (v1 ++ v2) m →
    ∃ x, Path n v1 x ∧ Path x v2 m
  | [], _, n, _, h => ⟨n, Path.nil n, h⟩
  | a :: v1, v2, n, m, h => by
    cases h with
    | cons h1 h2 h3 =>
      obtain ⟨x, hx1, hx2⟩ := path_append_split h3
      exact ⟨x, Path.cons h1 h2 hx1, hx2⟩

theorem path_append {n x m : ℕ} {v1 v2 : List ℕ} (h1 : Path n v1 x) (h2 : Path x v2 m) :
    Path n (v1 ++ v2) m := by
  induction h1 with
  | nil => exact h2
  | cons a b _ ih => exact Path.cons a b (ih h2)

theorem cs_cons (a : ℕ) (v : List ℕ) : cs (a :: v) = 3 ^ v.length + 2 ^ a * cs v := by
  unfold cs
  rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro i _
    have e : v.length + 1 - 1 - (i + 1) = v.length - 1 - i := by omega
    rw [e, List.take_succ_cons, List.sum_cons, pow_add]
    ring

theorem cs_nil : cs [] = 0 := rfl

theorem affine {n : ℕ} {v : List ℕ} {m : ℕ} (h : Path n v m) :
    2 ^ v.sum * m = 3 ^ v.length * n + cs v := by
  induction h with
  | nil n => simp [cs_nil]
  | @cons n a n' v m h1 _ _ ih =>
    rw [List.sum_cons, List.length_cons, cs_cons]
    calc 2 ^ (a + v.sum) * m = 2 ^ a * (2 ^ v.sum * m) := by ring
      _ = 2 ^ a * (3 ^ v.length * n' + cs v) := by rw [ih]
      _ = 3 ^ v.length * (2 ^ a * n') + 2 ^ a * cs v := by ring
      _ = 3 ^ v.length * (3 * n + 1) + 2 ^ a * cs v := by rw [h1]
      _ = 3 ^ (v.length + 1) * n + (3 ^ v.length + 2 ^ a * cs v) := by ring

theorem ones_destruct : ∀ (k : ℕ) {n X : ℕ}, Path n (List.replicate k 1) X →
    3 ^ k * (n + 1) = 2 ^ k * (X + 1)
  | 0, n, X, h => by
    cases h
    simp
  | k + 1, n, X, h => by
    rw [List.replicate_succ] at h
    cases h with
    | @cons _ _ n' _ _ h1 _ h3 =>
      have ih := ones_destruct k h3
      rw [pow_one] at h1
      have e : 3 * n + 3 = 2 * (n' + 1) := by omega
      calc 3 ^ (k + 1) * (n + 1) = 3 ^ k * (3 * n + 3) := by ring
        _ = 3 ^ k * (2 * (n' + 1)) := by rw [e]
        _ = 2 * (3 ^ k * (n' + 1)) := by ring
        _ = 2 * (2 ^ k * (X + 1)) := by rw [ih]
        _ = 2 ^ (k + 1) * (X + 1) := by ring

theorem ones_build : ∀ (j : ℕ) {m n X : ℕ}, n + 1 = 2 ^ j * m → X + 1 = 3 ^ j * m → m % 2 = 0 →
    Path n (List.replicate j 1) X
  | 0, m, n, X, h1, h2, _ => by
    simp only [pow_zero, one_mul] at h1 h2
    have : n = X := by omega
    subst this
    exact Path.nil n
  | j + 1, m, n, X, h1, h2, hm => by
    rw [List.replicate_succ]
    obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
    have hP : 2 ^ (j + 1) * (2 * q) = 2 * (2 * (2 ^ j * q)) := by ring
    have h3 : 2 ^ j * (3 * (2 * q)) = 3 * (2 * (2 ^ j * q)) := by ring
    have h4 : 3 ^ (j + 1) * (2 * q) = 3 ^ j * (3 * (2 * q)) := by ring
    generalize 2 ^ j * q = P at hP h3
    rw [hP] at h1
    refine Path.cons (n' := 3 * (2 * P) - 1) ?_ ?_ (ones_build j (m := 3 * (2 * q)) ?_ ?_ ?_)
    · rw [pow_one]; omega
    · omega
    · rw [h3]; omega
    · rw [h2, h4]
    · omega

theorem path_of_affine : ∀ (w : List ℕ) (n M : ℕ), (∀ a ∈ w, 1 ≤ a) → M % 2 = 1 →
    2 ^ w.sum * M = 3 ^ w.length * n + cs w → Path n w M
  | [], n, M, _, _, h => by
    simp [cs_nil] at h
    subst h
    exact Path.nil M
  | a :: w, n, M, hw, hM, h => by
    rw [List.sum_cons, List.length_cons, cs_cons] at h
    have key : (3 * n + 1) * 3 ^ w.length + 2 ^ a * cs w = 2 ^ a * (2 ^ w.sum * M) :=
      calc (3 * n + 1) * 3 ^ w.length + 2 ^ a * cs w
          = 3 ^ (w.length + 1) * n + (3 ^ w.length + 2 ^ a * cs w) := by ring
        _ = 2 ^ (a + w.sum) * M := h.symm
        _ = 2 ^ a * (2 ^ w.sum * M) := by ring
    have hdvd : 2 ^ a ∣ (3 * n + 1) * 3 ^ w.length :=
      (Nat.dvd_add_left (dvd_mul_right _ _)).mp (by rw [key]; exact dvd_mul_right _ _)
    have hdvd' : 2 ^ a ∣ 3 * n + 1 :=
      Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow a w.length (by norm_num : Nat.Coprime 2 3)) hdvd
    obtain ⟨n', hn'⟩ := hdvd'
    have e : 2 ^ a * (3 ^ w.length * n' + cs w) = 2 ^ a * (2 ^ w.sum * M) := by
      rw [← key, hn']; ring
    have h2 : 2 ^ w.sum * M = 3 ^ w.length * n' + cs w :=
      (Nat.eq_of_mul_eq_mul_left (by positivity) e).symm
    have hp := path_of_affine w n' M (fun b hb => hw b (List.mem_cons_of_mem _ hb)) hM h2
    have hodd : n' % 2 = 1 := by
      cases w with
      | nil =>
        simp [cs_nil] at h2
        omega
      | cons b w' => exact odd_start hp (hw b (by simp))
    exact Path.cons hn' hodd hp

theorem A_eq (v : List ℕ) (x : ℚ) : A v x = (3 ^ v.length * x + (cs v : ℚ)) / 2 ^ v.sum := by
  unfold A cs
  push_cast
  try rfl

/-- **Second-ray descent.** Equal-cost words `u`, `w` (`|w| = |u| + g`) with a common value at `-1`:
if an odd `Z` starts with exponents `1^k ++ u`, `k ≥ g`, then `Y = (Z+1)/2^g - 1` is a smaller odd
start with exponents `1^(k-g) ++ w` that reaches the same point at the same step. -/
theorem second_ray_descent (u w : List ℕ) (g k Z : ℕ)
    (hu : ∀ a ∈ u, 1 ≤ a) (hw : ∀ a ∈ w, 1 ≤ a) (hsum : u.sum = w.sum)
    (hlen : w.length = u.length + g) (hg : 1 ≤ g) (hA : A u (-1) = A w (-1))
    (hZ : Z % 2 = 1) (hk : g ≤ k)
    (hexp : exps Z (k + u.length) = List.replicate k 1 ++ u) :
    let Y := (Z + 1) / 2 ^ g - 1
    Y % 2 = 1 ∧ 0 < Y ∧ Y < Z ∧
      exps Y (k + u.length) = List.replicate (k - g) 1 ++ w ∧
      T^[k + u.length] Y = T^[k + u.length] Z := by
  intro Y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hlen' : (List.replicate (g + j) 1 ++ u).length = g + j + u.length := by simp
  have hP := ofExps (List.replicate (g + j) 1 ++ u) Z (by rw [hlen']; exact hexp)
  rw [hlen'] at hP
  generalize hMdef : T^[g + j + u.length] Z = M at hP
  obtain ⟨X, hX1, hX2⟩ := path_append_split hP
  have hM : M % 2 = 1 := odd_end hP hZ
  have hX : X % 2 = 1 := odd_end hX1 hZ
  have h3 := ones_destruct (g + j) hX1
  have hdvd : 2 ^ (g + j) ∣ Z + 1 :=
    Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow (g + j) (g + j) (by norm_num : Nat.Coprime 2 3))
      (by rw [h3]; exact dvd_mul_right _ _)
  obtain ⟨m, hm⟩ := hdvd
  have hXm : X + 1 = 3 ^ (g + j) * m := by
    have e : 2 ^ (g + j) * (X + 1) = 2 ^ (g + j) * (3 ^ (g + j) * m) := by
      rw [← h3, hm]; ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) e
  have hmeven : m % 2 = 0 := by
    have he : Even (3 ^ (g + j) * m) := by
      rw [← hXm]; exact Nat.even_iff.mpr (by omega)
    rcases Nat.even_mul.mp he with h | h
    · exact absurd h (Nat.not_even_iff_odd.mpr (Odd.pow (Nat.odd_iff.mpr rfl : Odd 3)))
    · exact Nat.even_iff.mp h
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hY1 : (Z + 1) / 2 ^ g = 2 ^ j * m := by
    rw [hm, pow_add, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  have h2jm : 0 < 2 ^ j * m := by positivity
  have hYv : Y + 1 = 2 ^ j * m := by
    show (Z + 1) / 2 ^ g - 1 + 1 = _
    rw [hY1]; omega
  obtain ⟨X', hX'⟩ : ∃ X', X' + 1 = 3 ^ j * m :=
    ⟨3 ^ j * m - 1, by have : 0 < 3 ^ j * m := by positivity
                       omega⟩
  have hYpath := ones_build j hYv hX' hmeven
  have hAff := affine hX2
  have hc : cs u + 3 ^ (u.length + g) = cs w + 3 ^ u.length := by
    rw [A_eq, A_eq, ← hsum, hlen, div_left_inj₀ (by positivity)] at hA
    have : ((cs u + 3 ^ (u.length + g) : ℕ) : ℚ) = ((cs w + 3 ^ u.length : ℕ) : ℚ) := by
      push_cast; linarith
    exact_mod_cast this
  have hAffw : 2 ^ w.sum * M = 3 ^ w.length * X' + cs w := by
    rw [← hsum, hlen]
    have e1 : (2 : ℤ) ^ u.sum * M = 3 ^ u.length * X + cs u := by exact_mod_cast hAff
    have eX : (X : ℤ) + 1 = 3 ^ (g + j) * m := by exact_mod_cast hXm
    have eX' : (X' : ℤ) + 1 = 3 ^ j * m := by exact_mod_cast hX'
    have ec : (cs u : ℤ) + 3 ^ (u.length + g) = cs w + 3 ^ u.length := by exact_mod_cast hc
    have : ((2 ^ u.sum * M : ℕ) : ℤ) = ((3 ^ (u.length + g) * X' + cs w : ℕ) : ℤ) := by
      push_cast
      linear_combination e1 + 3 ^ u.length * eX - 3 ^ (u.length + g) * eX' + ec
    exact_mod_cast this
  have hPw := path_of_affine w X' M hw hM hAffw
  have hPY := path_append hYpath hPw
  have hl : (List.replicate j 1 ++ w).length = g + j + u.length := by
    simp [hlen]; omega
  have hYe := hPY.toExps
  rw [hl] at hYe
  have hYodd : Y % 2 = 1 := by
    have he : Even (2 ^ j * m) := Nat.even_mul.mpr (Or.inr (Nat.even_iff.mpr hmeven))
    have := Nat.even_iff.mp he
    omega
  have hZY : Z + 1 = 2 ^ g * (Y + 1) := by rw [hm, hYv, pow_add, mul_assoc]
  have hg2 : 2 ≤ 2 ^ g := Nat.one_lt_two_pow (by omega)
  refine ⟨hYodd, by omega, by nlinarith, ?_, ?_⟩
  · rw [Nat.add_sub_cancel_left]; exact hYe.1
  · first | exact hYe.2 | (rw [hYe.2, hMdef])

/-! ## Test instance: `Z = 19`, `Y = 9`, `u = [3]`, `w = [2, 1]`, `k = g = 1`; both reach `11`. -/

theorem test_path19 : Path 19 [1, 3] 11 :=
  Path.cons (n' := 29) (by norm_num) (by norm_num)
    (Path.cons (n' := 11) (by norm_num) (by norm_num) (Path.nil 11))

theorem test_path9 : Path 9 [2, 1] 11 :=
  Path.cons (n' := 7) (by norm_num) (by norm_num)
    (Path.cons (n' := 11) (by norm_num) (by norm_num) (Path.nil 11))

theorem test_exps : exps 19 2 = [1, 3] ∧ exps 9 2 = [2, 1] ∧ T^[2] 19 = 11 ∧ T^[2] 9 = 11 :=
  ⟨test_path19.toExps.1, test_path9.toExps.1, test_path19.toExps.2, test_path9.toExps.2⟩

theorem test_A : A [3] (-1) = A [2, 1] (-1) := by
  simp [A, Finset.sum_range_succ]
  norm_num

/-- The main theorem recovers `exps 9 2 = [2, 1]` and `T^[2] 9 = T^[2] 19` from `Z = 19`. -/
theorem test_instance : exps 9 2 = [2, 1] ∧ T^[2] 9 = T^[2] 19 := by
  have h := second_ray_descent [3] [2, 1] 1 1 19 (by simp) (by simp) rfl rfl le_rfl test_A rfl
    le_rfl test_exps.1
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

end SecondRayDescent
