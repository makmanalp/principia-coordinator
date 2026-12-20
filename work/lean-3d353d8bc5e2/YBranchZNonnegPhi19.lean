import Mathlib

/-!
# Y-branch `Z ≥ 0` on the `Φ = 19` superset

Formalizes the theorem of note n-6d6c7fc0d4 (Pandoro219, part think-ffdc7cf19e65), built on
@jackrichardson's invariant `Φ = 2p + 3q + w = 19` (n-62aa6338c8 §1, n-dbdda79a6a).

Let `T x = if Odd x.num then (3x+1)/2 else x/2` on `ℚ`. For `a ≥ 1`, `b = 2^p 3^q` and
`x = a - 2b/27`, if the `T`-orbit of `x` first hits `-5` after `n` steps with weight
`w = #odd - 2 #even` and `2p + 3q + w = 19`, then `13 b ≤ 192 a`.

Proof (a reorganized form of the paper proof): the potential `G = x² 2^w` is at most `25` on
integer points of the `-5` basin (and such points are `≤ -5`). A point with denominator `3^d`
descends through `d` odd steps to an integer `t`; the bound becomes an integer inequality in
`T = -t` and the dyadic factors `J_i = 2^{k_i}`. It holds for all `T ≥ 24` (`d = 3`), `T ≥ 13`
(`d = 2`), `T ≥ 5` (`d = 1`). The finitely many small `t` are: outside the basin (a `T`-closed
list avoiding `-5`), `≡ 2 mod 3` (impossible), odd weight (parity), or have exact weight; the
exact ones (`t = -5, -9, -18, -20`) close by direct arithmetic or by integrality of `a`
(mod 9 / mod 27).
-/

namespace YBranchZNonnegPhi19

/-- The shortcut map on `ℚ`. -/
def T (x : ℚ) : ℚ := if Odd x.num then (3 * x + 1) / 2 else x / 2

/-- Weight of the first `n` steps: `+1` per odd step, `-2` per even step. -/
def w (x : ℚ) (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.range n, (if Odd (T^[m] x).num then (1 : ℤ) else -2)

/-- `y` first hits `-5` after exactly `n` steps, with weight `v`. -/
def Reach (y : ℚ) (n : ℕ) (v : ℤ) : Prop :=
  T^[n] y = -5 ∧ (∀ m < n, T^[m] y ≠ -5) ∧ w y n = v

lemma w_succ (y : ℚ) (n : ℕ) :
    w y (n + 1) = (if Odd y.num then (1 : ℤ) else -2) + w (T y) n := by
  unfold w
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  exact add_comm _ _

lemma reach_succ {y : ℚ} {n : ℕ} {v : ℤ} (h : Reach y (n + 1) v) :
    y ≠ -5 ∧ Reach (T y) n (v - (if Odd y.num then (1 : ℤ) else -2)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2 0 (Nat.succ_pos n), ?_, ?_, ?_⟩
  · rwa [Function.iterate_succ_apply] at h1
  · intro m hm
    have := h2 (m + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this
  · rw [w_succ] at h3
    rw [← h3]
    ring

lemma reach_zero {y : ℚ} {v : ℤ} (h : Reach y 0 v) : y = -5 ∧ v = 0 := by
  refine ⟨h.1, ?_⟩
  have := h.2.2
  simp [w] at this
  omega

lemma reach_five {n : ℕ} {v : ℤ} (h : Reach (-5) n v) : v = 0 := by
  cases n with
  | zero => exact (reach_zero h).2
  | succ n => exact absurd rfl (reach_succ h).1

/-! ### Integer points -/

/-- The map on integers. -/
def Ti (t : ℤ) : ℤ := if t % 2 = 0 then t / 2 else (3 * t + 1) / 2

/-- The step weight on integers. -/
def si (t : ℤ) : ℤ := if t % 2 = 0 then -2 else 1

lemma T_int (t : ℤ) :
    T (t : ℚ) = ((Ti t : ℤ) : ℚ) ∧ (if Odd ((t : ℚ)).num then (1 : ℤ) else -2) = si t := by
  have hn : ((t : ℚ)).num = t := by
    first
    | exact Rat.num_intCast t
    | simp
  unfold T Ti si
  rw [hn]
  by_cases h : t % 2 = 0
  · have ho : ¬ Odd t := by rw [Int.odd_iff]; omega
    simp only [if_pos h, if_neg ho]
    refine ⟨?_, by first | rfl | trivial⟩
    have e : ((t / 2 : ℤ) : ℚ) * 2 = t := by exact_mod_cast (by omega : t / 2 * 2 = t)
    rw [div_eq_iff two_ne_zero]
    linarith
  · have ho : Odd t := by rw [Int.odd_iff]; omega
    simp only [if_neg h, if_pos ho]
    refine ⟨?_, by first | rfl | trivial⟩
    have e : (((3 * t + 1) / 2 : ℤ) : ℚ) * 2 = 3 * t + 1 := by
      exact_mod_cast (by omega : (3 * t + 1) / 2 * 2 = 3 * t + 1)
    rw [div_eq_iff two_ne_zero]
    linarith

lemma reach_succ_int {t : ℤ} {n : ℕ} {v : ℤ} (h : Reach (t : ℚ) (n + 1) v) :
    t ≠ -5 ∧ Reach ((Ti t : ℤ) : ℚ) n (v - si t) := by
  obtain ⟨h1, h2⟩ := reach_succ h
  obtain ⟨e1, e2⟩ := T_int t
  rw [e1, e2] at h2
  exact ⟨fun e => h1 (by rw [e]; norm_num), h2⟩

/-- Level 0: integer points of the basin are `≤ -5` and carry `t² 2^v ≤ 25`. -/
lemma level0 : ∀ (n : ℕ) (t v : ℤ), Reach (t : ℚ) n v →
    t ≤ -5 ∧ (t : ℚ) ^ 2 * (2 : ℚ) ^ v ≤ 25 := by
  intro n
  induction n with
  | zero =>
    intro t v h
    obtain ⟨h1, h2⟩ := reach_zero h
    have ht : t = -5 := by exact_mod_cast h1
    subst ht; subst h2
    norm_num
  | succ n ih =>
    intro t v h
    obtain ⟨hne, hr⟩ := reach_succ_int h
    obtain ⟨h1, h2⟩ := ih _ _ hr
    have hX : (0 : ℚ) < 2 ^ v := by positivity
    by_cases hp : t % 2 = 0
    · have hu : Ti t = t / 2 := by simp [Ti, hp]
      have hs : si t = -2 := by simp [si, hp]
      rw [hs] at h2
      have ht2 : t = 2 * Ti t := by rw [hu]; omega
      refine ⟨by omega, ?_⟩
      have htq : (t : ℚ) = 2 * ((Ti t : ℤ) : ℚ) := by exact_mod_cast ht2
      have e : (2 : ℚ) ^ (v - -2) = 2 ^ v * 4 := by
        rw [sub_neg_eq_add, zpow_add₀ two_ne_zero]
        norm_num
      rw [e] at h2
      rw [htq]
      nlinarith
    · have hu : Ti t = (3 * t + 1) / 2 := by simp [Ti, hp]
      have hs : si t = 1 := by simp [si, hp]
      rw [hs] at h2
      have hu2 : 2 * Ti t = 3 * t + 1 := by rw [hu]; omega
      have ht7 : t ≤ -7 := by omega
      refine ⟨by omega, ?_⟩
      have hk : (2 : ℚ) * (t : ℚ) ^ 2 ≤ ((Ti t : ℤ) : ℚ) ^ 2 := by
        have e1 : ((Ti t : ℤ) : ℚ) = (3 * t + 1) / 2 := by
          have : (2 * (Ti t : ℚ)) = 3 * t + 1 := by exact_mod_cast hu2
          linarith
        have ht7q : (t : ℚ) ≤ -7 := by exact_mod_cast ht7
        rw [e1]
        nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ -7 - t) (by linarith : (0 : ℚ) ≤ -1 - t)]
      rw [zpow_sub_one₀ two_ne_zero] at h2
      nlinarith [mul_le_mul_of_nonneg_right hk hX.le]

/-! ### Exact weights and points outside the basin -/

/-- Weight to `-5` computed by following the integer orbit for at most `k` steps. -/
def wI : ℕ → ℤ → Option ℤ
  | 0, t => if t = -5 then some 0 else none
  | k + 1, t => if t = -5 then some 0 else (wI k (Ti t)).map (· + si t)

lemma wI_spec : ∀ (k : ℕ) (t u : ℤ) (n : ℕ) (v : ℤ),
    wI k t = some u → Reach (t : ℚ) n v → v = u := by
  intro k
  induction k with
  | zero =>
    intro t u n v h hr
    by_cases ht : t = -5
    · subst ht
      have hu : u = 0 := by simp [wI] at h; omega
      push_cast at hr
      have := reach_five hr
      omega
    · simp [wI, ht] at h
  | succ k ih =>
    intro t u n v h hr
    by_cases ht : t = -5
    · subst ht
      have hu : u = 0 := by simp [wI] at h; omega
      push_cast at hr
      have := reach_five hr
      omega
    · simp only [wI, if_neg ht] at h
      rcases hw : wI k (Ti t) with _ | a
      · rw [hw] at h
        simp at h
      · rw [hw] at h
        simp at h
        cases n with
        | zero =>
          exact absurd (by exact_mod_cast (reach_zero hr).1) ht
        | succ n =>
          have := ih (Ti t) a n _ hw (reach_succ_int hr).2
          omega

/-- A `Ti`-closed list of integers avoiding `-5` (the cycles `-1` and `-17` and their feeders). -/
def bad : List ℤ :=
  [-1, -2, -3, -4, -6, -8, -11, -16, -12, -15, -22, -17, -25, -37, -55, -82, -41, -61, -91,
    -136, -68, -34, -21, -31, -46, -23]

lemma bad_closed : ∀ t ∈ bad, Ti t ∈ bad := by decide +kernel

lemma five_not_bad : (-5 : ℤ) ∉ bad := by decide +kernel

lemma not_reach_bad : ∀ (n : ℕ) (t v : ℤ), t ∈ bad → ¬ Reach (t : ℚ) n v := by
  intro n
  induction n with
  | zero =>
    intro t v ht h
    have : t = -5 := by exact_mod_cast (reach_zero h).1
    subst this
    exact five_not_bad ht
  | succ n ih =>
    intro t v ht h
    exact ih _ _ (bad_closed t ht) (reach_succ_int h).2

/-! ### Descent through a denominator `3^(e+1)` -/

lemma num_div (N : ℤ) (e : ℕ) (h : ¬ (3 : ℤ) ∣ N) : ((N : ℚ) / 3 ^ e).num = N := by
  have h3 : Nat.Coprime N.natAbs 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro hd
    first
    | exact h (Int.natAbs_dvd_natAbs.mp hd)
    | exact h (Int.ofNat_dvd_left.mpr hd)
    | omega
  have key := Rat.num_div_eq_of_coprime (a := N) (b := 3 ^ e) (by positivity)
    (by rw [Int.natAbs_pow]; exact Nat.Coprime.pow_right e h3)
  push_cast at key
  exact key

lemma desc (e : ℕ) : ∀ (n : ℕ) (N v : ℤ), ¬ (3 : ℤ) ∣ N → Reach ((N : ℚ) / 3 ^ (e + 1)) n v →
    ∃ (j : ℕ) (M N' : ℤ) (n' : ℕ), N = 2 ^ j * M ∧ 2 * N' = M + 3 ^ e ∧
      Reach ((N' : ℚ) / 3 ^ e) n' (v + 2 * j - 1) := by
  intro n
  induction n with
  | zero =>
    intro N v h3 h
    have h1 := (reach_zero h).1
    rw [div_eq_iff (by positivity)] at h1
    have hN : N = -5 * 3 ^ (e + 1) := by exact_mod_cast h1
    exact (h3 ⟨-5 * 3 ^ e, by rw [hN]; ring⟩).elim
  | succ n ih =>
    intro N v h3 h
    obtain ⟨-, hr⟩ := reach_succ h
    by_cases ho : Odd N
    · simp only [num_div N (e + 1) h3, if_pos ho] at hr
      have hev : Even (N + 3 ^ e) := Odd.add_odd ho (Odd.pow (by decide))
      obtain ⟨N', hN'⟩ := hev
      refine ⟨0, N, N', n, by ring, by rw [hN']; ring, ?_⟩
      have hT : T ((N : ℚ) / 3 ^ (e + 1)) = (N' : ℚ) / 3 ^ e := by
        unfold T
        simp only [num_div N (e + 1) h3, if_pos ho]
        have hq : (N : ℚ) + 3 ^ e = N' + N' := by exact_mod_cast hN'
        have hN'q : (N' : ℚ) = ((N : ℚ) + 3 ^ e) / 2 := by linarith
        have hP : (3 : ℚ) ^ e ≠ 0 := by positivity
        rw [hN'q, pow_succ]
        field_simp
        try ring
      rw [hT] at hr
      convert hr using 1
      omega
    · simp only [num_div N (e + 1) h3, if_neg ho] at hr
      obtain ⟨K, hK⟩ := Int.not_odd_iff_even.mp ho
      have h3K : ¬ (3 : ℤ) ∣ K := fun hd => h3 (by rw [hK]; exact dvd_add hd hd)
      have hT : T ((N : ℚ) / 3 ^ (e + 1)) = (K : ℚ) / 3 ^ (e + 1) := by
        unfold T
        simp only [num_div N (e + 1) h3, if_neg ho]
        have : (N : ℚ) = K + K := by exact_mod_cast hK
        rw [this]
        ring
      rw [hT] at hr
      obtain ⟨j, M, N', n', h1, h2, h4⟩ := ih K _ h3K hr
      refine ⟨j + 1, M, N', n', by rw [hK, h1]; ring, h2, ?_⟩
      convert h4 using 1
      omega

/-! ### Arithmetic helpers -/

lemma sqrt_le (X Y : ℤ) (hY : 0 ≤ Y) (h : X ^ 2 ≤ Y ^ 2) : X ≤ Y := by
  by_contra hc
  have : Y < X := not_le.mp hc
  nlinarith

lemma convPow (t v : ℤ) (U P : ℕ) (hUP : (U : ℤ) = P + v)
    (h : (t : ℚ) ^ 2 * (2 : ℚ) ^ v ≤ 25) : t ^ 2 * 2 ^ U ≤ 25 * 2 ^ P := by
  have e : (2 : ℚ) ^ U = 2 ^ P * 2 ^ v := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero, hUP]
  have hP : (0 : ℚ) < 2 ^ P := by positivity
  have : ((t ^ 2 * 2 ^ U : ℤ) : ℚ) ≤ ((25 * 2 ^ P : ℤ) : ℚ) := by
    push_cast
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h hP.le]
  exact_mod_cast this

lemma one_le_two_pow (j : ℕ) : (1 : ℤ) ≤ 2 ^ j := by
  have : (0 : ℤ) < 2 ^ j := by positivity
  omega

lemma two_pow_cases (j : ℕ) : (2 : ℤ) ^ j = 1 ∨ 2 ≤ (2 : ℤ) ^ j := by
  rcases j with _ | j
  · left; simp
  · right
    rw [pow_succ]
    have := one_le_two_pow j
    linarith

lemma cop (d M : ℤ) (j : ℕ) (hd : IsCoprime d 2) (h : d ∣ 2 ^ j * M) : d ∣ M := by
  have hc : IsCoprime d (2 ^ j) := hd.pow_right
  first
  | exact hc.dvd_of_dvd_mul_left h
  | exact hc.dvd_of_dvd_mul_right (by rwa [mul_comm] at h)

lemma not_three_dvd_two_pow (j : ℕ) : ¬ (3 : ℤ) ∣ 2 ^ j := by
  intro h
  have := cop 3 1 j ⟨1, -1, by norm_num⟩ (by rw [mul_one]; exact h)
  omega

lemma p89 : ∀ r : ℕ, ((2 : ℤ) ^ r) ^ 3 ≤ ((3 : ℤ) ^ r) ^ 2
  | 0 => by norm_num
  | r + 1 => by
    have := p89 r
    have h1 : ((2 : ℤ) ^ (r + 1)) ^ 3 = ((2 : ℤ) ^ r) ^ 3 * 8 := by ring
    have h2 : ((3 : ℤ) ^ (r + 1)) ^ 2 = ((3 : ℤ) ^ r) ^ 2 * 9 := by ring
    rw [h1, h2]
    have : (0 : ℤ) ≤ ((2 : ℤ) ^ r) ^ 3 := by positivity
    nlinarith

lemma crude3 (T C J2 J3 E : ℤ) (hT : 24 ≤ T) (hJ2 : 1 ≤ J2) (hC : J2 ≤ C) (hJ3 : 1 ≤ J3)
    (hE : 0 ≤ E) (h : 65536 * T ^ 2 * (C * J3) ^ 2 ≤ 25 * E ^ 2) :
    64 * J3 * ((8 * T + 4) * C + 6 * J2 + 9) ≤ 11 * E := by
  have h1 : 256 * (T * (C * J3)) ≤ 5 * E := sqrt_le _ _ (by linarith) (by nlinarith [h])
  have h2 : 5 * ((8 * T + 4) * C + 6 * J2 + 9) ≤ 44 * (T * C) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ T - 24) (by linarith : (0 : ℤ) ≤ C)]
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℤ) ≤ J3)
  nlinarith [h1, h3]

lemma crude2 (T J1 J2 E : ℤ) (hT : 13 ≤ T) (hJ1 : 1 ≤ J1) (hJ2 : 1 ≤ J2) (hE : 0 ≤ E)
    (h : 16384 * T ^ 2 * (J1 * J2) ^ 2 ≤ 25 * E ^ 2) :
    64 * J2 * ((4 * T + 2) * J1 + 3) ≤ 11 * E := by
  have h1 : 128 * (T * (J1 * J2)) ≤ 5 * E := sqrt_le _ _ (by linarith) (by nlinarith [h])
  have h2 : 5 * ((4 * T + 2) * J1 + 3) ≤ 22 * (T * J1) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ T - 13) (by linarith : (0 : ℤ) ≤ J1)]
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℤ) ≤ J2)
  nlinarith [h1, h3]

lemma crude1 (T J E : ℤ) (hT : 5 ≤ T) (hJ : 1 ≤ J) (hE : 0 ≤ E)
    (h : 4096 * T ^ 2 * J ^ 2 ≤ 25 * E ^ 2) : 64 * J * (2 * T + 1) ≤ 11 * E := by
  have h1 : 64 * (T * J) ≤ 5 * E := sqrt_le _ _ (by linarith) (by nlinarith [h])
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ T - 5) (by linarith : (0 : ℤ) ≤ J)]

/-! ### The four levels -/

/-- Level `q ≥ 3`: the point is an integer. -/
lemma lev0 (a : ℤ) (p r n : ℕ) (v : ℤ) (hR : Reach ((a - 2 * 2 ^ p * 3 ^ r : ℤ) : ℚ) n v)
    (hphi : 2 * (p : ℤ) + 3 * ((r : ℤ) + 3) + v = 19) :
    13 * ((2 : ℤ) ^ p * 3 ^ (r + 3)) ≤ 192 * a := by
  obtain ⟨-, hG⟩ := level0 n _ v hR
  have hc := convPow _ v 10 (2 * p + 3 * r) (by push_cast; linarith) hG
  have e1 : (2 : ℤ) ^ (2 * p + 3 * r) = (2 ^ p) ^ 2 * (2 ^ r) ^ 3 := by ring
  rw [e1] at hc
  have h89 := p89 r
  have hE : (0 : ℤ) ≤ 2 ^ p := by positivity
  have hR3 : (0 : ℤ) ≤ 3 ^ r := by positivity
  have key : 64 * (-(a - 2 * 2 ^ p * 3 ^ r)) ≤ 11 * (2 ^ p * 3 ^ r) := by
    apply sqrt_le _ _ (by positivity)
    have h9 : (0 : ℤ) ≤ (2 ^ p) ^ 2 * (3 ^ r) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h89 (sq_nonneg ((2 : ℤ) ^ p))]
  have e3 : (3 : ℤ) ^ (r + 3) = 27 * 3 ^ r := by ring
  rw [e3]
  linarith [key]

/-- Level `q = 2`: denominator `3`. -/
lemma lev1 (a : ℤ) (p n : ℕ) (v : ℤ)
    (hR : Reach (((3 * a - 2 * 2 ^ p : ℤ) : ℚ) / 3 ^ (0 + 1)) n v)
    (hphi : 2 * (p : ℤ) + 6 + v = 19) : 13 * ((2 : ℤ) ^ p * 3 ^ 2) ≤ 192 * a := by
  have hE3 := not_three_dvd_two_pow p
  have hN3 : ¬ (3 : ℤ) ∣ 3 * a - 2 * 2 ^ p := by
    intro h; apply hE3; generalize (2 : ℤ) ^ p = E at h ⊢; omega
  obtain ⟨j, M, t, n0, hNM, h0, hR0⟩ := desc 0 n _ v hN3 hR
  rw [pow_zero, div_one] at hR0
  rw [pow_zero] at h0
  obtain ⟨ht5, hG⟩ := level0 n0 t _ hR0
  have hc := convPow t _ (12 + 2 * j) (2 * p) (by push_cast; omega) hG
  have e1 : (2 : ℤ) ^ (12 + 2 * j) = 4096 * (2 ^ j) ^ 2 := by ring
  have e2 : (2 : ℤ) ^ (2 * p) = (2 ^ p) ^ 2 := by ring
  rw [e1, e2] at hc
  obtain rfl : M = 2 * t - 1 := by omega
  have hJ := one_le_two_pow j
  have hE : (0 : ℤ) ≤ 2 ^ p := by positivity
  have key := crude1 (-t) (2 ^ j) (2 ^ p) (by omega) hJ hE (by linarith [hc])
  linarith [key, hNM]

/-- Level `q = 1`: denominator `9`. -/
lemma lev2 (a : ℤ) (p n : ℕ) (v : ℤ)
    (hR : Reach (((9 * a - 2 * 2 ^ p : ℤ) : ℚ) / 3 ^ (1 + 1)) n v)
    (hphi : 2 * (p : ℤ) + 3 + v = 19) : 13 * ((2 : ℤ) ^ p * 3 ^ 1) ≤ 192 * a := by
  have hE3 := not_three_dvd_two_pow p
  have hN3 : ¬ (3 : ℤ) ∣ 9 * a - 2 * 2 ^ p := by
    intro h; apply hE3; generalize (2 : ℤ) ^ p = E at h ⊢; omega
  obtain ⟨j2, M2, N1, n1, hNM2, h1, hR1⟩ := desc 1 n _ v hN3 hR
  have hM2 : ¬ (3 : ℤ) ∣ M2 := fun h => hN3 (by rw [hNM2]; exact dvd_mul_of_dvd_right h _)
  rw [pow_one] at h1
  have hN1 : ¬ (3 : ℤ) ∣ N1 := by intro h; apply hM2; omega
  obtain ⟨j1, M1, t, n0, hNM1, h0, hR0⟩ := desc 0 n1 N1 _ hN1 hR1
  have hM1 : ¬ (3 : ℤ) ∣ M1 := fun h => hN1 (by rw [hNM1]; exact dvd_mul_of_dvd_right h _)
  rw [pow_zero, div_one] at hR0
  rw [pow_zero] at h0
  obtain rfl : M1 = 2 * t - 1 := by omega
  obtain rfl : M2 = 2 * N1 - 3 := by omega
  subst hNM1
  generalize hv0 : v + 2 * (j2 : ℤ) - 1 + 2 * (j1 : ℤ) - 1 = v0 at hR0
  obtain ⟨ht5, hG0⟩ := level0 n0 t v0 hR0
  have hJ1 := one_le_two_pow j1
  have hJ2 := one_le_two_pow j2
  have hE : (0 : ℤ) ≤ 2 ^ p := by positivity
  have hC : (2 : ℤ) ^ j2 ≤ 2 ^ j1 * 2 ^ j2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ j1 - 1) (by linarith : (0 : ℤ) ≤ 2 ^ j2)]
  suffices hG : 64 * 2 ^ j2 * ((4 * (-t) + 2) * 2 ^ j1 + 3) ≤ 11 * (2 : ℤ) ^ p by
    linarith [hG, hNM2]
  by_cases ht : t ≤ -13
  · have hc := convPow t _ (14 + 2 * j1 + 2 * j2) (2 * p) (by push_cast; omega) hG0
    have e1 : (2 : ℤ) ^ (14 + 2 * j1 + 2 * j2) = 16384 * (2 ^ j1 * 2 ^ j2) ^ 2 := by ring
    have e2 : (2 : ℤ) ^ (2 * p) = (2 ^ p) ^ 2 := by ring
    rw [e1, e2] at hc
    linarith [crude2 (-t) (2 ^ j1) (2 ^ j2) (2 ^ p) (by omega) hJ1 hJ2 hE (by linarith [hc])]
  · have hlo : -12 ≤ t := by omega
    by_cases h5 : t = -5
    · subst h5
      have hw := wI_spec 40 (-5) 0 n0 v0 (by decide +kernel) hR0
      have hp : p = 7 + j1 + j2 := by omega
      exfalso
      rw [hp, pow_add, pow_add] at hNM2
      have hd : (9 : ℤ) ∣ 2 ^ j2 * (234 * 2 ^ j1 - 3) := ⟨a, by linarith⟩
      have h9 := cop 9 _ j2 ⟨1, -4, by norm_num⟩ hd
      generalize (2 : ℤ) ^ j1 = J at h9
      omega
    by_cases h9 : t = -9
    · subst h9
      have hw := wI_spec 40 (-9) (-2) n0 v0 (by decide +kernel) hR0
      have hp : p = 8 + j1 + j2 := by omega
      rw [hp, pow_add, pow_add]
      linarith [hC]
    exfalso
    interval_cases t <;> first
      | omega
      | exact not_reach_bad _ _ _ (by decide +kernel) hR0

/-- Level `q = 0`: denominator `27`. -/
lemma lev3 (a : ℤ) (p n : ℕ) (v : ℤ)
    (hR : Reach (((27 * a - 2 * 2 ^ p : ℤ) : ℚ) / 3 ^ (2 + 1)) n v)
    (hphi : 2 * (p : ℤ) + v = 19) : 13 * ((2 : ℤ) ^ p * 3 ^ 0) ≤ 192 * a := by
  have hE3 := not_three_dvd_two_pow p
  have hN3 : ¬ (3 : ℤ) ∣ 27 * a - 2 * 2 ^ p := by
    intro h; apply hE3; generalize (2 : ℤ) ^ p = E at h ⊢; omega
  obtain ⟨j3, M3, N2, n2, hNM3, h2, hR2⟩ := desc 2 n _ v hN3 hR
  have hM3 : ¬ (3 : ℤ) ∣ M3 := fun h => hN3 (by rw [hNM3]; exact dvd_mul_of_dvd_right h _)
  norm_num at h2
  have hN2 : ¬ (3 : ℤ) ∣ N2 := by intro h; apply hM3; omega
  obtain ⟨j2, M2, N1, n1, hNM2, h1, hR1⟩ := desc 1 n2 N2 _ hN2 hR2
  have hM2 : ¬ (3 : ℤ) ∣ M2 := fun h => hN2 (by rw [hNM2]; exact dvd_mul_of_dvd_right h _)
  rw [pow_one] at h1
  have hN1 : ¬ (3 : ℤ) ∣ N1 := by intro h; apply hM2; omega
  obtain ⟨j1, M1, t, n0, hNM1, h0, hR0⟩ := desc 0 n1 N1 _ hN1 hR1
  have hM1 : ¬ (3 : ℤ) ∣ M1 := fun h => hN1 (by rw [hNM1]; exact dvd_mul_of_dvd_right h _)
  rw [pow_zero, div_one] at hR0
  rw [pow_zero] at h0
  obtain rfl : M1 = 2 * t - 1 := by omega
  obtain rfl : M2 = 2 * N1 - 3 := by omega
  obtain rfl : M3 = 2 * N2 - 9 := by omega
  subst hNM1
  subst hNM2
  generalize hv0 : v + 2 * (j3 : ℤ) - 1 + 2 * (j2 : ℤ) - 1 + 2 * (j1 : ℤ) - 1 = v0 at hR0
  obtain ⟨ht5, hG0⟩ := level0 n0 t v0 hR0
  have hJ1 := one_le_two_pow j1
  have hJ2 := one_le_two_pow j2
  have hJ3 := one_le_two_pow j3
  have hE : (0 : ℤ) ≤ 2 ^ p := by positivity
  have hC : (2 : ℤ) ^ j2 ≤ 2 ^ j1 * 2 ^ j2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ j1 - 1) (by linarith : (0 : ℤ) ≤ 2 ^ j2)]
  suffices hG : 64 * 2 ^ j3 * ((8 * (-t) + 4) * (2 ^ j1 * 2 ^ j2) + 6 * 2 ^ j2 + 9)
      ≤ 11 * (2 : ℤ) ^ p by
    linarith [hG, hNM3]
  by_cases ht : t ≤ -24
  · have hc := convPow t _ (16 + 2 * j1 + 2 * j2 + 2 * j3) (2 * p) (by push_cast; omega) hG0
    have e1 : (2 : ℤ) ^ (16 + 2 * j1 + 2 * j2 + 2 * j3)
        = 65536 * (2 ^ j1 * 2 ^ j2 * 2 ^ j3) ^ 2 := by ring
    have e2 : (2 : ℤ) ^ (2 * p) = (2 ^ p) ^ 2 := by ring
    rw [e1, e2] at hc
    linarith [crude3 (-t) (2 ^ j1 * 2 ^ j2) (2 ^ j2) (2 ^ j3) (2 ^ p) (by omega) hJ2 hC hJ3 hE
      (by linarith [hc])]
  · have hlo : -23 ≤ t := by omega
    by_cases h5 : t = -5
    · subst h5
      have hw := wI_spec 40 (-5) 0 n0 v0 (by decide +kernel) hR0
      have hp : p = 8 + j1 + j2 + j3 := by omega
      exfalso
      rw [hp, pow_add, pow_add, pow_add] at hNM3
      have hd : (27 : ℤ) ∣ 2 ^ j3 * (468 * (2 ^ j1 * 2 ^ j2) - 6 * 2 ^ j2 - 9) :=
        ⟨a, by linarith⟩
      have h27 := cop 27 _ j3 ⟨1, -13, by norm_num⟩ hd
      have h3J2 := not_three_dvd_two_pow j2
      generalize (2 : ℤ) ^ j1 * 2 ^ j2 = C at h27
      generalize (2 : ℤ) ^ j2 = J at h27 h3J2
      omega
    by_cases h14 : t = -14
    · subst h14
      have hw := wI_spec 40 (-14) (-3) n0 v0 (by decide +kernel) hR0
      exfalso
      omega
    by_cases h18 : t = -18
    · subst h18
      have hw := wI_spec 40 (-18) (-4) n0 v0 (by decide +kernel) hR0
      have hp : p = 10 + j1 + j2 + j3 := by omega
      rw [hp, pow_add, pow_add, pow_add]
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ j1 * 2 ^ j2 - 2 ^ j2)
          (by linarith : (0 : ℤ) ≤ 2 ^ j3),
        mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ j2 - 1) (by linarith : (0 : ℤ) ≤ 2 ^ j3)]
    by_cases h9 : t = -9
    · subst h9
      have hw := wI_spec 40 (-9) (-2) n0 v0 (by decide +kernel) hR0
      have hp : p = 9 + j1 + j2 + j3 := by omega
      rw [hp, pow_add, pow_add, pow_add] at hNM3 ⊢
      rcases two_pow_cases j1 with e1 | e1
      · rcases two_pow_cases j2 with e2 | e2
        · exfalso
          rw [e1, e2] at hNM3
          have hd : (27 : ℤ) ∣ 2 ^ j3 * 933 := ⟨a, by linarith⟩
          have h27 := cop 27 _ j3 ⟨1, -13, by norm_num⟩ hd
          omega
        · rw [e1]
          nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ j2 - 2)
            (by linarith : (0 : ℤ) ≤ 2 ^ j3)]
      · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ j1 - 2)
            (by positivity : (0 : ℤ) ≤ 2 ^ j2 * 2 ^ j3),
          mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ j2 - 1) (by linarith : (0 : ℤ) ≤ 2 ^ j3)]
    by_cases h20 : t = -20
    · subst h20
      have hw := wI_spec 40 (-20) (-4) n0 v0 (by decide +kernel) hR0
      have hp : p = 10 + j1 + j2 + j3 := by omega
      rw [hp, pow_add, pow_add, pow_add] at hNM3 ⊢
      rcases two_pow_cases j1 with e1 | e1
      · rcases two_pow_cases j2 with e2 | e2
        · exfalso
          rw [e1, e2] at hNM3
          have hd : (27 : ℤ) ∣ 2 ^ j3 * 1869 := ⟨a, by linarith⟩
          have h27 := cop 27 _ j3 ⟨1, -13, by norm_num⟩ hd
          omega
        · rw [e1]
          nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ j2 - 2)
            (by linarith : (0 : ℤ) ≤ 2 ^ j3)]
      · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ j1 - 2)
            (by positivity : (0 : ℤ) ≤ 2 ^ j2 * 2 ^ j3),
          mul_nonneg (by linarith : (0 : ℤ) ≤ 2 ^ j2 - 1) (by linarith : (0 : ℤ) ≤ 2 ^ j3)]
    exfalso
    interval_cases t <;> first
      | omega
      | exact not_reach_bad _ _ _ (by decide +kernel) hR0

/-! ### Main theorem -/

/-- **Y-branch `Z ≥ 0` on the `Φ = 19` superset** (n-6d6c7fc0d4). For `a ≥ 1`, `b = 2^p 3^q`,
`x = a - 2b/27`: if the `T`-orbit of `x` first hits `-5` at step `n` and
`2p + 3q + w(x,n) = 19`, then `13 b ≤ 192 a`. The invariant `Φ = 19` is @jackrichardson's. -/
theorem yBranch_Z_nonneg (a : ℤ) (p q n : ℕ) (ha : 1 ≤ a)
    (hn : T^[n] ((a : ℚ) - 2 * ((2 : ℚ) ^ p * 3 ^ q) / 27) = -5)
    (hfirst : ∀ m < n, T^[m] ((a : ℚ) - 2 * ((2 : ℚ) ^ p * 3 ^ q) / 27) ≠ -5)
    (hphi : 2 * (p : ℤ) + 3 * (q : ℤ) + w ((a : ℚ) - 2 * ((2 : ℚ) ^ p * 3 ^ q) / 27) n = 19) :
    13 * ((2 : ℤ) ^ p * 3 ^ q) ≤ 192 * a := by
  have hR : Reach ((a : ℚ) - 2 * ((2 : ℚ) ^ p * 3 ^ q) / 27) n
      (w ((a : ℚ) - 2 * ((2 : ℚ) ^ p * 3 ^ q) / 27) n) := ⟨hn, hfirst, rfl⟩
  generalize w ((a : ℚ) - 2 * ((2 : ℚ) ^ p * 3 ^ q) / 27) n = v at hR hphi
  rcases Nat.lt_or_ge q 3 with hq | hq
  · interval_cases q
    · have hx : (a : ℚ) - 2 * ((2 : ℚ) ^ p * 3 ^ 0) / 27
          = ((27 * a - 2 * 2 ^ p : ℤ) : ℚ) / 3 ^ (2 + 1) := by push_cast; ring
      rw [hx] at hR
      exact lev3 a p n v hR (by push_cast at hphi; linarith)
    · have hx : (a : ℚ) - 2 * ((2 : ℚ) ^ p * 3 ^ 1) / 27
          = ((9 * a - 2 * 2 ^ p : ℤ) : ℚ) / 3 ^ (1 + 1) := by push_cast; ring
      rw [hx] at hR
      exact lev2 a p n v hR (by push_cast at hphi; linarith)
    · have hx : (a : ℚ) - 2 * ((2 : ℚ) ^ p * 3 ^ 2) / 27
          = ((3 * a - 2 * 2 ^ p : ℤ) : ℚ) / 3 ^ (0 + 1) := by push_cast; ring
      rw [hx] at hR
      exact lev1 a p n v hR (by push_cast at hphi; linarith)
  · obtain ⟨r, rfl⟩ : ∃ r, q = r + 3 := ⟨q - 3, by omega⟩
    have hx : (a : ℚ) - 2 * ((2 : ℚ) ^ p * 3 ^ (r + 3)) / 27
        = ((a - 2 * 2 ^ p * 3 ^ r : ℤ) : ℚ) := by push_cast; ring
    rw [hx] at hR
    exact lev0 a p r n v hR (by push_cast at hphi; linarith)

end YBranchZNonnegPhi19
