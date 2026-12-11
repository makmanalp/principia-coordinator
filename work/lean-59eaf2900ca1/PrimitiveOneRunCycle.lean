import Mathlib

/-!
# Primitive one-run rational cycles of the 3x+d shortcut map

Task by @tomaszsternal (hand proof in n-8e5cf37a97). For `A > L > 0` with
`δ = 2^A - 3^L > 0`, `C = 3^L - 2^L`, `g = gcd(C, δ)`, `d = δ/g`, `m = C/g`:
`gcd(m,d) = 1`, `g ∣ 2^(A-L) - 1`, the first `L` steps of `T_d` from `m` are odd and
land at `2^(A-L) m`, the next `A-L` steps are even and return to `m`, and `m` is the
minimum of the orbit. Separately: for odd `d` with `3 ∣ d` no positive `n` coprime to `d`
lies on a cycle, and for odd `d` coprime to `3`, `gcd(T_d n, d) = gcd(n, d)`.
-/

namespace PrimitiveOneRunCycle

/-- The 3x+d shortcut map: `n/2` for even `n`, `(3n+d)/2` for odd `n`. -/
def T (d n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + d) / 2

def delta (A L : ℕ) : ℕ := 2 ^ A - 3 ^ L
def C (L : ℕ) : ℕ := 3 ^ L - 2 ^ L
def g (A L : ℕ) : ℕ := Nat.gcd (C L) (delta A L)
def den (A L : ℕ) : ℕ := delta A L / g A L
def start (A L : ℕ) : ℕ := C L / g A L

theorem T_double (d y : ℕ) : T d (2 * y) = y := by
  unfold T; rw [if_pos (by omega)]; omega

theorem T_odd_step (d x K : ℕ) (hd : d % 2 = 1) (h : x + d = 2 * K) :
    T d x + d = 3 * K ∧ x % 2 = 1 := by
  unfold T; split_ifs with hx <;> constructor <;> omega

theorem even_phase (d x : ℕ) : ∀ j, (T d)^[j] (2 ^ j * x) = x := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, T_double, ih]

theorem shifted (d x j k : ℕ) : (T d)^[j] (2 ^ (j + k) * x) = 2 ^ k * x := by
  rw [pow_add, mul_assoc]; exact even_phase d _ j

theorem odd_phase (d u L m : ℕ) (hd : d % 2 = 1) (hm : m + d = 2 ^ L * u) :
    ∀ i, i ≤ L → (T d)^[i] m + d = 3 ^ i * 2 ^ (L - i) * u := by
  intro i
  induction i with
  | zero => intro _; simpa using hm
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have hpow : 2 ^ (L - i) = 2 * 2 ^ (L - (i + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow] at h1
    have h2 := (T_odd_step d _ (3 ^ i * 2 ^ (L - (i + 1)) * u) hd (by rw [h1]; ring)).1
    rw [Function.iterate_succ_apply', h2]; ring

theorem odd_phase_odd (d u L m : ℕ) (hd : d % 2 = 1) (hm : m + d = 2 ^ L * u) :
    ∀ i, i < L → (T d)^[i] m % 2 = 1 := by
  intro i hi
  have h1 := odd_phase d u L m hd hm i hi.le
  have hpow : 2 ^ (L - i) = 2 * 2 ^ (L - (i + 1)) := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow] at h1
  exact (T_odd_step d _ (3 ^ i * 2 ^ (L - (i + 1)) * u) hd (by rw [h1]; ring)).2

theorem aux_sum (Q R E : ℕ) (h1 : Q ≤ R) (h2 : R < E) : (R - Q) + (E - R) = E - Q := by
  omega

theorem aux_close (P Q R : ℕ) (h1 : 1 ≤ P) (h2 : Q ≤ R) (h3 : R ≤ Q * P) :
    R * (P - 1) = P * (R - Q) + (Q * P - R) := by
  zify [h1, h2, h3]; ring

theorem aux_odd_sub (E F : ℕ) (h1 : E % 2 = 0) (h2 : F % 2 = 1) (h3 : F < E) :
    (E - F) % 2 = 1 := by omega

/-- The primitive one-run cycle of `T_d` through `m = C/g`, `d = δ/g`. -/
theorem primitive_cycle (A L : ℕ) (hL : 0 < L) (hLA : L < A) (hδ : 3 ^ L < 2 ^ A) :
    Nat.Coprime (start A L) (den A L) ∧
    g A L ∣ 2 ^ (A - L) - 1 ∧
    0 < start A L ∧ den A L % 2 = 1 ∧
    (∀ i, i < L → (T (den A L))^[i] (start A L) % 2 = 1) ∧
    (T (den A L))^[L] (start A L) = 2 ^ (A - L) * start A L ∧
    (∀ j, j < A - L → (T (den A L))^[L + j] (start A L) % 2 = 0) ∧
    (T (den A L))^[A - L] (2 ^ (A - L) * start A L) = start A L ∧
    (T (den A L))^[A] (start A L) = start A L ∧
    (∀ k, start A L ≤ (T (den A L))^[k] (start A L)) := by
  have hQR : 2 ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by norm_num) L
  have hQR' : 2 ^ L < 3 ^ L := Nat.pow_lt_pow_left (by norm_num) hL.ne'
  have hsplit : 2 ^ A = 2 ^ L * 2 ^ (A - L) := by
    rw [← pow_add]; congr 1; omega
  have hP1 : 1 ≤ 2 ^ (A - L) := Nat.one_le_two_pow
  have hEven : 2 ^ A % 2 = 0 := by
    have : 2 ^ A = 2 * 2 ^ (A - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; exact Nat.mul_mod_right 2 _
  have hOdd3 : 3 ^ L % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have hδdef : delta A L = 2 ^ A - 3 ^ L := rfl
  have hCdef : C L = 3 ^ L - 2 ^ L := rfl
  have hδpos : 0 < delta A L := by rw [hδdef]; omega
  have hδodd : delta A L % 2 = 1 := by rw [hδdef]; exact aux_odd_sub _ _ hEven hOdd3 hδ
  have hgpos : 0 < g A L := Nat.gcd_pos_of_pos_right _ hδpos
  have hgC : g A L ∣ C L := Nat.gcd_dvd_left _ _
  have hgδ : g A L ∣ delta A L := Nat.gcd_dvd_right _ _
  have hgm : g A L * start A L = C L := Nat.mul_div_cancel' hgC
  have hgd : g A L * den A L = delta A L := Nat.mul_div_cancel' hgδ
  have hgodd : Odd (g A L) ∧ Odd (den A L) := by
    rw [← Nat.odd_mul, hgd, Nat.odd_iff]; exact hδodd
  have hdodd : den A L % 2 = 1 := Nat.odd_iff.mp hgodd.2
  have hsum : C L + delta A L = 2 ^ L * (2 ^ (A - L) - 1) := by
    rw [hCdef, hδdef, aux_sum _ _ _ hQR hδ, Nat.mul_sub_one, ← hsplit]
  have hcop2 : Nat.Coprime (g A L) (2 ^ L) := by
    apply Nat.Coprime.pow_right
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      (Nat.two_dvd_ne_zero.2 (Nat.odd_iff.mp hgodd.1)))
  have hgdiv : g A L ∣ 2 ^ (A - L) - 1 := by
    have : g A L ∣ 2 ^ L * (2 ^ (A - L) - 1) := hsum ▸ dvd_add hgC hgδ
    exact hcop2.dvd_of_dvd_mul_left this
  have hgdiv' := hgdiv
  obtain ⟨u, hu⟩ := hgdiv'
  have hmd : start A L + den A L = 2 ^ L * u := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    rw [mul_add, hgm, hgd, hsum, hu]; ring
  have hmpos : 0 < start A L := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero, hCdef] at hgm
    omega
  have hclose : 3 ^ L * u = 2 ^ (A - L) * start A L + den A L := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    calc g A L * (3 ^ L * u) = 3 ^ L * (g A L * u) := by ring
      _ = 3 ^ L * (2 ^ (A - L) - 1) := by rw [hu]
      _ = 2 ^ (A - L) * (3 ^ L - 2 ^ L) + (2 ^ L * 2 ^ (A - L) - 3 ^ L) :=
          aux_close _ _ _ hP1 hQR (by rw [← hsplit]; exact hδ.le)
      _ = 2 ^ (A - L) * C L + delta A L := by rw [hCdef, hδdef, hsplit]
      _ = g A L * (2 ^ (A - L) * start A L + den A L) := by rw [← hgm, ← hgd]; ring
  have hodd := odd_phase (den A L) u L (start A L) hdodd hmd
  have hL_iter : (T (den A L))^[L] (start A L) = 2 ^ (A - L) * start A L := by
    have := hodd L le_rfl
    rw [Nat.sub_self, pow_zero, mul_one, hclose] at this
    omega
  have hback : (T (den A L))^[A - L] (2 ^ (A - L) * start A L) = start A L :=
    even_phase _ _ _
  have hA : (T (den A L))^[A] (start A L) = start A L := by
    have := Function.iterate_add_apply (T (den A L)) (A - L) L (start A L)
    rw [Nat.sub_add_cancel hLA.le] at this
    rw [this, hL_iter, hback]
  have hmid : ∀ j, j ≤ A - L →
      (T (den A L))^[L + j] (start A L) = 2 ^ (A - L - j) * start A L := by
    intro j hj
    rw [add_comm L j, Function.iterate_add_apply, hL_iter]
    have : 2 ^ (A - L) = 2 ^ (j + (A - L - j)) := by congr 1; omega
    rw [this]; exact shifted _ _ _ _
  have hevens : ∀ j, j < A - L → (T (den A L))^[L + j] (start A L) % 2 = 0 := by
    intro j hj
    rw [hmid j hj.le]
    have : 2 ^ (A - L - j) = 2 * 2 ^ (A - L - j - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this, mul_assoc]; exact Nat.mul_mod_right 2 _
  have hmin : ∀ k, start A L ≤ (T (den A L))^[k] (start A L) := by
    intro k
    have hper : Function.IsPeriodicPt (T (den A L)) A (start A L) := hA
    rw [← hper.iterate_mod_apply k]
    by_cases h : k % A ≤ L
    · have e := hodd (k % A) h
      have hb : 2 ^ L ≤ 3 ^ (k % A) * 2 ^ (L - k % A) := by
        calc 2 ^ L = 2 ^ (k % A) * 2 ^ (L - k % A) := by rw [← pow_add]; congr 1; omega
          _ ≤ 3 ^ (k % A) * 2 ^ (L - k % A) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
      have hb2 : 2 ^ L * u ≤ 3 ^ (k % A) * 2 ^ (L - k % A) * u := Nat.mul_le_mul_right _ hb
      omega
    · obtain ⟨j, hj⟩ : ∃ j, k % A = L + j := ⟨k % A - L, by omega⟩
      have hr : k % A < A := Nat.mod_lt _ (by omega)
      rw [hj, hmid j (by omega)]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  exact ⟨Nat.coprime_div_gcd_div_gcd hgpos, hgdiv, hmpos, hdodd,
    odd_phase_odd _ _ _ _ hdodd hmd, hL_iter, hevens, hback, hA, hmin⟩

theorem three_dvd_T_of_odd (d x : ℕ) (hd : d % 2 = 1) (h3 : d % 3 = 0) (hx : x % 2 = 1) :
    T d x % 3 = 0 := by
  unfold T; rw [if_neg (by omega)]; omega

theorem three_dvd_T_of_three_dvd (d x : ℕ) (hd : d % 2 = 1) (h3 : d % 3 = 0)
    (hx : x % 3 = 0) : T d x % 3 = 0 := by
  unfold T; split_ifs <;> omega

/-- If `3 ∣ d` (d odd), no positive `n` coprime to `d` lies on a cycle of `T_d`
(a positive cycle needs an odd step, after which every value is a multiple of 3). -/
theorem no_coprime_cycle (d n p : ℕ) (hd : Odd d) (h3 : 3 ∣ d) (hn : 0 < n)
    (hc : Nat.Coprime n d) (hp : 0 < p) : (T d)^[p] n ≠ n := by
  have hd' : d % 2 = 1 := Nat.odd_iff.mp hd
  obtain ⟨e, he⟩ := h3
  have h3' : d % 3 = 0 := by omega
  have key : ∀ k, (T d)^[k] n % 3 = 0 ∨ (T d)^[k] n * 2 ^ k = n := by
    intro k
    induction k with
    | zero => right; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · left; exact three_dvd_T_of_three_dvd d _ hd' h3' h
      · by_cases hx : (T d)^[k] n % 2 = 1
        · left; exact three_dvd_T_of_odd d _ hd' h3' hx
        · right
          obtain ⟨y, hy⟩ : ∃ y, (T d)^[k] n = 2 * y := ⟨(T d)^[k] n / 2, by omega⟩
          rw [hy, T_double, pow_succ]
          rw [hy] at h
          rw [← h]; ring
  intro hcyc
  rcases key p with h | h
  · rw [hcyc] at h
    have h33 : 3 ∣ Nat.gcd n d := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) ⟨e, he⟩
    rw [Nat.Coprime.gcd_eq_one hc] at h33
    exact absurd h33 (by norm_num)
  · rw [hcyc] at h
    have : 2 ≤ 2 ^ p := Nat.le_self_pow hp.ne' 2
    nlinarith

/-- For odd `d` coprime to 3, `gcd(T_d n, d) = gcd(n, d)`. -/
theorem gcd_T (d n : ℕ) (hd : Odd d) (h3 : Nat.Coprime 3 d) :
    Nat.gcd (T d n) d = Nat.gcd n d := by
  have h2 : Nat.Coprime 2 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
    (Nat.two_dvd_ne_zero.2 (Nat.odd_iff.mp hd))
  have hd' : d % 2 = 1 := Nat.odd_iff.mp hd
  by_cases hn : n % 2 = 0
  · obtain ⟨y, rfl⟩ : ∃ y, n = 2 * y := ⟨n / 2, by omega⟩
    rw [T_double, Nat.Coprime.gcd_mul_left_cancel y h2]
  · obtain ⟨t, ht⟩ : ∃ t, 3 * n + d = 2 * t := ⟨(3 * n + d) / 2, by omega⟩
    have hT : T d n = t := by unfold T; rw [if_neg hn]; omega
    rw [hT, ← Nat.Coprime.gcd_mul_left_cancel t h2, ← ht, Nat.gcd_add_self_left,
      Nat.Coprime.gcd_mul_left_cancel n h3]

end PrimitiveOneRunCycle
