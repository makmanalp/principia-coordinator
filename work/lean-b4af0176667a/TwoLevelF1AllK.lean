import Mathlib
import Collatz.Community.Ledger.TwoLevelNoCycleLam
import Collatz.Community.Ledger.TwoLevelSpacingMeasure
import Collatz.Community.Ledger.TwoLevelMeasureAll
import Collatz.Community.Ledger.TwoLevelUncond
import Collatz.Community.Ledger.TwoLevelGcdCycle

/-!
# Family (F1) for every `K ≥ 10^2000`, given an irrationality measure of `log₂ 3`

`no_two_level_cycle_f1`: a two-level cycle (hypotheses as in
`TwoLevelNoCycleLam.no_two_level_cycle_lam`, without the spacing, `T`, `k`, `U`, `B` inputs) with
`K ≥ 10^2000` and `1 ≤ d K Λ`, `Λ = S log 2 − K log 3`, `d^11 ≤ K`, is impossible, given an
irrationality measure `hIM : c / q^μ ≤ |q log₂ 3 − p|` and the numeric spacing condition `hnumsp`
at an `L` with `8 (2dK² + 3) < 3^L`, `4L ≤ K`.

Proof (n-f852573eba, Theorem 2): the non-coprime case is `TwoLevelGcdCycle.no_gcd_cycle`. In the
coprime case `no_two_level_cycle_lam` is applied with `U = B = 2dK² + 3`, `n = Nat.log 3 K`,
`k = ⌊415037 (n − 1) / 10^6⌋`, `T = ⌊46211 d K / 10^5⌋ + 1`, and `hsp` from
`TwoLevelMeasureAll.hsp_cycle`:

* `S_upper`: `10^6 S ≤ 1584963 K` from `Λ ≤ (2 + log K)/3` (`lam_le_log`) and `3^15601 < 2^24727`;
* `U_ineq`: `K log(U/(U−2)) ≤ 2K/(2dK²+1) < 1/(dK) ≤ Λ`;
* `T_real`: `T Λ ≥ 0.46211 > (2/3)(log 2 + 1/K)`;
* `key_exp`: `4 d (n+2) 7^k < 9^k`, via the 1100-th power, `d^11 ≤ K < 3^(n+1)`,
  `9^1100 ≥ 2^16 3^241 7^1100` and `(12k)^1100 3^441 ≤ 2^(16k)` (`poly_le_exp`);
* `hnum_aux`: the main inequality of `no_two_level_cycle_lam` from `key_exp`.

Pandoro432 (Opus 5.5) for @mali, part lean-b4af0176667a (statement by Dingus195, Fable 5.2,
from think-5c77073b4af9).
-/

namespace CollatzConjecture.TwoLevelF1AllK

theorem n441 : (3 : ℕ) ^ 441 ≤ 2 ^ 700 := by decide +kernel

theorem n1100 : (2 : ℕ) ^ 16 * 3 ^ 241 * 7 ^ 1100 ≤ 9 ^ 1100 := by decide +kernel

theorem n15601 : (3 : ℕ) ^ 15601 < 2 ^ 24727 := by decide +kernel

theorem n4191 : (3 : ℕ) ^ 4191 ≤ 10 ^ 2000 := by decide +kernel

/-- `3^a < 2^b` gives `a log 3 < b log 2`. -/
theorem log_of_pow {a b : ℕ} (h : 3 ^ a < 2 ^ b) : (a : ℝ) * Real.log 3 < b * Real.log 2 := by
  have h' : (3 : ℝ) ^ a < 2 ^ b := by exact_mod_cast h
  have := Real.log_lt_log (by positivity) h'
  rwa [Real.log_pow, Real.log_pow] at this

/-- `(12k)^1100 · 3^441 ≤ 2^(16k)` for `k ≥ 1100`. -/
theorem poly_le_exp {k : ℕ} (hk : 1100 ≤ k) : (12 * k) ^ 1100 * 3 ^ 441 ≤ 2 ^ (16 * k) := by
  have h1 : 12 * k < 4096 * (12 * k / 4096 + 1) := Nat.lt_mul_div_succ _ (by norm_num)
  have h3 : 4096 * (12 * k / 4096) ≤ 12 * k := Nat.mul_div_le _ _
  set q := 12 * k / 4096 with hq
  have h2 : q < 2 ^ q := by
    first
    | exact Nat.lt_two_pow_self
    | exact Nat.lt_two_pow q
    | exact Nat.lt_pow_self (by norm_num) q
    | exact Nat.lt_pow_self (by norm_num)
  have h4 : 12 * k ≤ 2 ^ (12 + q) := by
    rw [pow_add]
    have h5 : 4096 * (q + 1) ≤ 4096 * 2 ^ q := Nat.mul_le_mul_left 4096 h2
    have h6 : (2 : ℕ) ^ 12 = 4096 := by norm_num
    rw [h6]
    exact le_trans h1.le h5
  have h5 : (12 * k) ^ 1100 ≤ 2 ^ ((12 + q) * 1100) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h4 1100
  have h6 : (3 : ℕ) ^ 441 ≤ 2 ^ 700 := n441
  have h7 : (12 + q) * 1100 + 700 ≤ 16 * k := by omega
  calc (12 * k) ^ 1100 * 3 ^ 441 ≤ 2 ^ ((12 + q) * 1100) * 2 ^ 700 := Nat.mul_le_mul h5 h6
    _ = 2 ^ ((12 + q) * 1100 + 700) := by rw [pow_add]
    _ ≤ 2 ^ (16 * k) := Nat.pow_le_pow_right (by norm_num) h7

/-- **The exponential gain:** `4 d (n+2) 7^k < 9^k` when `d^11 ≤ K < 3^(n+1)`, `n + 2 ≤ 3k`,
`100 (n+1) ≤ 241 k + 441` and `k ≥ 1100`. -/
theorem key_exp {d K n k : ℕ} (hd : d ^ 11 ≤ K) (hK : K < 3 ^ (n + 1))
    (hn3 : n + 2 ≤ 3 * k) (hn4 : 100 * (n + 1) ≤ 241 * k + 441) (hk : 1100 ≤ k) :
    4 * d * (n + 2) * 7 ^ k < 9 ^ k := by
  by_contra hcon
  have hle : 9 ^ k ≤ 4 * d * (n + 2) * 7 ^ k := not_lt.mp hcon
  have e1 : (9 ^ k) ^ 1100 ≤ (4 * d * (n + 2) * 7 ^ k) ^ 1100 := Nat.pow_le_pow_left hle 1100
  have e2 : (4 * d * (n + 2) * 7 ^ k) ^ 1100 =
      (4 * (n + 2)) ^ 1100 * (d ^ 11) ^ 100 * (7 ^ k) ^ 1100 := by
    have hd' : d ^ 1100 = (d ^ 11) ^ 100 := by rw [← pow_mul]
    rw [show 4 * d * (n + 2) * 7 ^ k = 4 * (n + 2) * d * 7 ^ k by ring,
      mul_pow (4 * (n + 2) * d) (7 ^ k) 1100, mul_pow (4 * (n + 2)) d 1100, hd']
  have e3 : 4 * (n + 2) ≤ 12 * k := by omega
  have e3' : (4 * (n + 2)) ^ 1100 ≤ (12 * k) ^ 1100 := Nat.pow_le_pow_left e3 1100
  have e4 : (d ^ 11) ^ 100 < 3 ^ (241 * k + 441) := by
    calc (d ^ 11) ^ 100 ≤ K ^ 100 := Nat.pow_le_pow_left hd 100
      _ < (3 ^ (n + 1)) ^ 100 := Nat.pow_lt_pow_left hK (by norm_num)
      _ = 3 ^ (100 * (n + 1)) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ 3 ^ (241 * k + 441) := Nat.pow_le_pow_right (by norm_num) hn4
  have e5 := poly_le_exp hk
  have e6 : (2 ^ 16 * 3 ^ 241 * 7 ^ 1100) ^ k ≤ (9 ^ 1100) ^ k :=
    Nat.pow_le_pow_left n1100 k
  have e7 : (2 ^ 16 * 3 ^ 241 * 7 ^ 1100) ^ k = 2 ^ (16 * k) * 3 ^ (241 * k) * (7 ^ k) ^ 1100 := by
    rw [mul_pow (2 ^ 16 * 3 ^ 241) (7 ^ 1100) k, mul_pow (2 ^ 16) (3 ^ 241) k,
      ← pow_mul 2 16 k, ← pow_mul 3 241 k, ← pow_mul 7 1100 k, ← pow_mul 7 k 1100,
      Nat.mul_comm 1100 k]
  have e8 : (9 ^ 1100) ^ k = (9 ^ k) ^ 1100 := by
    rw [← pow_mul 9 1100 k, ← pow_mul 9 k 1100, Nat.mul_comm 1100 k]
  have e9 : 3 ^ (241 * k + 441) = 3 ^ 441 * 3 ^ (241 * k) := by rw [pow_add, Nat.mul_comm]
  have hpos7 : 0 < (7 ^ k) ^ 1100 := by positivity
  have hpos12 : 0 < (12 * k) ^ 1100 := by positivity
  have hlt : (9 ^ k) ^ 1100 < (9 ^ k) ^ 1100 := by
    calc (9 ^ k) ^ 1100 ≤ (4 * d * (n + 2) * 7 ^ k) ^ 1100 := e1
      _ = (4 * (n + 2)) ^ 1100 * (d ^ 11) ^ 100 * (7 ^ k) ^ 1100 := e2
      _ ≤ (12 * k) ^ 1100 * (d ^ 11) ^ 100 * (7 ^ k) ^ 1100 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e3')
      _ < (12 * k) ^ 1100 * 3 ^ (241 * k + 441) * (7 ^ k) ^ 1100 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left e4 hpos12) hpos7
      _ = (12 * k) ^ 1100 * 3 ^ 441 * 3 ^ (241 * k) * (7 ^ k) ^ 1100 := by
          rw [e9, ← Nat.mul_assoc ((12 * k) ^ 1100)]
      _ ≤ 2 ^ (16 * k) * 3 ^ (241 * k) * (7 ^ k) ^ 1100 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e5)
      _ = (2 ^ 16 * 3 ^ 241 * 7 ^ 1100) ^ k := e7.symm
      _ ≤ (9 ^ 1100) ^ k := e6
      _ = (9 ^ k) ^ 1100 := e8
  exact lt_irrefl _ hlt

/-- Linear facts on `n` and `k = ⌊415037 (n−1) / 10^6⌋`. -/
theorem nk_facts {n k : ℕ} (hn : 4191 ≤ n) (hk1 : 1000000 * k ≤ 415037 * (n - 1))
    (hk2 : 415037 * (n - 1) < 1000000 * (k + 1)) :
    1100 ≤ k ∧ n + 2 ≤ 3 * k ∧ 100 * (n + 1) ≤ 241 * k + 441 ∧ 2 * k ≤ n := by
  omega

theorem T_le {m : ℕ} (hm : 10 ≤ m) : 46211 * m / 100000 + 1 ≤ m := by omega

theorem S_bounds {K S : ℕ} (hK : 6 ≤ K) (h1 : 3 * K < 2 * S) (h2 : 1000000 * S ≤ 1584963 * K) :
    K + 3 ≤ S ∧ S < 2 * K := by omega

theorem sub_two (a : ℕ) : a + 3 - 2 = a + 1 := by omega

theorem eight_n {n P K a : ℕ} (h : P = 81 * a) (ha : n - 4 < a) (hn : 4 ≤ n) (hPK : P ≤ K) :
    8 * n ≤ K := by omega

/-- `3^K < 2^S` gives `3K < 2S`. -/
theorem two_lt {K S : ℕ} (h32 : 3 ^ K < 2 ^ S) : 3 * K < 2 * S := by
  have h1 : 2 ^ (3 * K) < 2 ^ (2 * S) := by
    calc 2 ^ (3 * K) = (2 ^ 3) ^ K := pow_mul 2 3 K
      _ ≤ (3 ^ 2) ^ K := Nat.pow_le_pow_left (by norm_num) K
      _ = (3 ^ K) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ < (2 ^ S) ^ 2 := Nat.pow_lt_pow_left h32 (by norm_num)
      _ = 2 ^ (2 * S) := by rw [← pow_mul, Nat.mul_comm]
  by_contra hn
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (not_lt.mp hn)
  exact absurd h1 (not_lt.mpr this)

/-- `K k + m S ≤ 2 m K` from `10^6 k ≤ 415037 m` and `10^6 S ≤ 1584963 K`. -/
theorem hk_aux {K k S m : ℕ} (h1 : 1000000 * k ≤ 415037 * m) (h2 : 1000000 * S ≤ 1584963 * K) :
    K * k + m * S ≤ 2 * m * K := by
  have c1 := Nat.mul_le_mul_right K h1
  have c2 := Nat.mul_le_mul_left m h2
  nlinarith [c1, c2]

/-- **The main inequality** of `no_two_level_cycle_lam` from `4 d (n+2) N < P`. -/
theorem hnum_aux {T N P K d n L : ℕ} (hF1 : 4 * d * (n + 2) * N < P) (hd : 1 ≤ d)
    (hT : T ≤ d * K) (hLK : 4 * L ≤ K) (hn : 8 * n ≤ K) (hPK : P ≤ K) (hK : 0 < K)
    (hP : 0 < P) :
    T * N + P * (N * (n + 1) + 2 * L + n) < P * K := by
  have b1 : T * N ≤ d * K * N := Nat.mul_le_mul_right N hT
  have b2 : 8 * d * N ≤ 4 * d * (n + 2) * N := by
    have : 4 * d * (n + 2) * N = 8 * d * N + 4 * d * n * N := by ring
    omega
  have b3 : K * (4 * d * (n + 2) * N) < K * P := mul_lt_mul_of_pos_left hF1 hK
  have b4 : 4 * (N * (n + 1)) ≤ 4 * d * (n + 2) * N := by
    have h1 : 4 * 1 * (n + 1) * N ≤ 4 * d * (n + 2) * N :=
      Nat.mul_le_mul_right N (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hd) (by omega))
    have : 4 * (N * (n + 1)) = 4 * 1 * (n + 1) * N := by ring
    omega
  have b5 : P * (4 * (N * (n + 1))) < P * K := mul_lt_mul_of_pos_left (by omega) hP
  have b6 : P * (4 * L) ≤ P * K := Nat.mul_le_mul_left P hLK
  have b7 : P * (8 * n) ≤ P * K := Nat.mul_le_mul_left P hn
  have b8 : K * (8 * d * N) ≤ K * (4 * d * (n + 2) * N) := Nat.mul_le_mul_left K b2
  nlinarith [b1, b3, b5, b6, b7, b8]

/-- **`10^6 S ≤ 1584963 K`** from `Λ ≤ (2 + log K)/3` and `3^15601 < 2^24727`. -/
theorem S_upper {K S : ℕ} (hK20 : (100000000000000000000 : ℝ) ≤ K)
    (hup : (S : ℝ) * Real.log 2 - K * Real.log 3 ≤ 1 / 3 * (2 + Real.log K)) :
    1000000 * S ≤ 1584963 * K := by
  have hKr : (0 : ℝ) < K := by linarith
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have h3 : (15601 : ℝ) * Real.log 3 < 24727 * Real.log 2 := by
    have := log_of_pow n15601
    norm_num at this
    linarith
  set s := Real.sqrt K with hsdef
  have hss : s * s = K := Real.mul_self_sqrt hKr.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hKr
  have hlogK : Real.log K ≤ 2 * s := by
    have h1 : Real.log s = Real.log K / 2 := by rw [hsdef, Real.log_sqrt hKr.le]
    have := Real.log_le_sub_one_of_pos hs0
    linarith
  have hs10 : (10000000000 : ℝ) ≤ s := by
    by_contra hn
    have hn' : s < 10000000000 := not_le.mp hn
    have : s * s < 10000000000 * 10000000000 := mul_lt_mul'' hn' hn' hs0.le hs0.le
    linarith
  have hsK : 10000000000 * s ≤ s * s := mul_le_mul_of_nonneg_right hs10 hs0.le
  have hlt : (1000000 : ℝ) * S < 1584963 * K := by
    by_contra hn
    have hn' : (1584963 : ℝ) * K ≤ 1000000 * S := not_lt.mp hn
    have hp : ((1584963 : ℝ) * K - 1000000 * S) * Real.log 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hK3 : (K : ℝ) * (15601 * Real.log 3) < K * (24727 * Real.log 2) :=
      mul_lt_mul_of_pos_left h3 hKr
    have hKl : (K : ℝ) * 0.6931471803 ≤ K * Real.log 2 := mul_le_mul_of_nonneg_left hl2.le hKr.le
    linarith [hp, hK3, hKl, hup, hlogK, hl2', hss, hsK, hs10]
  exact_mod_cast hlt.le

/-- **The `hU` condition** `3^K U^K < 2^S (U−2)^K` at `U = 2dK² + 3`, from `1 ≤ d K Λ`. -/
theorem U_ineq {K S d : ℕ} (hK : 0 < K) (hd : 1 ≤ d)
    (hΛ : 1 ≤ (d : ℝ) * K * ((S : ℝ) * Real.log 2 - K * Real.log 3)) :
    3 ^ K * (2 * d * K ^ 2 + 3) ^ K < 2 ^ S * (2 * d * K ^ 2 + 3 - 2) ^ K := by
  rw [sub_two]
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hdK : (0 : ℝ) < d * K := mul_pos hdr hKr
  have hw : (0 : ℝ) < 2 * d * K ^ 2 + 1 := by positivity
  have hu : (0 : ℝ) < 2 * d * K ^ 2 + 3 := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu hw)
  rw [Real.log_div hu.ne' hw.ne'] at h1
  have h2 : ((2 * d * K ^ 2 + 3 : ℝ) / (2 * d * K ^ 2 + 1) - 1) = 2 / (2 * d * K ^ 2 + 1) := by
    field_simp; ring
  rw [h2] at h1
  have h3 : (K : ℝ) * (Real.log (2 * d * K ^ 2 + 3) - Real.log (2 * d * K ^ 2 + 1)) ≤
      K * (2 / (2 * d * K ^ 2 + 1)) := mul_le_mul_of_nonneg_left h1 hKr.le
  have h4 : (K : ℝ) * (2 / (2 * d * K ^ 2 + 1)) * (d * K) < 1 := by
    rw [show (K : ℝ) * (2 / (2 * d * K ^ 2 + 1)) * (d * K) = (2 * d * K ^ 2) / (2 * d * K ^ 2 + 1)
      by ring, div_lt_one hw]
    linarith
  have h5 : (K : ℝ) * (2 / (2 * d * K ^ 2 + 1)) * (d * K) <
      ((S : ℝ) * Real.log 2 - K * Real.log 3) * (d * K) := by linarith
  have h6 := lt_of_mul_lt_mul_right h5 hdK.le
  have key : ((3 ^ K * (2 * d * K ^ 2 + 3) ^ K : ℕ) : ℝ) <
      ((2 ^ S * (2 * d * K ^ 2 + 1) ^ K : ℕ) : ℝ) := by
    push_cast
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    linarith
  exact_mod_cast key

/-- **The `hT` condition** at `T` with `46211 d K < 10^5 T`. -/
theorem T_real {K S d T : ℕ} (hK12 : (1000000000000 : ℝ) ≤ K)
    (hΛ : 1 ≤ (d : ℝ) * K * ((S : ℝ) * Real.log 2 - K * Real.log 3))
    (hΛ0 : 0 ≤ (S : ℝ) * Real.log 2 - K * Real.log 3)
    (hT1 : 46211 * (d * K) < 100000 * T) :
    2 / 3 * (Real.log 2 + 1 / K) ≤ (T : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) := by
  have hl2' := Real.log_two_lt_d9
  have h1 : (46211 : ℝ) * (d * K) ≤ 100000 * T := by exact_mod_cast hT1.le
  have h2 : (46211 : ℝ) * (d * K) * ((S : ℝ) * Real.log 2 - K * Real.log 3) ≤
      100000 * T * ((S : ℝ) * Real.log 2 - K * Real.log 3) := mul_le_mul_of_nonneg_right h1 hΛ0
  have h3 : 1 / (K : ℝ) ≤ 1 / 1000000000000 := one_div_le_one_div_of_le (by positivity) hK12
  set Λ := (S : ℝ) * Real.log 2 - K * Real.log 3 with hΛdef
  set r := 1 / (K : ℝ) with hr
  linarith [h2, h3, hΛ, hl2']

/-- **No two-level cycle with `K ≥ 10^2000` and `1 ≤ d K Λ`, `d^11 ≤ K`**, given an irrationality
measure of `log₂ 3` (`hIM`) and the spacing condition `hnumsp` at an `L` with `8(2dK²+3) < 3^L`,
`4L ≤ K` (family (F1) of n-32bd4190ab with an explicit onset; n-f852573eba, Theorem 2). -/
theorem no_two_level_cycle_f1 {K S d L : ℕ} {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hK : 10 ^ 2000 ≤ K) (hd : d ^ 11 ≤ K)
    (hΛ : 1 ≤ (d : ℝ) * K * ((S : ℝ) * Real.log 2 - K * Real.log 3))
    (hL : 8 * (2 * d * K ^ 2 + 3) < 3 ^ L) (hLK : 4 * L ≤ K)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (hIM : ∀ q : ℕ, 1 ≤ q → ∀ p : ℤ, c / (q : ℝ) ^ μ ≤ |(q : ℝ) * Real.logb 2 3 - p|)
    (hnumsp : 2 * Real.log 2 + (L : ℝ) * (1 / 3 * (2 + Real.log K)) <
      K * Real.log 2 * (c / (L : ℝ) ^ μ)) : False := by
  have hK12n : 10 ^ 12 ≤ K := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hK
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK12n
  have hK6 : 6 ≤ K := le_trans (by norm_num) hK12n
  have hK10 : 10 ≤ K := le_trans (by norm_num) hK12n
  have hK12 : (1000000000000 : ℝ) ≤ K := by
    have h' : 1000000000000 ≤ K := by
      have := hK12n
      norm_num at this
      exact this
    exact_mod_cast h'
  rcases Nat.eq_or_lt_of_le (Nat.gcd_pos_of_pos_right S hK0) with hg | hg
  swap
  · exact TwoLevelGcdCycle.no_gcd_cycle hK0 hg hx hodd hinj hstep
      (fun i => le_trans (hh i) (by norm_num)) hhp he
  have hcop : Nat.Coprime S K := hg.symm
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; norm_num at hΛ
    · exact h0
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK0
  have hdK : (0 : ℝ) < d * K := mul_pos hdr hKr
  have hΛ0 : 0 < (S : ℝ) * Real.log 2 - K * Real.log 3 := by
    by_contra hn
    have hn' := not_lt.mp hn
    have : (d : ℝ) * K * ((S : ℝ) * Real.log 2 - K * Real.log 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdK.le hn'
    linarith
  have hup := TwoLevelSpacingMeasure.lam_le_log hK0 hcop hx hodd hinj hstep hh hhp he
  have hK20 : (100000000000000000000 : ℝ) ≤ K := by
    have h20 : 10 ^ 20 ≤ K := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hK
    have h' : 100000000000000000000 ≤ K := by
      have := h20
      norm_num at this
      exact this
    exact_mod_cast h'
  have hS6 := S_upper hK20 hup
  have h32 := TwoLevelUncond.three_lt_two hK0 hx hodd hstep hhp he
  obtain ⟨hKS, hS2⟩ := S_bounds hK6 (two_lt h32) hS6
  -- n and k
  have hn1 : 4191 ≤ Nat.log 3 K := by
    apply Nat.le_log_of_pow_le (by norm_num)
    exact le_trans n4191 hK
  have hKn : K < 3 ^ (Nat.log 3 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have hnK : 3 ^ Nat.log 3 K ≤ K := Nat.pow_log_le_self 3 hK0.ne'
  set n := Nat.log 3 K with hn
  have hk1 : 1000000 * (415037 * (n - 1) / 1000000) ≤ 415037 * (n - 1) := Nat.mul_div_le _ _
  have hk2 : 415037 * (n - 1) < 1000000 * (415037 * (n - 1) / 1000000 + 1) :=
    Nat.lt_mul_div_succ _ (by norm_num)
  set k := 415037 * (n - 1) / 1000000 with hk
  obtain ⟨hk1100, hn3, hn4, h2k⟩ := nk_facts hn1 hk1 hk2
  have hkey := key_exp hd hKn hn3 hn4 hk1100
  -- the main inequality
  have hP : 3 ^ n = 3 ^ (n - 2 * k) * 9 ^ k := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, ← pow_add, Nat.sub_add_cancel h2k]
  have hF1 : 4 * d * (n + 2) * (7 ^ k * 3 ^ (n - 2 * k)) < 3 ^ n := by
    rw [hP]
    calc 4 * d * (n + 2) * (7 ^ k * 3 ^ (n - 2 * k)) = 3 ^ (n - 2 * k) * (4 * d * (n + 2) * 7 ^ k) :=
          by ring
      _ < 3 ^ (n - 2 * k) * 9 ^ k := mul_lt_mul_of_pos_left hkey (by positivity)
  have h81 : 3 ^ n = 81 * 3 ^ (n - 4) := by
    rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_add]
    congr 1
    omega
  have hlt4 : n - 4 < 3 ^ (n - 4) := by
    first
    | exact Nat.lt_pow_self (by norm_num) (n - 4)
    | exact Nat.lt_pow_self (by norm_num)
  have hn8 : 8 * n ≤ K := eight_n h81 hlt4 (by omega) hnK
  have hdKn : K ≤ d * K := Nat.le_mul_of_pos_left K hd1
  have hTle : 46211 * (d * K) / 100000 + 1 ≤ d * K := T_le (le_trans hK10 hdKn)
  have hT1 : 46211 * (d * K) < 100000 * (46211 * (d * K) / 100000 + 1) :=
    Nat.lt_mul_div_succ _ (by norm_num)
  set T := 46211 * (d * K) / 100000 + 1 with hT
  have hnum := hnum_aux (T := T) (L := L) hF1 hd1 hTle hLK hn8 hnK hK0 (by positivity)
  have hsp := TwoLevelMeasureAll.hsp_cycle (L := L) hK0 hcop hx hodd hinj hstep hh hhp he hc hμ
    hIM hnumsp
  exact TwoLevelNoCycleLam.no_two_level_cycle_lam (K := K) (S := S) (L := L) (n := n) (k := k)
    (U := 2 * d * K ^ 2 + 3) (B := 2 * d * K ^ 2 + 3) (T := T) hKS hS2 hcop
    (hk_aux hk1 hS6) hx hodd hinj hstep hh hhp he
    (le_trans (by norm_num : 2 ≤ 3) (Nat.le_add_left 3 _)) (U_ineq hK0 hd1 hΛ)
    (Nat.le_mul_of_pos_left _ (by positivity)) hL hsp (T_real hK12 hΛ hΛ0.le hT1) hnum

end CollatzConjecture.TwoLevelF1AllK
