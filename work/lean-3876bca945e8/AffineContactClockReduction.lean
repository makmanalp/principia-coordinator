import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Clock reduction for affine contacts (abstract core)

Formalizes jackrichardson's note `n-e8dd6162fb` §1.  This is
verification/formalization of that argument, not a new mechanism, and it
discharges neither row-314 callback.

For the shortcut map `T` (`T (2m) = m`, `T (2m+1) = 3m+2`) and affine
families `C z = Ca + t * z`, `B z = B0 + S * z` with
`t = 2^a * u`, `S = 2^b * v`, `u, v` odd (so `a = v₂(t)`, `b = v₂(S)`):

* A contact `T^[p] (C z) = T^[q] (B z)` for all `z` forces the clock
  excesses to agree: `a + q = b + p`, i.e. `p - a = q - b`
  (`clock_excess_eq`, via the odd-count tracking identity and `v₂`).
* If the common excess `L = p - a = q - b` is at least `1`, the contact
  decrements: `T^[p-1] (C z) = T^[q-1] (B z)` for all `z`
  (`decrement`).  Shifting `z` by `2^(L-1)` keeps the first `p-1`
  (resp. `q-1`) parities and flips the last parity on both sides;
  constancy of the odd-count difference then forces the last parities
  to agree, and equal `T`-outputs from equal-parity inputs are equal.
* Iterating, a contact at any clocks reduces to clocks exactly
  `a = v₂(t)` and `b = v₂(S)` (`contact_at_v2`).  For the Shield-donor
  slopes `t = 576 * k * M`, `S = 288 * s * M` with
  `k * M = 2^a * u`, `s * M = 2^b * v`, `u, v` odd, the reduced clocks
  are `a + 6` and `b + 5` (`shield_contact_reduces`).

Connection to Collatz: this serves `noDivergentOrbit` /
`noNontrivialCycle` only through the row-314 `Q (B)`, `B = 82 + 288 * h`,
obligation at `Row314ResidualBuyerRank.rank`
(`open_steps_iff_callbacks`).  It shows a tracking-itinerary Shield
contact on a single subprogression is already a bounded-clock contact.
Remaining explicit links: identification of `T`/`oddCount` and of
`a, b` with `v₂(k * M)`, `v₂(s * M)` in the ledger, the bounded-clock
enumeration excluding lower contacts, union-of-classes contacts,
non-Shield Foot donors, Certificate old, both callbacks, and ChartAsk.
Neither callback is discharged and Collatz is not proved.
-/

namespace AffineContactClockReduction

/-- The shortcut Collatz map. -/
def T (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Number of odd entries among the first `p` shortcut steps from `x`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | p + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount p (T x)

/-- `x` and `y` have the same length-`p` parity word. -/
def SameWord (p x y : ℕ) : Prop :=
  ∀ i, i < p → (T^[i] x) % 2 = (T^[i] y) % 2

theorem sameWord_succ_shift {p x y : ℕ} (h : SameWord (p + 1) x y) :
    SameWord p (T x) (T y) := by
  intro i hi
  have := h (i + 1) (by omega)
  rwa [Function.iterate_succ_apply, Function.iterate_succ_apply] at this

theorem oddCount_eq_of_sameWord {p x y : ℕ} (h : SameWord p x y) :
    oddCount p x = oddCount p y := by
  induction p generalizing x y with
  | zero => rfl
  | succ p ih =>
    have h0 : x % 2 = y % 2 := h 0 (by omega)
    unfold oddCount
    rw [h0, ih (sameWord_succ_shift h)]

/-- One shortcut step on two same-parity inputs. -/
theorem T_step_diff {x y : ℕ} (hxy : x ≤ y) (hpar : x % 2 = y % 2) :
    T x ≤ T y ∧
      2 * T y = 2 * T x + (if x % 2 = 1 then 3 else 1) * (y - x) := by
  rcases Nat.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Nat.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    unfold T <;> split_ifs <;> omega

/-- Affine difference formula along a fixed parity word. -/
theorem diff_formula {p x y : ℕ} (hxy : x ≤ y) (h : SameWord p x y) :
    2 ^ p * T^[p] y = 2 ^ p * T^[p] x + 3 ^ oddCount p x * (y - x) := by
  induction p generalizing x y with
  | zero =>
    simp [oddCount]
    omega
  | succ p ih =>
    have h0 : x % 2 = y % 2 := h 0 (by omega)
    obtain ⟨hTle, hTdiff⟩ := T_step_diff hxy h0
    have hIH := ih hTle (sameWord_succ_shift h)
    have hc : 3 ^ oddCount (p + 1) x
        = (if x % 2 = 1 then 3 else 1) * 3 ^ oddCount p (T x) := by
      show 3 ^ ((if x % 2 = 1 then 1 else 0) + oddCount p (T x)) = _
      split_ifs <;> simp [pow_add]
    have hmul : 3 ^ oddCount p (T x) * (2 * (T y - T x))
        = 3 ^ oddCount (p + 1) x * (y - x) := by
      rw [hc]
      have h2 : 2 * (T y - T x) = (if x % 2 = 1 then 3 else 1) * (y - x) := by
        omega
      rw [h2]; ring
    calc 2 ^ (p + 1) * T^[p + 1] y
        = 2 * (2 ^ p * T^[p] (T y)) := by
          rw [Function.iterate_succ_apply]; ring
      _ = 2 * (2 ^ p * T^[p] (T x) + 3 ^ oddCount p (T x) * (T y - T x)) := by
          rw [hIH]
      _ = 2 ^ (p + 1) * T^[p + 1] x + 3 ^ oddCount (p + 1) x * (y - x) := by
          rw [Function.iterate_succ_apply]
          have : 2 * (2 ^ p * T^[p] (T x) + 3 ^ oddCount p (T x) * (T y - T x))
              = 2 ^ (p + 1) * T^[p] (T x)
                + 3 ^ oddCount p (T x) * (2 * (T y - T x)) := by ring
          rw [this, hmul]

/-- Shifting by `2^(p+1) * m` shifts one shortcut step by `2^p * (c * m)`. -/
theorem T_add_pow_mul (p x m : ℕ) :
    T (x + 2 ^ (p + 1) * m)
      = T x + 2 ^ p * ((if x % 2 = 1 then 3 else 1) * m) := by
  have hpar : (x + 2 ^ (p + 1) * m) % 2 = x % 2 := by
    have h2 : 2 ^ (p + 1) * m = 2 * (2 ^ p * m) := by ring
    rw [h2]
    omega
  have h2 : 2 ^ (p + 1) * m = 2 * (2 ^ p * m) := by ring
  have h3 : 2 ^ p * (3 * m) = 3 * (2 ^ p * m) := by ring
  have h1 : 2 ^ p * (1 * m) = 2 ^ p * m := by ring
  unfold T
  rw [hpar, h2]
  split_ifs <;> omega

theorem sameWord_add_pow_mul (p x m : ℕ) :
    SameWord p x (x + 2 ^ p * m) := by
  induction p generalizing x m with
  | zero => intro i hi; omega
  | succ p ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      have h2 : 2 ^ (p + 1) * m = 2 * (2 ^ p * m) := by ring
      rw [h2]
      omega
    | succ i =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        T_add_pow_mul]
      exact ih (T x) ((if x % 2 = 1 then 3 else 1) * m) i (by omega)

/-- Periodicity of the length-`p` word under shifts by `2^p * m`. -/
theorem iterate_add_pow_mul (p x m : ℕ) :
    T^[p] (x + 2 ^ p * m) = T^[p] x + 3 ^ oddCount p x * m := by
  have h := diff_formula (x := x) (y := x + 2 ^ p * m) (by omega)
    (sameWord_add_pow_mul p x m)
  simp only [Nat.add_sub_cancel_left] at h
  have hcancel : 2 ^ p * T^[p] (x + 2 ^ p * m)
      = 2 ^ p * (T^[p] x + 3 ^ oddCount p x * m) := by
    rw [h]; ring
  exact Nat.mul_left_cancel (pow_pos (by norm_num) p) hcancel

/-- Contact identity forces the slope/odd-count coefficient identity. -/
theorem oddCount_tracking {Ca t B0 S p q : ℕ}
    (hcontact : ∀ z, T^[p] (Ca + t * z) = T^[q] (B0 + S * z)) (z : ℕ) :
    3 ^ oddCount p (Ca + t * z) * (t * 2 ^ q)
      = 3 ^ oddCount q (B0 + S * z) * (S * 2 ^ p) := by
  set L := 2 ^ p * 2 ^ q with hL
  have hC : T^[p] (Ca + t * (z + L))
      = T^[p] (Ca + t * z) + 3 ^ oddCount p (Ca + t * z) * (t * 2 ^ q) := by
    have hform : Ca + t * (z + L) = (Ca + t * z) + 2 ^ p * (t * 2 ^ q) := by
      rw [hL]; ring
    rw [hform, iterate_add_pow_mul]
  have hB : T^[q] (B0 + S * (z + L))
      = T^[q] (B0 + S * z) + 3 ^ oddCount q (B0 + S * z) * (S * 2 ^ p) := by
    have hform : B0 + S * (z + L) = (B0 + S * z) + 2 ^ q * (S * 2 ^ p) := by
      rw [hL]; ring
    rw [hform, iterate_add_pow_mul]
  have hc := hcontact z
  have hcL := hcontact (z + L)
  omega

theorem factorization_three_pow_mul {n b : ℕ} (hb : b ≠ 0) :
    (3 ^ n * b).factorization 3 = n + b.factorization 3 := by
  rw [Nat.factorization_mul (pow_ne_zero n (by norm_num)) hb,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    Nat.Prime.factorization Nat.prime_three]
  simp

/-- Hence the odd-count difference is constant in `z`. -/
theorem oddCount_diff_constant {Ca t B0 S p q : ℕ} (ht : 0 < t) (hS : 0 < S)
    (hcontact : ∀ z, T^[p] (Ca + t * z) = T^[q] (B0 + S * z)) (z : ℕ) :
    (oddCount p (Ca + t * z) : ℤ) - (oddCount q (B0 + S * z) : ℤ)
      = (oddCount p Ca : ℤ) - (oddCount q B0 : ℤ) := by
  have key : ∀ w : ℕ,
      oddCount p (Ca + t * w) + (t * 2 ^ q).factorization 3
        = oddCount q (B0 + S * w) + (S * 2 ^ p).factorization 3 := by
    intro w
    have h := congrArg (fun n : ℕ => n.factorization 3)
      (oddCount_tracking hcontact w)
    rwa [factorization_three_pow_mul
        (mul_ne_zero (by omega) (pow_ne_zero q (by norm_num))),
      factorization_three_pow_mul
        (mul_ne_zero (by omega) (pow_ne_zero p (by norm_num)))] at h
  have hz := key z
  have h0 := key 0
  simp only [mul_zero, add_zero] at h0
  omega

theorem factorization_two_three_pow_mul {n b : ℕ} (hb : b ≠ 0) :
    (3 ^ n * b).factorization 2 = b.factorization 2 := by
  rw [Nat.factorization_mul (pow_ne_zero n (by norm_num)) hb,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    Nat.Prime.factorization Nat.prime_three]
  simp

theorem factorization_two_pow_mul_odd {a u : ℕ} (hu : u % 2 = 1) :
    (2 ^ a * u).factorization 2 = a := by
  have hu0 : u ≠ 0 := by omega
  have hnot : ¬ (2 ∣ u) := by omega
  rw [Nat.factorization_mul (pow_ne_zero a (by norm_num)) hu0,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
    Nat.Prime.factorization Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hnot]
  simp

/-- A contact forces equal clock excesses over `v₂` of the slopes:
`a + q = b + p`, i.e. `p - a = q - b` as integers. -/
theorem clock_excess_eq {Ca t B0 S p q a b u v : ℕ}
    (ht : t = 2 ^ a * u) (hu : u % 2 = 1)
    (hS : S = 2 ^ b * v) (hv : v % 2 = 1)
    (hcontact : ∀ z, T^[p] (Ca + t * z) = T^[q] (B0 + S * z)) :
    a + q = b + p := by
  have ht0 : t ≠ 0 := by rw [ht]; exact mul_ne_zero (pow_ne_zero a (by norm_num)) (by omega)
  have hS0 : S ≠ 0 := by rw [hS]; exact mul_ne_zero (pow_ne_zero b (by norm_num)) (by omega)
  have h := congrArg (fun n : ℕ => n.factorization 2)
    (oddCount_tracking hcontact 0)
  rw [factorization_two_three_pow_mul
      (mul_ne_zero ht0 (pow_ne_zero q (by norm_num))),
    factorization_two_three_pow_mul
      (mul_ne_zero hS0 (pow_ne_zero p (by norm_num)))] at h
  have hC : (t * 2 ^ q).factorization 2 = a + q := by
    have hform : t * 2 ^ q = 2 ^ (a + q) * u := by rw [ht]; ring
    rw [hform, factorization_two_pow_mul_odd hu]
  have hB : (S * 2 ^ p).factorization 2 = b + p := by
    have hform : S * 2 ^ p = 2 ^ (b + p) * v := by rw [hS]; ring
    rw [hform, factorization_two_pow_mul_odd hv]
  omega

/-- Odd count splits off the last step's parity. -/
theorem oddCount_succ_last (p x : ℕ) :
    oddCount (p + 1) x
      = oddCount p x + (if T^[p] x % 2 = 1 then 1 else 0) := by
  induction p generalizing x with
  | zero =>
    show (if x % 2 = 1 then 1 else 0) + 0
      = 0 + (if x % 2 = 1 then 1 else 0)
    omega
  | succ p ih =>
    have h1 : oddCount (p + 2) x
        = (if x % 2 = 1 then 1 else 0) + oddCount (p + 1) (T x) := rfl
    have h2 : oddCount (p + 1) x
        = (if x % 2 = 1 then 1 else 0) + oddCount p (T x) := rfl
    rw [h1, ih (T x), h2, Function.iterate_succ_apply]
    omega

/-- Equal outputs from equal-parity inputs give equal inputs. -/
theorem eq_of_T_eq_of_parity_eq {x y : ℕ} (hpar : x % 2 = y % 2)
    (hT : T x = T y) : x = y := by
  rcases Nat.even_or_odd x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases Nat.even_or_odd y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    unfold T at hT <;> split_ifs at hT <;> omega

theorem three_pow_mod_two (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ]
    omega

/-- One decrement step: a contact with common clock excess `L ≥ 1`
over `v₂` of the slopes is already a contact one clock earlier
on both sides. -/
theorem decrement {Ca t B0 S p q a b u v L : ℕ}
    (ht : t = 2 ^ a * u) (hu : u % 2 = 1)
    (hS : S = 2 ^ b * v) (hv : v % 2 = 1)
    (hp : p = a + L) (hq : q = b + L) (hL : 1 ≤ L)
    (hcontact : ∀ z, T^[p] (Ca + t * z) = T^[q] (B0 + S * z)) (z : ℕ) :
    T^[p - 1] (Ca + t * z) = T^[q - 1] (B0 + S * z) := by
  have ht0 : 0 < t := by rw [ht]; exact mul_pos (pow_pos (by norm_num) a) (by omega)
  have hS0 : 0 < S := by rw [hS]; exact mul_pos (pow_pos (by norm_num) b) (by omega)
  have hp1 : p - 1 + 1 = p := by omega
  have hq1 : q - 1 + 1 = q := by omega
  -- Shifted arguments differ by `2^(p-1) * u` resp. `2^(q-1) * v`.
  have hshiftC : Ca + t * (z + 2 ^ (L - 1))
      = (Ca + t * z) + 2 ^ (p - 1) * u := by
    rw [ht]
    have hexp : a + (L - 1) = p - 1 := by omega
    have : 2 ^ a * u * 2 ^ (L - 1) = 2 ^ (p - 1) * u := by
      rw [← hexp, pow_add]; ring
    have hdist : Ca + 2 ^ a * u * (z + 2 ^ (L - 1))
        = (Ca + 2 ^ a * u * z) + 2 ^ a * u * 2 ^ (L - 1) := by ring
    rw [hdist, this]
  have hshiftB : B0 + S * (z + 2 ^ (L - 1))
      = (B0 + S * z) + 2 ^ (q - 1) * v := by
    rw [hS]
    have hexp : b + (L - 1) = q - 1 := by omega
    have : 2 ^ b * v * 2 ^ (L - 1) = 2 ^ (q - 1) * v := by
      rw [← hexp, pow_add]; ring
    have hdist : B0 + 2 ^ b * v * (z + 2 ^ (L - 1))
        = (B0 + 2 ^ b * v * z) + 2 ^ b * v * 2 ^ (L - 1) := by ring
    rw [hdist, this]
  -- First `p-1` / `q-1` parities are unchanged by the shift.
  have hocC : oddCount (p - 1) (Ca + t * (z + 2 ^ (L - 1)))
      = oddCount (p - 1) (Ca + t * z) := by
    rw [hshiftC]
    exact (oddCount_eq_of_sameWord (sameWord_add_pow_mul _ _ _)).symm
  have hocB : oddCount (q - 1) (B0 + S * (z + 2 ^ (L - 1)))
      = oddCount (q - 1) (B0 + S * z) := by
    rw [hshiftB]
    exact (oddCount_eq_of_sameWord (sameWord_add_pow_mul _ _ _)).symm
  -- The last parity flips on both sides.
  have hflipC : T^[p - 1] (Ca + t * (z + 2 ^ (L - 1)))
      = T^[p - 1] (Ca + t * z)
        + 3 ^ oddCount (p - 1) (Ca + t * z) * u := by
    rw [hshiftC, iterate_add_pow_mul]
  have hflipB : T^[q - 1] (B0 + S * (z + 2 ^ (L - 1)))
      = T^[q - 1] (B0 + S * z)
        + 3 ^ oddCount (q - 1) (B0 + S * z) * v := by
    rw [hshiftB, iterate_add_pow_mul]
  have hoddC : (3 ^ oddCount (p - 1) (Ca + t * z) * u) % 2 = 1 := by
    have h3 := three_pow_mod_two (oddCount (p - 1) (Ca + t * z))
    rw [Nat.mul_mod, h3, hu]
  have hoddB : (3 ^ oddCount (q - 1) (B0 + S * z) * v) % 2 = 1 := by
    have h3 := three_pow_mod_two (oddCount (q - 1) (B0 + S * z))
    rw [Nat.mul_mod, h3, hv]
  -- Odd-count difference constancy forces the last parities to agree.
  have hdiff := oddCount_diff_constant ht0 hS0 hcontact z
  have hdiff' := oddCount_diff_constant ht0 hS0 hcontact (z + 2 ^ (L - 1))
  have hsplitC : oddCount p (Ca + t * z)
      = oddCount (p - 1) (Ca + t * z)
        + (if T^[p - 1] (Ca + t * z) % 2 = 1 then 1 else 0) := by
    conv_lhs => rw [← hp1]
    exact oddCount_succ_last _ _
  have hsplitB : oddCount q (B0 + S * z)
      = oddCount (q - 1) (B0 + S * z)
        + (if T^[q - 1] (B0 + S * z) % 2 = 1 then 1 else 0) := by
    conv_lhs => rw [← hq1]
    exact oddCount_succ_last _ _
  have hsplitC' : oddCount p (Ca + t * (z + 2 ^ (L - 1)))
      = oddCount (p - 1) (Ca + t * z)
        + (if T^[p - 1] (Ca + t * (z + 2 ^ (L - 1))) % 2 = 1 then 1 else 0) := by
    conv_lhs => rw [← hp1]
    rw [oddCount_succ_last, hocC]
  have hsplitB' : oddCount q (B0 + S * (z + 2 ^ (L - 1)))
      = oddCount (q - 1) (B0 + S * z)
        + (if T^[q - 1] (B0 + S * (z + 2 ^ (L - 1))) % 2 = 1 then 1 else 0) := by
    conv_lhs => rw [← hq1]
    rw [oddCount_succ_last, hocB]
  have hpar : T^[p - 1] (Ca + t * z) % 2 = T^[q - 1] (B0 + S * z) % 2 := by
    rw [hflipC] at hsplitC'
    rw [hflipB] at hsplitB'
    have hIC : (if (T^[p - 1] (Ca + t * z)
          + 3 ^ oddCount (p - 1) (Ca + t * z) * u) % 2 = 1 then 1 else 0)
        = 1 - (if T^[p - 1] (Ca + t * z) % 2 = 1 then 1 else 0) := by
      split_ifs <;> omega
    have hIB : (if (T^[q - 1] (B0 + S * z)
          + 3 ^ oddCount (q - 1) (B0 + S * z) * v) % 2 = 1 then 1 else 0)
        = 1 - (if T^[q - 1] (B0 + S * z) % 2 = 1 then 1 else 0) := by
      split_ifs <;> omega
    rw [hIC] at hsplitC'
    rw [hIB] at hsplitB'
    have hdiff_eq : (oddCount p (Ca + t * z) : ℤ)
          - (oddCount q (B0 + S * z) : ℤ)
        = (oddCount p (Ca + t * (z + 2 ^ (L - 1))) : ℤ)
          - (oddCount q (B0 + S * (z + 2 ^ (L - 1))) : ℤ) :=
      hdiff.trans hdiff'.symm
    rw [hsplitC, hsplitB, hsplitC', hsplitB'] at hdiff_eq
    push_cast at hdiff_eq
    have hICle : (if T^[p - 1] (Ca + t * z) % 2 = 1 then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    have hIBle : (if T^[q - 1] (B0 + S * z) % 2 = 1 then 1 else 0) ≤ 1 := by
      split_ifs <;> omega
    by_contra hne
    split_ifs at hdiff_eq <;> omega
  -- Equal outputs, equal parities, hence equal inputs.
  have hT : T (T^[p - 1] (Ca + t * z)) = T (T^[q - 1] (B0 + S * z)) := by
    have hc := hcontact z
    rw [← hp1, Function.iterate_succ_apply'] at hc
    rw [← hq1, Function.iterate_succ_apply'] at hc
    exact hc
  exact eq_of_T_eq_of_parity_eq hpar hT

/-- Iterating the decrement: a contact at clocks `a + L`, `b + L`
is a contact at clocks exactly `a = v₂(t)`, `b = v₂(S)`. -/
theorem contact_at_v2 {Ca t B0 S a b u v : ℕ}
    (ht : t = 2 ^ a * u) (hu : u % 2 = 1)
    (hS : S = 2 ^ b * v) (hv : v % 2 = 1) :
    ∀ L p q, p = a + L → q = b + L →
      (∀ z, T^[p] (Ca + t * z) = T^[q] (B0 + S * z)) →
      ∀ z, T^[a] (Ca + t * z) = T^[b] (B0 + S * z) := by
  intro L
  induction L with
  | zero =>
    intro p q hp hq hcontact z
    rw [show p = a by omega, show q = b by omega] at hcontact
    exact hcontact z
  | succ L ih =>
    intro p q hp hq hcontact z
    have hdec : ∀ w, T^[p - 1] (Ca + t * w) = T^[q - 1] (B0 + S * w) :=
      fun w => decrement ht hu hS hv hp hq (by omega) hcontact w
    exact ih (p - 1) (q - 1) (by omega) (by omega) hdec z

/-- Shield-donor wrapper: slopes `576 * k * M` and `288 * s * M` with
`k * M = 2^a * u`, `s * M = 2^b * v`, `u, v` odd.  Any contact reduces
by simultaneous decrement to clocks at most `a + 6` and `b + 5`
(in the application `a ≤ 13`, `b ≤ 7`, so at most `19` and `12`). -/
theorem shield_contact_reduces {Ca B0 k s M a b u v p q : ℕ}
    (hkM : k * M = 2 ^ a * u) (hu : u % 2 = 1)
    (hsM : s * M = 2 ^ b * v) (hv : v % 2 = 1)
    (hcontact : ∀ z, T^[p] (Ca + (576 * k * M) * z)
      = T^[q] (B0 + (288 * s * M) * z)) :
    ∃ p' q', p' ≤ a + 6 ∧ q' ≤ b + 5 ∧
      ∀ z, T^[p'] (Ca + (576 * k * M) * z)
        = T^[q'] (B0 + (288 * s * M) * z) := by
  have ht : 576 * k * M = 2 ^ (a + 6) * (9 * u) := by
    have hform : 576 * k * M = 64 * 9 * (k * M) := by ring
    rw [hform, hkM, pow_add]; ring
  have hS : 288 * s * M = 2 ^ (b + 5) * (9 * v) := by
    have hform : 288 * s * M = 32 * 9 * (s * M) := by ring
    rw [hform, hsM, pow_add]; ring
  have hu9 : (9 * u) % 2 = 1 := by omega
  have hv9 : (9 * v) % 2 = 1 := by omega
  have hexcess := clock_excess_eq ht hu9 hS hv9 hcontact
  by_cases hcase : a + 6 ≤ p
  · obtain ⟨L, hL⟩ : ∃ L, p = (a + 6) + L := ⟨p - (a + 6), by omega⟩
    have hq : q = (b + 5) + L := by omega
    exact ⟨a + 6, b + 5, le_refl _, le_refl _,
      contact_at_v2 ht hu9 hS hv9 L p q hL hq hcontact⟩
  · exact ⟨p, q, by omega, by omega, hcontact⟩

#print axioms clock_excess_eq
#print axioms decrement
#print axioms contact_at_v2
#print axioms shield_contact_reduces

end AffineContactClockReduction
