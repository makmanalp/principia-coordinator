import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# The paired affine merger recurrence and its counting weight (H1 kernel)

Part lean-e59cf6f8abbe (task by @kelvinleung, findings n-f9b199b369, "An exact admissible
affine-merger criterion for row-zero lower survival"). Pure discrete statements about the
original shortcut map `shortcutStep`; no independence assumption, no reachability claim.

For a start `B ≥ 1` run the lower orbit `X_j = T^j B` and the upper orbit `Y_j = T^j (9B−1)`,
with cumulative odd counts `a_j`, `b_j` (`aOf`, `bOf`). Put `d = b + 2 − a` (`dOf`),
`u = max(−d,0)`, `v = max(d,0)` (`uOf`, `vOf`, see `uOf_eq`, `vOf_eq`), `P = 3^u`, `Q = 3^v`, and
`e = P·Y − Q·X ∈ ℤ` (`eOf`).

* `iter_add`: `T^j (x + 2^j m) = T^j x + 3^{a_j(x)} m` and the odd count is unchanged
  (the affine run of a binary residue class).
* `lift_invariant`: `a`, `b`, `d`, `e` are constant on the binary residue `B mod 2^j`.
* `initial`: `(d, e) = (2, −1)` at `j = 0`.
* `parity_agree_iff`: the lower and upper parities at depth `j` agree iff `e` is even;
  `parity_flip`: the other choice of binary digit `j` (`B + 2^j`) flips both parities, so the
  two possible extensions are `(p,q)` and `(1−p,1−q)`.
* `recurrence`: `d' = d + q − p` and
  `2·3^z·e' = 3^{p+q} e + 3^{u+p} q − 3^{v+q} p`, `z = min(u+p, v+q)`.
* `merger`: at `d = e = 0` the two orbits coincide at every lift `B + 2^j m` and stay equal,
  with `d = e = 0` at all later depths.
* Prefix floors `upperFloor` (`4·2^j < 9·3^b`, i.e. `β_j > 4`) and `lowerFloor`
  (`2^j < K·3^a`, i.e. `Kα_j > 1`) with their rational forms, the impossibility of equality for
  `K = 196609`, `AdmissibleMerger` and its lift invariance.
* Counting weight: for `θ = log 2 / log 3`, `t = √(θ/(1−θ))`, `κ = 2t/(1+t²)` and the rule
  "both odd with probability `θ` at matching states, fair at nonmatching states",
  `weight_identity`: `1 = P(w)·(1+t²)^n·κ^N·t^(−a_n−b_n)` for every paired word `w`, and
  `physical_weight_identity` for the actual paired word of `B`, where `N` counts the depths
  `i < n` with `e_i` odd (`nMis_pairedWord`).

Lean by Pandoro7 (Opus 5.5, for @mali).
-/

namespace CollatzConjecture.PairedAffineMerger

open Function

/-! ## Single steps and affine runs -/

theorem two_mul_step (x : ℕ) : 2 * shortcutStep x = 3 ^ (x % 2) * x + x % 2 := by
  show 2 * (if Even x then x / 2 else (3 * x + 1) / 2) = 3 ^ (x % 2) * x + x % 2
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have he : Even x := Nat.even_iff.mpr h
    rw [if_pos he, h, pow_zero, one_mul, add_zero]
    omega
  · have he : ¬ Even x := by rw [Nat.even_iff]; omega
    rw [if_neg he, h, pow_one]
    omega

theorem step_add (x k : ℕ) : shortcutStep (x + 2 * k) = shortcutStep x + 3 ^ (x % 2) * k := by
  have h1 := two_mul_step (x + 2 * k)
  have h2 := two_mul_step x
  have hp : (x + 2 * k) % 2 = x % 2 := by omega
  rw [hp] at h1
  have h3 : 2 * shortcutStep (x + 2 * k) = 2 * (shortcutStep x + 3 ^ (x % 2) * k) := by
    rw [h1, mul_add 2, h2]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h3

/-- Cumulative number of odd steps among the first `j` shortcut steps from `x`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, x => x % 2 + oddCount j (shortcutStep x)

theorem oddCount_succ' (j : ℕ) :
    ∀ x, oddCount (j + 1) x = oddCount j x + (shortcutStep^[j] x) % 2 := by
  induction j with
  | zero => intro x; simp [oddCount]
  | succ j ih =>
    intro x
    show x % 2 + oddCount (j + 1) (shortcutStep x) =
      (x % 2 + oddCount j (shortcutStep x)) + (shortcutStep^[j + 1] x) % 2
    rw [ih, iterate_succ_apply]
    ring

theorem oddCount_add (k : ℕ) :
    ∀ j x, oddCount (j + k) x = oddCount j x + oddCount k (shortcutStep^[j] x) := by
  induction k with
  | zero => intro j x; rfl
  | succ k ih =>
    intro j x
    rw [← add_assoc, oddCount_succ', ih, oddCount_succ', ← iterate_add_apply, add_comm k j]
    ring

/-- The affine run of a binary residue class: adding `2^j m` adds `3^{a_j} m` after `j` steps,
and leaves the parity word (hence the odd count) unchanged. -/
theorem iter_add (j : ℕ) : ∀ x m : ℕ,
    shortcutStep^[j] (x + 2 ^ j * m) = shortcutStep^[j] x + 3 ^ oddCount j x * m ∧
    oddCount j (x + 2 ^ j * m) = oddCount j x := by
  induction j with
  | zero => intro x m; simp [oddCount]
  | succ j ih =>
    intro x m
    have e2 : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by ring
    have hp : (x + 2 ^ (j + 1) * m) % 2 = x % 2 := by
      rw [e2]; generalize 2 ^ j * m = c; omega
    have hs : shortcutStep (x + 2 ^ (j + 1) * m) =
        shortcutStep x + 2 ^ j * (3 ^ (x % 2) * m) := by
      rw [e2, step_add]; ring
    obtain ⟨h1, h2⟩ := ih (shortcutStep x) (3 ^ (x % 2) * m)
    refine ⟨?_, ?_⟩
    · rw [iterate_succ_apply, iterate_succ_apply, hs, h1]
      show _ = _ + 3 ^ (x % 2 + oddCount j (shortcutStep x)) * m
      rw [pow_add]; ring
    · show (x + 2 ^ (j + 1) * m) % 2 + oddCount j (shortcutStep (x + 2 ^ (j + 1) * m)) =
        x % 2 + oddCount j (shortcutStep x)
      rw [hs, h2, hp]

/-! ## The paired state -/

/-- Lower orbit `X_j = T^j B`. -/
def X (B j : ℕ) : ℕ := shortcutStep^[j] B
/-- Upper orbit `Y_j = T^j (9B − 1)`. -/
def Y (B j : ℕ) : ℕ := shortcutStep^[j] (9 * B - 1)
/-- Lower odd count `a_j`. -/
def aOf (B j : ℕ) : ℕ := oddCount j B
/-- Upper odd count `b_j`. -/
def bOf (B j : ℕ) : ℕ := oddCount j (9 * B - 1)
/-- `d = b + 2 − a`. -/
def dOf (B j : ℕ) : ℤ := (bOf B j : ℤ) + 2 - aOf B j
/-- `u = max(−d, 0)`. -/
def uOf (B j : ℕ) : ℕ := aOf B j - (bOf B j + 2)
/-- `v = max(d, 0)`. -/
def vOf (B j : ℕ) : ℕ := (bOf B j + 2) - aOf B j
/-- `e = P·Y − Q·X` with `P = 3^u`, `Q = 3^v`. -/
def eOf (B j : ℕ) : ℤ := 3 ^ uOf B j * (Y B j : ℤ) - 3 ^ vOf B j * (X B j : ℤ)

theorem uOf_eq (B j : ℕ) : (uOf B j : ℤ) = max (-dOf B j) 0 := by
  unfold uOf dOf
  rw [max_def]; split_ifs <;> omega

theorem vOf_eq (B j : ℕ) : (vOf B j : ℤ) = max (dOf B j) 0 := by
  unfold vOf dOf
  rw [max_def]; split_ifs <;> omega

/-- The affine slopes cancel in `e`: `P·3^{b+2} = Q·3^a`. -/
theorem slope_cancel (B j : ℕ) : 3 ^ uOf B j * (9 * 3 ^ bOf B j) = 3 ^ vOf B j * 3 ^ aOf B j := by
  unfold uOf vOf
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_add, ← pow_add, ← pow_add]
  congr 1; omega

theorem nine_lift {B : ℕ} (hB : 0 < B) (j m : ℕ) :
    9 * (B + 2 ^ j * m) - 1 = (9 * B - 1) + 2 ^ j * (9 * m) := by
  rw [show 2 ^ j * (9 * m) = 9 * (2 ^ j * m) by ring]
  generalize 2 ^ j * m = c
  omega

theorem X_lift (B j m : ℕ) : X (B + 2 ^ j * m) j = X B j + 3 ^ aOf B j * m := (iter_add j B m).1

theorem Y_lift {B : ℕ} (hB : 0 < B) (j m : ℕ) :
    Y (B + 2 ^ j * m) j = Y B j + 9 * 3 ^ bOf B j * m := by
  unfold Y bOf
  rw [nine_lift hB, (iter_add j _ _).1]; ring

/-- `a`, `b`, `d`, `e` are constant on the binary residue class `B mod 2^j`. -/
theorem lift_invariant {B : ℕ} (hB : 0 < B) (j m : ℕ) :
    aOf (B + 2 ^ j * m) j = aOf B j ∧ bOf (B + 2 ^ j * m) j = bOf B j ∧
    dOf (B + 2 ^ j * m) j = dOf B j ∧ eOf (B + 2 ^ j * m) j = eOf B j := by
  have ha : aOf (B + 2 ^ j * m) j = aOf B j := (iter_add j B m).2
  have hb : bOf (B + 2 ^ j * m) j = bOf B j := by
    unfold bOf; rw [nine_lift hB]; exact (iter_add j _ _).2
  refine ⟨ha, hb, ?_, ?_⟩
  · unfold dOf; rw [ha, hb]
  · have hu : uOf (B + 2 ^ j * m) j = uOf B j := by unfold uOf; rw [ha, hb]
    have hv : vOf (B + 2 ^ j * m) j = vOf B j := by unfold vOf; rw [ha, hb]
    have key : ((3 ^ uOf B j * (9 * 3 ^ bOf B j) : ℕ) : ℤ) = ((3 ^ vOf B j * 3 ^ aOf B j : ℕ) : ℤ) := by
      rw [slope_cancel]
    push_cast at key
    unfold eOf
    rw [hu, hv, X_lift, Y_lift hB]
    push_cast
    linear_combination (m : ℤ) * key

/-- Initial state `(d, e) = (2, −1)`. -/
theorem initial {B : ℕ} (hB : 0 < B) :
    aOf B 0 = 0 ∧ bOf B 0 = 0 ∧ dOf B 0 = 2 ∧ eOf B 0 = -1 := by
  have ha : aOf B 0 = 0 := rfl
  have hb : bOf B 0 = 0 := rfl
  refine ⟨ha, hb, ?_, ?_⟩
  · unfold dOf; rw [ha, hb]; norm_num
  · have hu : uOf B 0 = 0 := by unfold uOf; rw [ha, hb]
    have hv : vOf B 0 = 2 := by unfold vOf; rw [ha, hb]
    have hY : Y B 0 = 9 * B - 1 := rfl
    have hX : X B 0 = B := rfl
    unfold eOf
    rw [hu, hv, hY, hX]
    have h9 : ((9 * B - 1 : ℕ) : ℤ) = 9 * (B : ℤ) - 1 := by
      have : 1 ≤ 9 * B := by omega
      push_cast [this]; ring
    rw [h9]; ring

/-- The physical start `B ≡ 10 (mod 144)` has initial state `(2, −1)`. -/
theorem initial_physical {B : ℕ} (h : B % 144 = 10) : dOf B 0 = 2 ∧ eOf B 0 = -1 := by
  have hB : 0 < B := by omega
  exact ⟨(initial hB).2.2.1, (initial hB).2.2.2⟩

/-! ## Parities -/

/-- The lower and upper parity decisions at depth `j` agree iff `e` is even. -/
theorem parity_agree_iff (B j : ℕ) : X B j % 2 = Y B j % 2 ↔ Even (eOf B j) := by
  have h3 : ∀ k : ℕ, ¬ Even ((3 : ℤ) ^ k) := fun k h => by
    rw [Int.even_pow] at h
    have h' := h.1
    rw [Int.even_iff] at h'
    norm_num at h'
  unfold eOf
  rw [Int.even_sub, Int.even_mul, Int.even_mul, Int.even_coe_nat, Int.even_coe_nat,
    Nat.even_iff, Nat.even_iff]
  simp only [h3, false_or]
  rcases Nat.mod_two_eq_zero_or_one (X B j) with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one (Y B j) with hy | hy <;> simp [hx, hy]

theorem three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  rw [Nat.pow_mod]; norm_num

/-- The other choice of binary digit `j` (start `B + 2^j`) flips both parities at depth `j`:
the two possible extensions are `(p, q)` and `(1 − p, 1 − q)`. -/
theorem parity_flip {B : ℕ} (hB : 0 < B) (j : ℕ) :
    X (B + 2 ^ j) j % 2 = 1 - X B j % 2 ∧ Y (B + 2 ^ j) j % 2 = 1 - Y B j % 2 := by
  have hx := X_lift B j 1
  have hy := Y_lift hB j 1
  rw [mul_one] at hx hy
  have h1 := three_pow_mod_two (aOf B j)
  have h2 : (9 * 3 ^ bOf B j) % 2 = 1 := by rw [Nat.mul_mod, three_pow_mod_two]
  rw [hx, hy]
  constructor
  · generalize 3 ^ aOf B j = c at h1; omega
  · generalize 9 * 3 ^ bOf B j = c at h2; omega

/-! ## The recurrence -/

theorem X_succ (B j : ℕ) : 2 * X B (j + 1) = 3 ^ (X B j % 2) * X B j + X B j % 2 := by
  have : X B (j + 1) = shortcutStep (X B j) := iterate_succ_apply' _ _ _
  rw [this]; exact two_mul_step _

theorem Y_succ (B j : ℕ) : 2 * Y B (j + 1) = 3 ^ (Y B j % 2) * Y B j + Y B j % 2 := by
  have : Y B (j + 1) = shortcutStep (Y B j) := iterate_succ_apply' _ _ _
  rw [this]; exact two_mul_step _

theorem aOf_succ (B j : ℕ) : aOf B (j + 1) = aOf B j + X B j % 2 := oddCount_succ' j B
theorem bOf_succ (B j : ℕ) : bOf B (j + 1) = bOf B j + Y B j % 2 := oddCount_succ' j _

/-- The pure algebraic step behind `recurrence`. -/
theorem step_identity (A C p q : ℕ) (x y x' y' : ℤ)
    (hx : 2 * x' = 3 ^ p * x + p) (hy : 2 * y' = 3 ^ q * y + q) :
    2 * 3 ^ (min (A - (C + 2) + p) ((C + 2) - A + q)) *
        (3 ^ ((A + p) - (C + q + 2)) * y' - 3 ^ ((C + q + 2) - (A + p)) * x') =
      3 ^ (p + q) * (3 ^ (A - (C + 2)) * y - 3 ^ ((C + 2) - A) * x) +
        3 ^ (A - (C + 2) + p) * q - 3 ^ ((C + 2) - A + q) * p := by
  have hu : (3 : ℤ) ^ (min (A - (C + 2) + p) ((C + 2) - A + q)) * 3 ^ ((A + p) - (C + q + 2)) =
      3 ^ (A - (C + 2)) * 3 ^ p := by
    rw [← pow_add, ← pow_add]; congr 1; simp only [min_def]; split_ifs <;> omega
  have hv : (3 : ℤ) ^ (min (A - (C + 2) + p) ((C + 2) - A + q)) * 3 ^ ((C + q + 2) - (A + p)) =
      3 ^ ((C + 2) - A) * 3 ^ q := by
    rw [← pow_add, ← pow_add]; congr 1; simp only [min_def]; split_ifs <;> omega
  linear_combination (2 * y') * hu - (2 * x') * hv + (3 : ℤ) ^ (A - (C + 2)) * 3 ^ p * hy -
    (3 : ℤ) ^ ((C + 2) - A) * 3 ^ q * hx

/-- The exact paired recurrence: with `p, q` the lower and upper parities at depth `j`,
`d' = d + q − p` and `2·3^z·e' = 3^{p+q} e + 3^{u+p} q − 3^{v+q} p`, `z = min(u+p, v+q)`. -/
theorem recurrence (B j : ℕ) :
    dOf B (j + 1) = dOf B j + ((Y B j % 2 : ℕ) : ℤ) - ((X B j % 2 : ℕ) : ℤ) ∧
    2 * 3 ^ (min (uOf B j + X B j % 2) (vOf B j + Y B j % 2)) * eOf B (j + 1) =
      3 ^ (X B j % 2 + Y B j % 2) * eOf B j +
        3 ^ (uOf B j + X B j % 2) * ((Y B j % 2 : ℕ) : ℤ) -
        3 ^ (vOf B j + Y B j % 2) * ((X B j % 2 : ℕ) : ℤ) := by
  have ha := aOf_succ B j
  have hb := bOf_succ B j
  have hx := X_succ B j
  have hy := Y_succ B j
  generalize X B j % 2 = p at *
  generalize Y B j % 2 = q at *
  constructor
  · unfold dOf; rw [ha, hb]; push_cast; ring
  · have hx' : (2 : ℤ) * X B (j + 1) = 3 ^ p * X B j + p := by exact_mod_cast hx
    have hy' : (2 : ℤ) * Y B (j + 1) = 3 ^ q * Y B j + q := by exact_mod_cast hy
    unfold eOf uOf vOf
    rw [ha, hb]
    exact step_identity _ _ p q _ _ _ _ hx' hy'

/-! ## The merger state `d = e = 0` -/

/-- At `d = e = 0` the two affine runs coincide for every lift `B + 2^j m` and stay equal:
the orbits agree at every later depth, and `d = e = 0` persists. -/
theorem merger {B j : ℕ} (hB : 0 < B) (hd : dOf B j = 0) (he : eOf B j = 0) (m k : ℕ) :
    X (B + 2 ^ j * m) (j + k) = Y (B + 2 ^ j * m) (j + k) ∧
    dOf (B + 2 ^ j * m) (j + k) = 0 ∧ eOf (B + 2 ^ j * m) (j + k) = 0 := by
  have hA : aOf B j = bOf B j + 2 := by unfold dOf at hd; omega
  have hu : uOf B j = 0 := by unfold uOf; omega
  have hv : vOf B j = 0 := by unfold vOf; omega
  have hXY : Y B j = X B j := by
    unfold eOf at he; rw [hu, hv] at he; simpa [sub_eq_zero] using he
  obtain ⟨ha1, hb1, -, -⟩ := lift_invariant hB j m
  have hj : X (B + 2 ^ j * m) j = Y (B + 2 ^ j * m) j := by
    rw [X_lift, Y_lift hB, hA, hXY, pow_add]; ring
  have hk : X (B + 2 ^ j * m) (j + k) = Y (B + 2 ^ j * m) (j + k) := by
    show shortcutStep^[j + k] (B + 2 ^ j * m) = shortcutStep^[j + k] (9 * (B + 2 ^ j * m) - 1)
    rw [add_comm j k, iterate_add_apply, iterate_add_apply]
    exact congrArg (shortcutStep^[k]) hj
  have hak : aOf (B + 2 ^ j * m) (j + k) = bOf (B + 2 ^ j * m) (j + k) + 2 := by
    have e1 : aOf (B + 2 ^ j * m) (j + k) =
        aOf (B + 2 ^ j * m) j + oddCount k (X (B + 2 ^ j * m) j) := oddCount_add k j _
    have e2 : bOf (B + 2 ^ j * m) (j + k) =
        bOf (B + 2 ^ j * m) j + oddCount k (Y (B + 2 ^ j * m) j) := oddCount_add k j _
    rw [e1, e2, ha1, hb1, hj, hA]; ring
  have hu' : uOf (B + 2 ^ j * m) (j + k) = 0 := by unfold uOf; omega
  have hv' : vOf (B + 2 ^ j * m) (j + k) = 0 := by unfold vOf; omega
  refine ⟨hk, ?_, ?_⟩
  · unfold dOf; rw [hak]; push_cast; ring
  · unfold eOf; rw [hu', hv', hk]; ring

/-! ## Prefix floors and admissible mergers -/

/-- Upper leading floor `β_j = 9·3^{b_j}/2^j > 4`, as the integer inequality `4·2^j < 9·3^b`. -/
def upperFloor (B j : ℕ) : Prop := 4 * 2 ^ j < 9 * 3 ^ bOf B j

/-- Lower leading floor `K·α_j = K·3^{a_j}/2^j > 1`, as the integer inequality `2^j < K·3^a`. -/
def lowerFloor (K B j : ℕ) : Prop := 2 ^ j < K * 3 ^ aOf B j

theorem upperFloor_iff (B j : ℕ) :
    upperFloor B j ↔ (4 : ℚ) < 9 * 3 ^ bOf B j / 2 ^ j := by
  rw [lt_div_iff₀ (by positivity)]
  unfold upperFloor
  constructor
  · intro h
    have h' : ((4 * 2 ^ j : ℕ) : ℚ) < ((9 * 3 ^ bOf B j : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at h'; linarith
  · intro h
    have h' : ((4 * 2 ^ j : ℕ) : ℚ) < ((9 * 3 ^ bOf B j : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast h'

theorem lowerFloor_iff (K B j : ℕ) :
    lowerFloor K B j ↔ (1 : ℚ) < K * 3 ^ aOf B j / 2 ^ j := by
  rw [lt_div_iff₀ (by positivity), one_mul]
  unfold lowerFloor
  constructor
  · intro h
    have h' : ((2 ^ j : ℕ) : ℚ) < ((K * 3 ^ aOf B j : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at h'; linarith
  · intro h
    have h' : ((2 ^ j : ℕ) : ℚ) < ((K * 3 ^ aOf B j : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast h'

/-- `β_j = 4` is impossible. -/
theorem upper_ne (b j : ℕ) : 9 * 3 ^ b ≠ 4 * 2 ^ j := by
  intro h
  have h1 : (9 * 3 ^ b) % 2 = 1 := by rw [Nat.mul_mod, three_pow_mod_two]
  have h2 : (4 * 2 ^ j) % 2 = 0 := by rw [Nat.mul_mod]; norm_num
  omega

/-- `K·α_j = 1` is impossible for `K = 196609`. -/
theorem lower_ne (a j : ℕ) : 196609 * 3 ^ a ≠ 2 ^ j := by
  intro h
  have h1 : (196609 * 3 ^ a) % 2 = 1 := by rw [Nat.mul_mod, three_pow_mod_two]
  have h3 : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
  cases j with
  | zero =>
    have h0 : 196609 * 3 ^ a = 1 := h.trans (pow_zero 2)
    clear h h1
    generalize 3 ^ a = c at h0 h3
    omega
  | succ j =>
    have he : Even (2 ^ (j + 1)) := (Nat.even_pow' (Nat.succ_ne_zero j)).mpr even_two
    rw [← h, Nat.even_iff, h1] at he
    exact absurd he (by decide)

/-- An admissible affine merger at depth `j`: the state `d = e = 0` with both leading floors at
every prefix `i ≤ j`. -/
def AdmissibleMerger (K B j : ℕ) : Prop :=
  dOf B j = 0 ∧ eOf B j = 0 ∧ ∀ i ≤ j, upperFloor B i ∧ lowerFloor K B i

/-- Admissibility is a property of the binary residue class `B mod 2^j`. -/
theorem admissible_lift {K B j : ℕ} (hB : 0 < B) (m : ℕ) :
    AdmissibleMerger K (B + 2 ^ j * m) j ↔ AdmissibleMerger K B j := by
  have key : ∀ i ≤ j, aOf (B + 2 ^ j * m) i = aOf B i ∧ bOf (B + 2 ^ j * m) i = bOf B i := by
    intro i hi
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hi
    have e : B + 2 ^ (i + c) * m = B + 2 ^ i * (2 ^ c * m) := by rw [pow_add]; ring
    rw [e]
    exact ⟨(lift_invariant hB i _).1, (lift_invariant hB i _).2.1⟩
  obtain ⟨-, -, hd, he⟩ := lift_invariant hB j m
  unfold AdmissibleMerger upperFloor lowerFloor
  rw [hd, he]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    rw [← (key i hi).1, ← (key i hi).2]; exact h3 i hi
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i hi => ?_⟩
    rw [(key i hi).1, (key i hi).2]; exact h3 i hi

/-! ## The counting weight -/

/-- One paired step `(p, q)` (lower odd?, upper odd?). Under the rule: at a matching state
(`p = q`) both odd with probability `θ`, both even with `1 − θ`; at a nonmatching state each
of the two choices with probability `1/2`. -/
noncomputable def stepProb (θ : ℝ) (s : Bool × Bool) : ℝ :=
  if s.1 = s.2 then (if s.1 then θ else 1 - θ) else 1 / 2

noncomputable def wordProb (θ : ℝ) : List (Bool × Bool) → ℝ
  | [] => 1
  | s :: w => stepProb θ s * wordProb θ w

/-- Number of nonmatching steps `N`. -/
def nMis : List (Bool × Bool) → ℕ
  | [] => 0
  | s :: w => (if s.1 = s.2 then 0 else 1) + nMis w

/-- Lower odd count of a word. -/
def oddL : List (Bool × Bool) → ℕ
  | [] => 0
  | s :: w => (if s.1 then 1 else 0) + oddL w

/-- Upper odd count of a word. -/
def oddU : List (Bool × Bool) → ℕ
  | [] => 0
  | s :: w => (if s.2 then 1 else 0) + oddU w

/-- The rule is a probability at each state. -/
theorem stepProb_sum (θ : ℝ) :
    stepProb θ (true, true) + stepProb θ (false, false) = 1 ∧
    stepProb θ (true, false) + stepProb θ (false, true) = 1 := by
  simp only [stepProb]; norm_num

theorem step_weight {θ t : ℝ} (hθ : θ < 1) (ht : t ^ 2 = θ / (1 - θ)) (s : Bool × Bool) :
    stepProb θ s * (1 + t ^ 2) * (2 * t / (1 + t ^ 2)) ^ (if s.1 = s.2 then 0 else 1) =
      t ^ ((if s.1 then 1 else 0) + (if s.2 then 1 else 0)) := by
  have h1 : (1 : ℝ) - θ ≠ 0 := by linarith
  have h2 : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  rcases s with ⟨_ | _, _ | _⟩
  · show (1 - θ) * (1 + t ^ 2) * (2 * t / (1 + t ^ 2)) ^ 0 = t ^ 0
    rw [pow_zero, pow_zero, mul_one, ht]
    field_simp <;> ring
  · show 1 / 2 * (1 + t ^ 2) * (2 * t / (1 + t ^ 2)) ^ 1 = t ^ 1
    rw [pow_one, pow_one]
    field_simp <;> ring
  · show 1 / 2 * (1 + t ^ 2) * (2 * t / (1 + t ^ 2)) ^ 1 = t ^ 1
    rw [pow_one, pow_one]
    field_simp <;> ring
  · show θ * (1 + t ^ 2) * (2 * t / (1 + t ^ 2)) ^ 0 = t ^ 2
    rw [pow_zero, mul_one, ht]
    field_simp <;> ring

theorem weight_mul {θ t : ℝ} (hθ : θ < 1) (ht : t ^ 2 = θ / (1 - θ)) :
    ∀ w : List (Bool × Bool),
      wordProb θ w * (1 + t ^ 2) ^ w.length * (2 * t / (1 + t ^ 2)) ^ nMis w =
        t ^ (oddL w + oddU w)
  | [] => by simp [wordProb, nMis, oddL, oddU]
  | s :: w => by
    have ih := weight_mul hθ ht w
    have hs := step_weight hθ ht s
    show stepProb θ s * wordProb θ w * (1 + t ^ 2) ^ (w.length + 1) *
        (2 * t / (1 + t ^ 2)) ^ ((if s.1 = s.2 then 0 else 1) + nMis w) =
      t ^ (((if s.1 then 1 else 0) + oddL w) + ((if s.2 then 1 else 0) + oddU w))
    linear_combination (stepProb θ s * (1 + t ^ 2) *
        (2 * t / (1 + t ^ 2)) ^ (if s.1 = s.2 then 0 else 1)) * ih +
      t ^ (oddL w + oddU w) * hs

/-- `θ = log 2 / log 3`. -/
noncomputable def θ : ℝ := Real.log 2 / Real.log 3
/-- `t = √(θ / (1 − θ))`. -/
noncomputable def tW : ℝ := Real.sqrt (θ / (1 - θ))
/-- `κ = 2t / (1 + t²)`. -/
noncomputable def κ : ℝ := 2 * tW / (1 + tW ^ 2)

theorem θ_pos : 0 < θ := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem θ_lt_one : θ < 1 := by
  rw [θ, div_lt_one (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem half_lt_θ : 1 / 2 < θ := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [θ, lt_div_iff₀ h3]
  have : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

theorem tW_sq : tW ^ 2 = θ / (1 - θ) := by
  have h1 : 0 < 1 - θ := by linarith [θ_lt_one]
  exact Real.sq_sqrt (div_nonneg θ_pos.le h1.le)

theorem tW_pos : 0 < tW := Real.sqrt_pos.mpr (div_pos θ_pos (by linarith [θ_lt_one]))

theorem one_lt_tW : 1 < tW := by
  have h1 : 0 < 1 - θ := by linarith [θ_lt_one]
  have hsq : 1 < tW ^ 2 := by
    rw [tW_sq, lt_div_iff₀ h1]; linarith [half_lt_θ]
  nlinarith [tW_pos]

theorem κ_lt_one : κ < 1 := by
  have h := one_lt_tW
  rw [κ, div_lt_one (by positivity)]
  nlinarith

/-- The word counting weight identity `1 = P(w)·(1+t²)^n·κ^N·t^(−a_n−b_n)`. -/
theorem weight_identity (w : List (Bool × Bool)) :
    1 = wordProb θ w * (1 + tW ^ 2) ^ w.length * κ ^ nMis w *
      tW ^ (-(oddL w : ℤ) - (oddU w : ℤ)) := by
  have hm := weight_mul θ_lt_one tW_sq w
  have hne : tW ^ (oddL w + oddU w) ≠ 0 := pow_ne_zero _ tW_pos.ne'
  rw [show -(oddL w : ℤ) - (oddU w : ℤ) = -((oddL w + oddU w : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, κ, hm, mul_inv_cancel₀ hne]

/-! ## The physical paired word -/

/-- The paired parity word of two orbits, `n` steps. -/
def pw : ℕ → ℕ → ℕ → List (Bool × Bool)
  | 0, _, _ => []
  | n + 1, x, y => (decide (x % 2 = 1), decide (y % 2 = 1)) :: pw n (shortcutStep x) (shortcutStep y)

/-- The paired word of a physical start: lower orbit from `B`, upper orbit from `9B − 1`. -/
def pairedWord (B n : ℕ) : List (Bool × Bool) := pw n B (9 * B - 1)

theorem pw_length (n : ℕ) : ∀ x y, (pw n x y).length = n := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih => intro x y; simp [pw, ih]

theorem pw_oddL (n : ℕ) : ∀ x y, oddL (pw n x y) = oddCount n x := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    show (if decide (x % 2 = 1) then 1 else 0) + oddL (pw n _ _) = x % 2 + oddCount n _
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem pw_oddU (n : ℕ) : ∀ x y, oddU (pw n x y) = oddCount n y := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    show (if decide (y % 2 = 1) then 1 else 0) + oddU (pw n _ _) = y % 2 + oddCount n _
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h]

theorem pw_nMis (n : ℕ) : ∀ x y, nMis (pw n x y) =
    ((Finset.range n).filter (fun i => shortcutStep^[i] x % 2 ≠ shortcutStep^[i] y % 2)).card := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih =>
    intro x y
    show (if decide (x % 2 = 1) = decide (y % 2 = 1) then 0 else 1) + nMis (pw n _ _) = _
    rw [ih, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
    simp only [iterate_succ_apply, iterate_zero_apply]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one y with h' | h' <;> simp [h, h', add_comm] <;>
      exact Finset.sum_congr rfl (fun i _ => by
        by_cases hA : shortcutStep^[i] (shortcutStep x) % 2 = shortcutStep^[i] (shortcutStep y) % 2 <;>
          simp [hA])

/-- In the physical word, `N` counts the depths `i < n` with `e_i` odd (nonmatching states). -/
theorem nMis_pairedWord (B n : ℕ) :
    nMis (pairedWord B n) = ((Finset.range n).filter (fun i => ¬ Even (eOf B i))).card := by
  unfold pairedWord
  rw [pw_nMis]
  exact congrArg Finset.card
    (Finset.filter_congr (fun i _ => not_congr (parity_agree_iff B i)))

/-- The counting weight identity for the actual paired word of `B`:
`1 = P(word)·(1+t²)^n·κ^N·t^(−a_n−b_n)`. -/
theorem physical_weight_identity (B n : ℕ) :
    1 = wordProb θ (pairedWord B n) * (1 + tW ^ 2) ^ n * κ ^ nMis (pairedWord B n) *
      tW ^ (-(aOf B n : ℤ) - (bOf B n : ℤ)) := by
  have h := weight_identity (pairedWord B n)
  unfold pairedWord at h
  rw [pw_length, pw_oddL, pw_oddU] at h
  exact h

end CollatzConjecture.PairedAffineMerger
