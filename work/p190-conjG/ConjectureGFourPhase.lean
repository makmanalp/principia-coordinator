import Mathlib

/-!
# Conjecture G: 4-phase optimality under (C_g), all gaps

Paper proof: @jackrichardson, n-5fcfae26de (context: n-fd7eeb0219).

Letters `(q, bad) : Bool × Bool` act on `ℚ` by
`step γ q bad x = ((if q then 3 else 1) * x + (if bad then -2 else γ)) / 2`,
and a word is applied left to right from `0`.  With `r` bad letters, `k` letters with `q = true`
and `h = length - r` good letters, the condition `(C_g)`: `γ (2^(h-k) - 1) ≥ 2 (1 - 2^(-r))`
implies that some 4-phase word `B0^(r-b1) G0^(h-(k-b1)) G1^(k-b1) B1^b1` has value at least
the value of the given word (`conjectureG`).

Proof structure (follows n-5fcfae26de, with the `k = 1` base case done by closed forms):
* the run of a word is affine in its start with slope `∏ (a_l / 2) > 0` (`run_affine`);
* adjacent swaps (`swap_*`), bubbling a letter through a block (`bubble_right`, `bubble_left`),
  sorting a `{B0, G0}` word (`sort01`), the block move for `G0^j` (`block_move`);
* `k = 0` (`K0_concl`) and `k = 1` (`K1_bound`, via `algG1`, `algB1`);
* `k ≥ 2`: strong induction on length, by the last non-`G0` letter (`main_k2`).
-/

namespace CollatzConjecture.ConjectureGFourPhase

/-- One letter step. -/
def step (γ : ℚ) (q bad : Bool) (x : ℚ) : ℚ :=
  ((if q then 3 else 1) * x + (if bad then -2 else γ)) / 2

/-- Value of a word, applied left to right from `0`. -/
def eval (γ : ℚ) (w : List (Bool × Bool)) : ℚ :=
  w.foldl (fun x l => step γ l.1 l.2 x) 0

/-- Value of the 4-phase word `B0^b0 G0^g0 G1^g1 B1^b1`. -/
def fourPhase (γ : ℚ) (b0 g0 g1 b1 : ℕ) : ℚ :=
  eval γ (List.replicate b0 (false, true) ++ List.replicate g0 (false, false) ++
    List.replicate g1 (true, false) ++ List.replicate b1 (true, true))

/-- Run of a word from a start `x`. -/
def run (γ x : ℚ) (w : List (Bool × Bool)) : ℚ :=
  w.foldl (fun x l => step γ l.1 l.2 x) x

/-- Number of bad letters. -/
def Rc (w : List (Bool × Bool)) : ℕ := (w.filter (·.2)).length

/-- Number of letters with `q = true`. -/
def Kc (w : List (Bool × Bool)) : ℕ := (w.filter (·.1)).length

/-- The conclusion of Conjecture G for counts `(r, k, h)`. -/
def Concl (γ : ℚ) (r k h : ℕ) (w : List (Bool × Bool)) : Prop :=
  ∃ b1 ≤ min r k, eval γ w ≤ fourPhase γ (r - b1) (h - (k - b1)) (k - b1) b1

/-- The 4-phase word. -/
def word (b0 g0 g1 b1 : ℕ) : List (Bool × Bool) :=
  List.replicate b0 (false, true) ++ List.replicate g0 (false, false) ++
    List.replicate g1 (true, false) ++ List.replicate b1 (true, true)

/-- Slope of the affine map of a word. -/
def slope (w : List (Bool × Bool)) : ℚ :=
  (w.map (fun l : Bool × Bool => (if l.1 then (3:ℚ) else 1) / 2)).prod

/-! ## Basic run lemmas -/

theorem eval_eq_run (γ : ℚ) (w : List (Bool × Bool)) : eval γ w = run γ 0 w := rfl

theorem fourPhase_eq_run (γ : ℚ) (b0 g0 g1 b1 : ℕ) :
    fourPhase γ b0 g0 g1 b1 = run γ 0 (word b0 g0 g1 b1) := rfl

theorem run_cons (γ x : ℚ) (l : Bool × Bool) (w : List (Bool × Bool)) :
    run γ x (l :: w) = run γ (step γ l.1 l.2 x) w := rfl

theorem run_append (γ x : ℚ) (u v : List (Bool × Bool)) :
    run γ x (u ++ v) = run γ (run γ x u) v := by
  unfold run
  rw [List.foldl_append]

theorem run_word (γ x : ℚ) (b0 g0 g1 b1 : ℕ) :
    run γ x (word b0 g0 g1 b1) =
      run γ (run γ (run γ (run γ x (List.replicate b0 (false, true)))
        (List.replicate g0 (false, false))) (List.replicate g1 (true, false)))
        (List.replicate b1 (true, true)) := by
  unfold word
  rw [run_append, run_append, run_append]

theorem step_B0 (γ x : ℚ) : step γ false true x = (x - 2) / 2 := by
  first
  | (simp [step]; done)
  | (simp [step]; ring)
  | (norm_num [step]; ring)

theorem step_G0 (γ x : ℚ) : step γ false false x = (x + γ) / 2 := by
  first
  | (simp [step]; done)
  | (simp [step]; ring)
  | (norm_num [step]; ring)

theorem step_G1 (γ x : ℚ) : step γ true false x = (3 * x + γ) / 2 := by
  first
  | (simp [step]; done)
  | (simp [step]; ring)
  | (norm_num [step]; ring)

theorem step_B1 (γ x : ℚ) : step γ true true x = (3 * x - 2) / 2 := by
  first
  | (simp [step]; done)
  | (simp [step]; ring)
  | (norm_num [step]; ring)

/-! ## Affine form and monotonicity -/

theorem slope_cons (l : Bool × Bool) (w : List (Bool × Bool)) :
    slope (l :: w) = (if l.1 then (3:ℚ) else 1) / 2 * slope w := by
  unfold slope
  rw [List.map_cons, List.prod_cons]

theorem slope_pos (w : List (Bool × Bool)) : 0 < slope w := by
  induction w with
  | nil => unfold slope; simp
  | cons l w ih =>
    rw [slope_cons]
    apply mul_pos ?_ ih
    split <;> norm_num

theorem run_affine (γ : ℚ) (w : List (Bool × Bool)) :
    ∀ x : ℚ, run γ x w = slope w * x + run γ 0 w := by
  induction w with
  | nil => intro x; simp [run, slope]
  | cons l w ih =>
    intro x
    rw [run_cons, run_cons, ih (step γ l.1 l.2 x), ih (step γ l.1 l.2 0), slope_cons]
    unfold step
    ring

theorem run_mono (γ : ℚ) (w : List (Bool × Bool)) {x y : ℚ} (h : x ≤ y) :
    run γ x w ≤ run γ y w := by
  rw [run_affine γ w x, run_affine γ w y]
  have := slope_pos w
  nlinarith

/-! ## Swaps and bubbling -/

theorem swap_G1_G0 (γ : ℚ) (hγ : 0 < γ) :
    ∀ x : ℚ, run γ x [(true, false), (false, false)] ≤ run γ x [(false, false), (true, false)] := by
  intro x
  show step γ false false (step γ true false x) ≤ step γ true false (step γ false false x)
  simp only [step_G0, step_G1]
  linarith

theorem swap_G0_B0 (γ : ℚ) (hγ : 0 < γ) :
    ∀ x : ℚ, run γ x [(false, false), (false, true)] ≤ run γ x [(false, true), (false, false)] := by
  intro x
  show step γ false true (step γ false false x) ≤ step γ false false (step γ false true x)
  simp only [step_G0, step_B0]
  linarith

theorem swap_B1_G1 (γ : ℚ) (hγ : 0 < γ) :
    ∀ x : ℚ, run γ x [(true, true), (true, false)] ≤ run γ x [(true, false), (true, true)] := by
  intro x
  show step γ true false (step γ true true x) ≤ step γ true true (step γ true false x)
  simp only [step_G1, step_B1]
  linarith

/-- Move a letter `l` right through a block `m^n`, when `m l` beats `l m`. -/
theorem bubble_right (γ : ℚ) (l m : Bool × Bool) (h : ∀ x, run γ x [l, m] ≤ run γ x [m, l]) :
    ∀ (n : ℕ) (x : ℚ), run γ x (l :: List.replicate n m) ≤ run γ x (List.replicate n m ++ [l]) := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [List.replicate_succ]
    calc run γ x (l :: m :: List.replicate n m)
        = run γ (run γ x [l, m]) (List.replicate n m) := rfl
      _ ≤ run γ (run γ x [m, l]) (List.replicate n m) := run_mono _ _ (h x)
      _ = run γ (step γ m.1 m.2 x) (l :: List.replicate n m) := rfl
      _ ≤ run γ (step γ m.1 m.2 x) (List.replicate n m ++ [l]) := ih _
      _ = run γ x ((m :: List.replicate n m) ++ [l]) := rfl

/-- Move a letter `l` left through a block `m^n`, when `l m` beats `m l`. -/
theorem bubble_left (γ : ℚ) (l m : Bool × Bool) (h : ∀ x, run γ x [m, l] ≤ run γ x [l, m]) :
    ∀ (n : ℕ) (x : ℚ), run γ x (List.replicate n m ++ [l]) ≤ run γ x (l :: List.replicate n m) := by
  intro n
  induction n with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    rw [List.replicate_succ]
    calc run γ x ((m :: List.replicate n m) ++ [l])
        = run γ (step γ m.1 m.2 x) (List.replicate n m ++ [l]) := rfl
      _ ≤ run γ (step γ m.1 m.2 x) (l :: List.replicate n m) := ih _
      _ = run γ (run γ x [m, l]) (List.replicate n m) := rfl
      _ ≤ run γ (run γ x [l, m]) (List.replicate n m) := run_mono _ _ (h x)
      _ = run γ x (l :: m :: List.replicate n m) := rfl

theorem rep_succ' {α : Type} (n : ℕ) (a : α) :
    List.replicate (n + 1) a = List.replicate n a ++ [a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show a :: List.replicate (n + 1) a = (a :: List.replicate n a) ++ [a]
    exact congrArg (a :: ·) ih

/-! ## Closed forms -/

theorem two_pow_ge_one (n : ℕ) : (1:ℚ) ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; linarith

theorem inv_two_pow_pos (n : ℕ) : 0 < ((2:ℚ) ^ n)⁻¹ := by positivity

theorem inv_two_pow_le_one (n : ℕ) : ((2:ℚ) ^ n)⁻¹ ≤ 1 := by
  have h1 := two_pow_ge_one n
  have h2 : ((2:ℚ) ^ n)⁻¹ * 2 ^ n = 1 := inv_mul_cancel₀ (by positivity)
  have h3 := inv_two_pow_pos n
  nlinarith [mul_nonneg h3.le (sub_nonneg.2 h1)]

theorem inv_two_pow_succ_le (n : ℕ) : ((2:ℚ) ^ (n + 1))⁻¹ ≤ 1 / 2 := by
  have h1 : (2:ℚ) ≤ 2 ^ (n + 1) := by
    have := two_pow_ge_one n
    rw [pow_succ]
    linarith
  have h2 : ((2:ℚ) ^ (n + 1))⁻¹ * 2 ^ (n + 1) = 1 := inv_mul_cancel₀ (by positivity)
  have h3 := inv_two_pow_pos (n + 1)
  nlinarith [mul_nonneg h3.le (sub_nonneg.2 h1)]

theorem inv_two_pow_cases (n : ℕ) : ((2:ℚ) ^ n)⁻¹ = 1 ∨ ((2:ℚ) ^ n)⁻¹ ≤ 1 / 2 := by
  cases n with
  | zero => left; simp
  | succ n => right; exact inv_two_pow_succ_le n

theorem run_rep_B0 (γ : ℚ) (n : ℕ) :
    ∀ x : ℚ, run γ x (List.replicate n (false, true)) = -2 + (x + 2) * ((2:ℚ) ^ n)⁻¹ := by
  induction n with
  | zero =>
    intro x
    first
    | (simp [run]; done)
    | (simp [run]; ring)
  | succ n ih =>
    intro x
    rw [List.replicate_succ, run_cons, ih]
    simp only [step_B0]
    rw [pow_succ, mul_inv]
    ring

theorem run_rep_G0 (γ : ℚ) (n : ℕ) :
    ∀ x : ℚ, run γ x (List.replicate n (false, false)) = γ + (x - γ) * ((2:ℚ) ^ n)⁻¹ := by
  induction n with
  | zero =>
    intro x
    first
    | (simp [run]; done)
    | (simp [run]; ring)
  | succ n ih =>
    intro x
    rw [List.replicate_succ, run_cons, ih]
    simp only [step_G0]
    rw [pow_succ, mul_inv]
    ring

theorem run_rep_G1_ge (γ : ℚ) (hγ : 0 < γ) (n : ℕ) :
    ∀ x : ℚ, -γ ≤ x → x ≤ run γ x (List.replicate n (true, false)) := by
  induction n with
  | zero => intro x _; simp [run]
  | succ n ih =>
    intro x hx
    rw [List.replicate_succ, run_cons]
    simp only [step_G1]
    have h1 : -γ ≤ (3 * x + γ) / 2 := by linarith
    have h2 := ih _ h1
    linarith

theorem run_sorted (γ x : ℚ) (a b : ℕ) :
    run γ x (List.replicate a (false, true) ++ List.replicate b (false, false)) =
      γ + (-2 + (x + 2) * ((2:ℚ) ^ a)⁻¹ - γ) * ((2:ℚ) ^ b)⁻¹ := by
  rw [run_append, run_rep_B0, run_rep_G0]

theorem fp_one (γ : ℚ) (R G : ℕ) :
    fourPhase γ R G 1 0 =
      (3 * (γ + (-2 + (0 + 2) * ((2:ℚ) ^ R)⁻¹ - γ) * ((2:ℚ) ^ G)⁻¹) + γ) / 2 := by
  rw [fourPhase_eq_run, run_word]
  show step γ true false (run γ (run γ 0 (List.replicate R (false, true)))
    (List.replicate G (false, false))) = _
  rw [step_G1, run_rep_B0, run_rep_G0]

theorem fourPhase_g1b1_zero (γ : ℚ) (b0 g0 : ℕ) :
    fourPhase γ b0 g0 0 0 =
      run γ (run γ 0 (List.replicate b0 (false, true))) (List.replicate g0 (false, false)) := by
  rw [fourPhase_eq_run, run_word]
  rfl

theorem slope_append (u v : List (Bool × Bool)) : slope (u ++ v) = slope u * slope v := by
  unfold slope
  rw [List.map_append, List.prod_append]

theorem slope_rep (n : ℕ) (l : Bool × Bool) :
    slope (List.replicate n l) = ((if l.1 then (3:ℚ) else 1) / 2) ^ n := by
  unfold slope
  rw [List.map_replicate, List.prod_replicate]

theorem slope_word (b0 g0 g1 b1 : ℕ) :
    slope (word b0 g0 g1 b1) = (1 / 2 : ℚ) ^ (b0 + g0) * (3 / 2 : ℚ) ^ (g1 + b1) := by
  unfold word
  rw [slope_append, slope_append, slope_append, slope_rep, slope_rep, slope_rep, slope_rep,
    pow_add, pow_add]
  first
  | (norm_num; done)
  | (norm_num; ring)
  | (simp; ring)

/-! ## Conditions -/

theorem cond_conv (γ : ℚ) (g r : ℕ) (hC : γ * (2 ^ g - 1) ≥ 2 * (1 - 1 / 2 ^ r)) :
    γ * (1 - ((2:ℚ) ^ g)⁻¹) ≥ ((2:ℚ) ^ g)⁻¹ * (2 * (1 - ((2:ℚ) ^ r)⁻¹)) := by
  have hE : (0:ℚ) < 2 ^ g := by positivity
  have h1 : ((2:ℚ) ^ g)⁻¹ * 2 ^ g = 1 := inv_mul_cancel₀ hE.ne'
  have h2 : γ * (((2:ℚ) ^ g)⁻¹ * 2 ^ g) = γ := by rw [h1, mul_one]
  rw [one_div] at hC
  have h3 := mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hE.le)
  nlinarith

theorem cond_B0 (γ : ℚ) (g r : ℕ) (hC : γ * (2 ^ g - 1) ≥ 2 * (1 - 1 / 2 ^ (r + 1))) :
    γ * (2 ^ g - 1) ≥ 2 * (1 - 1 / 2 ^ r) := by
  have h1 : (1:ℚ) / 2 ^ (r + 1) = (1 / 2 ^ r) / 2 := by rw [pow_succ, div_div]
  have h2 : (0:ℚ) < 1 / 2 ^ r := by positivity
  rw [h1] at hC
  linarith

theorem cond_B1 (γ : ℚ) (hγ : 0 < γ) (g r : ℕ)
    (hC : γ * (2 ^ g - 1) ≥ 2 * (1 - 1 / 2 ^ (r + 1))) :
    γ * (2 ^ (g + 1) - 1) ≥ 2 * (1 - 1 / 2 ^ r) := by
  have h1 : (1:ℚ) / 2 ^ (r + 1) = (1 / 2 ^ r) / 2 := by rw [pow_succ, div_div]
  have h2 : (0:ℚ) < 1 / 2 ^ r := by positivity
  rw [h1] at hC
  rw [pow_succ]
  nlinarith

/-! ## Counting lemmas -/

theorem Rc_append (u v : List (Bool × Bool)) : Rc (u ++ v) = Rc u + Rc v := by
  unfold Rc
  rw [List.filter_append, List.length_append]

theorem Kc_append (u v : List (Bool × Bool)) : Kc (u ++ v) = Kc u + Kc v := by
  unfold Kc
  rw [List.filter_append, List.length_append]

theorem Rc_cons (l : Bool × Bool) (w : List (Bool × Bool)) : Rc (l :: w) = Rc [l] + Rc w :=
  Rc_append [l] w

theorem Kc_cons (l : Bool × Bool) (w : List (Bool × Bool)) : Kc (l :: w) = Kc [l] + Kc w :=
  Kc_append [l] w

theorem Rc_le (w : List (Bool × Bool)) : Rc w ≤ w.length := by
  unfold Rc
  first
  | exact List.length_filter_le _ _
  | exact List.length_filter_le

theorem Kc_le (w : List (Bool × Bool)) : Kc w ≤ w.length := by
  unfold Kc
  first
  | exact List.length_filter_le _ _
  | exact List.length_filter_le

theorem Rc_B0 : Rc [(false, true)] = 1 := rfl
theorem Rc_G0 : Rc [(false, false)] = 0 := rfl
theorem Rc_G1 : Rc [(true, false)] = 0 := rfl
theorem Rc_B1 : Rc [(true, true)] = 1 := rfl
theorem Kc_B0 : Kc [(false, true)] = 0 := rfl
theorem Kc_G0 : Kc [(false, false)] = 0 := rfl
theorem Kc_G1 : Kc [(true, false)] = 1 := rfl
theorem Kc_B1 : Kc [(true, true)] = 1 := rfl

theorem Rc_rep_G0 (n : ℕ) : Rc (List.replicate n (false, false)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, Rc_cons, ih, Rc_G0] <;> rfl

theorem Kc_rep_G0 (n : ℕ) : Kc (List.replicate n (false, false)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, Kc_cons, ih, Kc_G0] <;> rfl

/-! ## Sorting a `{B0, G0}` word -/

theorem sort01 (γ : ℚ) (hγ : 0 < γ) : ∀ w : List (Bool × Bool), Kc w = 0 → ∀ x : ℚ,
    run γ x w ≤ run γ x (List.replicate (Rc w) (false, true) ++
      List.replicate (w.length - Rc w) (false, false)) := by
  intro w
  induction w with
  | nil => intro _ x; simp [run, Rc]
  | cons a w ih =>
    intro hK x
    rcases a with ⟨q, b⟩
    cases q with
    | true =>
      exfalso
      have h1 : Kc ((true, b) :: w) = Kc [(true, b)] + Kc w := Kc_cons _ _
      have h2 : Kc [(true, b)] = 1 := by cases b <;> rfl
      omega
    | false =>
      have h1 : Kc ((false, b) :: w) = Kc [(false, b)] + Kc w := Kc_cons _ _
      have h2 : Kc [(false, b)] = 0 := by cases b <;> rfl
      have hKw : Kc w = 0 := by omega
      have hle := Rc_le w
      cases b with
      | true =>
        have hR : Rc ((false, true) :: w) = Rc w + 1 := by
          have := Rc_cons (false, true) w
          rw [Rc_B0] at this
          omega
        have hL : ((false, true) :: w).length - Rc ((false, true) :: w) = w.length - Rc w := by
          rw [hR, List.length_cons]
          omega
        rw [hL, hR, run_cons]
        exact ih hKw _
      | false =>
        have hR : Rc ((false, false) :: w) = Rc w := by
          have := Rc_cons (false, false) w
          rw [Rc_G0] at this
          omega
        have hL : ((false, false) :: w).length - Rc ((false, false) :: w) =
            (w.length - Rc w) + 1 := by
          rw [hR, List.length_cons]
          omega
        rw [hL, hR, run_cons]
        have hb := bubble_right γ (false, false) (false, true) (swap_G0_B0 γ hγ) (Rc w) x
        calc run γ (step γ (false, false).1 (false, false).2 x) w
            ≤ run γ (step γ (false, false).1 (false, false).2 x)
                (List.replicate (Rc w) (false, true) ++
                  List.replicate (w.length - Rc w) (false, false)) := ih hKw _
          _ = run γ (run γ x ((false, false) :: List.replicate (Rc w) (false, true)))
                (List.replicate (w.length - Rc w) (false, false)) := by
              rw [run_append]
              try rfl
          _ ≤ run γ (run γ x (List.replicate (Rc w) (false, true) ++ [(false, false)]))
                (List.replicate (w.length - Rc w) (false, false)) := run_mono _ _ hb
          _ = run γ x (List.replicate (Rc w) (false, true) ++
                List.replicate (w.length - Rc w + 1) (false, false)) := by
              rw [← run_append, List.append_assoc]
              try rfl

theorem K0_concl (γ : ℚ) (hγ : 0 < γ) (w : List (Bool × Bool)) (r h : ℕ) (hK : Kc w = 0)
    (hR : Rc w = r) (hL : w.length = r + h) : Concl γ r 0 h w := by
  unfold Concl
  refine ⟨0, Nat.zero_le _, ?_⟩
  simp only [Nat.sub_zero]
  have hs := sort01 γ hγ w hK 0
  have e : w.length - Rc w = h := by omega
  rw [e, hR] at hs
  rw [eval_eq_run, fourPhase_g1b1_zero, ← run_append]
  exact hs

/-! ## The case `k = 1` -/

theorem K1_decomp : ∀ w : List (Bool × Bool), Kc w = 1 →
    ∃ p l s, w = p ++ l :: s ∧ Kc p = 0 ∧ l.1 = true ∧ Kc s = 0 := by
  intro w
  induction w with
  | nil => intro h; exact absurd h (by decide)
  | cons a w ih =>
    intro h
    have h1 : Kc (a :: w) = Kc [a] + Kc w := Kc_cons _ _
    rcases a with ⟨q, b⟩
    cases q with
    | false =>
      have h2 : Kc [(false, b)] = 0 := by cases b <;> rfl
      obtain ⟨p, l, s, hw, hp, hl, hs⟩ := ih (by omega)
      refine ⟨(false, b) :: p, l, s, by rw [hw]; try rfl, ?_, hl, hs⟩
      have h3 : Kc ((false, b) :: p) = Kc [(false, b)] + Kc p := Kc_cons _ _
      omega
    | true =>
      have h2 : Kc [(true, b)] = 1 := by cases b <;> rfl
      exact ⟨[], (true, b), w, rfl, rfl, rfl, by omega⟩

set_option maxHeartbeats 1000000 in
theorem algG1 (γ α β κ δ μ τ : ℚ) (hγ : 0 < γ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hβc : β = 1 ∨ β ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hμ : μ = β * δ) (hτ : τ = α * κ) (hC : γ * (1 - μ) ≥ μ * (2 * (1 - τ))) :
    γ + (-2 + ((3 * (γ + (-2 + (0 + 2) * α - γ) * β) + γ) / 2 + 2) * κ - γ) * δ ≤
      (3 * (γ + (-2 + (0 + 2) * τ - γ) * μ) + γ) / 2 := by
  subst hμ hτ
  rcases hβc with rfl | hβ2
  · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hκ1) hδ0.le) (by linarith : (0:ℚ) ≤ γ + 2),
      mul_nonneg (mul_nonneg hδ0.le hκ0.le) (sub_nonneg.2 hα1)]
  · have h1 : 0 ≤ 4 + 4 * γ - 3 * β * γ - 6 * β := by
      nlinarith [mul_le_mul_of_nonneg_left hβ2 hγ.le]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hκ1) hδ0.le) h1,
      mul_nonneg hγ.le (sub_nonneg.2 hδ1)]

set_option maxHeartbeats 1000000 in
theorem algB1 (γ α β κ δ μ τ : ℚ) (hγ : 0 < γ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hκc : κ = 1 ∨ κ ≤ 1 / 2) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hμ : μ = 2 * β * δ) (hτ : τ = α * κ / 2) (hμ1 : μ ≤ 1 / 2)
    (hC : γ * (1 - μ) ≥ μ * (2 * (1 - τ))) :
    γ + (-2 + ((3 * (γ + (-2 + (0 + 2) * α - γ) * β) - 2) / 2 + 2) * κ - γ) * δ ≤
      (3 * (γ + (-2 + (0 + 2) * τ - γ) * μ) + γ) / 2 := by
  subst hμ hτ
  rcases hκc with rfl | hκ2
  · by_cases hg : γ ≤ 2
    · nlinarith [mul_nonneg (mul_nonneg hδ0.le (sub_nonneg.2 hβ1)) (sub_nonneg.2 hg),
        mul_nonneg (mul_nonneg hβ0.le hδ0.le) (sub_nonneg.2 hα1)]
    · have hg' : 2 < γ := not_le.mp hg
      nlinarith [mul_nonneg (sub_nonneg.2 hδ1) (by linarith : (0:ℚ) ≤ γ - 2),
        mul_nonneg (by linarith : (0:ℚ) ≤ 1 / 4 - β * δ) (by linarith : (0:ℚ) ≤ γ + 2)]
  · have h1 : 0 ≤ 2 * γ + 4 - 3 * γ * κ - 2 * κ := by
      nlinarith [mul_le_mul_of_nonneg_left hκ2 hγ.le]
    nlinarith [mul_nonneg (mul_nonneg hδ0.le (sub_nonneg.2 hβ1)) h1,
      mul_nonneg (mul_nonneg (mul_nonneg hβ0.le hδ0.le) hκ0.le) (sub_nonneg.2 hα1)]

theorem K1_bound (γ : ℚ) (hγ : 0 < γ) (w : List (Bool × Bool)) (r h : ℕ) (hK : Kc w = 1)
    (hR : Rc w = r) (hL : w.length = r + h) (hh : 1 ≤ h)
    (hC : γ * (2 ^ (h - 1) - 1) ≥ 2 * (1 - 1 / 2 ^ r)) :
    eval γ w ≤ fourPhase γ r (h - 1) 1 0 := by
  obtain ⟨p, l, s, rfl, hp, hl, hs⟩ := K1_decomp w hK
  have hpR := Rc_le p
  have hsR := Rc_le s
  have hb : eval γ (p ++ l :: s) ≤
      run γ (run γ (run γ 0 (List.replicate (Rc p) (false, true) ++
        List.replicate (p.length - Rc p) (false, false))) [l])
        (List.replicate (Rc s) (false, true) ++
          List.replicate (s.length - Rc s) (false, false)) := by
    rw [eval_eq_run, run_append]
    calc run γ (run γ 0 p) (l :: s) = run γ (run γ (run γ 0 p) [l]) s := rfl
      _ ≤ run γ (run γ (run γ 0 (List.replicate (Rc p) (false, true) ++
            List.replicate (p.length - Rc p) (false, false))) [l]) s :=
          run_mono _ _ (run_mono _ _ (sort01 γ hγ p hp 0))
      _ ≤ _ := sort01 γ hγ s hs _
  rw [run_sorted, run_sorted] at hb
  have hRw : Rc (p ++ l :: s) = Rc p + Rc [l] + Rc s := by
    rw [Rc_append, Rc_cons]
    omega
  have hLw : (p ++ l :: s).length = p.length + s.length + 1 := by
    simp only [List.length_append, List.length_cons]
    try omega
  have hc := cond_conv γ (h - 1) r hC
  rcases l with ⟨q, bb⟩
  simp only at hl
  subst hl
  cases bb with
  | false =>
    have h0 : Rc [(true, false)] = 0 := rfl
    have hr : r = Rc p + Rc s := by omega
    have hh1 : h - 1 = (p.length - Rc p) + (s.length - Rc s) := by omega
    have hst : ∀ x : ℚ, run γ x [(true, false)] = (3 * x + γ) / 2 := fun x => step_G1 γ x
    rw [hst] at hb
    rw [hr, hh1] at hc
    rw [hr, hh1, fp_one]
    exact le_trans hb (algG1 γ _ _ _ _ _ _ hγ (inv_two_pow_pos _)
      (inv_two_pow_le_one (Rc p)) (inv_two_pow_pos _) (inv_two_pow_le_one (p.length - Rc p))
      (inv_two_pow_cases _) (inv_two_pow_pos _) (inv_two_pow_le_one (Rc s))
      (inv_two_pow_pos _) (inv_two_pow_le_one (s.length - Rc s))
      (by rw [pow_add, mul_inv]) (by rw [pow_add, mul_inv]) hc)
  | true =>
    have h0 : Rc [(true, true)] = 1 := rfl
    have hr : r = Rc p + Rc s + 1 := by omega
    obtain ⟨m, hm⟩ : ∃ m, h - 1 = m := ⟨_, rfl⟩
    have hbd : (p.length - Rc p) + (s.length - Rc s) = m + 1 := by omega
    have hst : ∀ x : ℚ, run γ x [(true, true)] = (3 * x - 2) / 2 := fun x => step_B1 γ x
    rw [hst] at hb
    rw [hr, hm] at hc
    rw [hr, hm, fp_one]
    have hμ : ((2:ℚ) ^ m)⁻¹ =
        2 * ((2:ℚ) ^ (p.length - Rc p))⁻¹ * ((2:ℚ) ^ (s.length - Rc s))⁻¹ := by
      have h2 : (2:ℚ) ^ (p.length - Rc p) * 2 ^ (s.length - Rc s) = 2 ^ m * 2 := by
        rw [← pow_add, hbd, pow_succ]
      rw [mul_assoc, ← mul_inv, h2, mul_inv]
      ring
    have hτ : ((2:ℚ) ^ (Rc p + Rc s + 1))⁻¹ =
        ((2:ℚ) ^ (Rc p))⁻¹ * ((2:ℚ) ^ (Rc s))⁻¹ / 2 := by
      rw [pow_succ, pow_add, mul_inv, mul_inv]
      ring
    have hμ1 : ((2:ℚ) ^ m)⁻¹ ≤ 1 / 2 := by
      rcases inv_two_pow_cases m with h1 | h1
      · exfalso
        have ht := inv_two_pow_succ_le (Rc p + Rc s)
        rw [h1] at hc
        nlinarith
      · exact h1
    exact le_trans hb (algB1 γ _ _ _ _ _ _ hγ (inv_two_pow_pos _)
      (inv_two_pow_le_one (Rc p)) (inv_two_pow_pos _) (inv_two_pow_le_one (p.length - Rc p))
      (inv_two_pow_pos _) (inv_two_pow_le_one (Rc s)) (inv_two_pow_cases _)
      (inv_two_pow_pos _) (inv_two_pow_le_one (s.length - Rc s)) hμ hτ hμ1 hc)

/-! ## Moves used by the induction -/

theorem concl_of_le {γ : ℚ} {r k h : ℕ} {v w : List (Bool × Bool)}
    (hle : eval γ w ≤ eval γ v) (hv : Concl γ r k h v) : Concl γ r k h w := by
  unfold Concl at hv ⊢
  obtain ⟨b1, hb, hv⟩ := hv
  exact ⟨b1, hb, le_trans hle hv⟩

theorem caseG1 (γ : ℚ) (hγ : 0 < γ) (r k h : ℕ) (u : List (Bool × Bool))
    (hu : Concl γ r k h u) : Concl γ r (k + 1) (h + 1) (u ++ [(true, false)]) := by
  unfold Concl at hu ⊢
  obtain ⟨b1, hb1, hle⟩ := hu
  refine ⟨b1, by omega, ?_⟩
  have e1 : h + 1 - (k + 1 - b1) = h - (k - b1) := by omega
  have e2 : k + 1 - b1 = (k - b1) + 1 := by omega
  rw [e1, e2, eval_eq_run, run_append]
  rw [eval_eq_run] at hle
  calc run γ (run γ 0 u) [(true, false)]
      ≤ run γ (fourPhase γ (r - b1) (h - (k - b1)) (k - b1) b1) [(true, false)] :=
        run_mono _ _ hle
    _ ≤ fourPhase γ (r - b1) (h - (k - b1)) (k - b1 + 1) b1 := by
      rw [fourPhase_eq_run, fourPhase_eq_run, run_word, run_word, rep_succ', run_append]
      have hb := bubble_left γ (true, false) (true, true) (swap_B1_G1 γ hγ) b1
        (run γ (run γ (run γ 0 (List.replicate (r - b1) (false, true)))
          (List.replicate (h - (k - b1)) (false, false))) (List.replicate (k - b1) (true, false)))
      rw [run_append] at hb
      exact hb

theorem caseB1 (γ : ℚ) (r k h : ℕ) (u : List (Bool × Bool)) (hu : Concl γ r k h u) :
    Concl γ (r + 1) (k + 1) h (u ++ [(true, true)]) := by
  unfold Concl at hu ⊢
  obtain ⟨b1, hb1, hle⟩ := hu
  refine ⟨b1 + 1, by omega, ?_⟩
  have e1 : r + 1 - (b1 + 1) = r - b1 := by omega
  have e2 : k + 1 - (b1 + 1) = k - b1 := by omega
  rw [e1, e2, eval_eq_run, run_append]
  rw [eval_eq_run] at hle
  calc run γ (run γ 0 u) [(true, true)]
      ≤ run γ (fourPhase γ (r - b1) (h - (k - b1)) (k - b1) b1) [(true, true)] :=
        run_mono _ _ hle
    _ = fourPhase γ (r - b1) (h - (k - b1)) (k - b1) (b1 + 1) := by
      rw [fourPhase_eq_run, fourPhase_eq_run, run_word, run_word, rep_succ', run_append]

theorem X0_ge (γ : ℚ) (hγ : 0 < γ) (r g k : ℕ)
    (hC : γ * (2 ^ g - 1) ≥ 2 * (1 - 1 / 2 ^ (r + 1))) :
    -2 ≤ run γ (-2) (word r g k 0) := by
  have hB : run γ (-2) (List.replicate r (false, true)) = -2 := by
    rw [run_rep_B0]
    ring
  rw [run_word, hB, run_rep_G0]
  have hc := cond_conv γ g (r + 1) hC
  have he0 := inv_two_pow_pos g
  have he1 := inv_two_pow_le_one g
  have ht := inv_two_pow_succ_le r
  have hy1 : -γ ≤ γ + (-2 - γ) * ((2:ℚ) ^ g)⁻¹ := by
    nlinarith [mul_nonneg he0.le (by linarith : (0:ℚ) ≤ 1 - 2 * ((2:ℚ) ^ (r + 1))⁻¹),
      mul_nonneg hγ.le he0.le]
  have hy2 : -2 ≤ γ + (-2 - γ) * ((2:ℚ) ^ g)⁻¹ := by
    nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ γ + 2) (sub_nonneg.2 he1)]
  have h3 := run_rep_G1_ge γ hγ k _ hy1
  have h4 : run γ (run γ (γ + (-2 - γ) * ((2:ℚ) ^ g)⁻¹) (List.replicate k (true, false)))
      (List.replicate 0 (true, true)) =
      run γ (γ + (-2 - γ) * ((2:ℚ) ^ g)⁻¹) (List.replicate k (true, false)) := rfl
  rw [h4]
  linarith

theorem caseB0 (γ : ℚ) (hγ : 0 < γ) (r k h : ℕ) (hkh : k ≤ h)
    (hC : γ * (2 ^ (h - k) - 1) ≥ 2 * (1 - 1 / 2 ^ (r + 1)))
    (u : List (Bool × Bool)) (hu : Concl γ r k h u) :
    Concl γ (r + 1) k h (u ++ [(false, true)]) := by
  unfold Concl at hu ⊢
  obtain ⟨b1, hb1, hle⟩ := hu
  have key : ∃ b ≤ min r k, eval γ u ≤ fourPhase γ (r - b) (h - (k - b)) (k - b) b ∧
      fourPhase γ r (h - k) k 0 ≤ fourPhase γ (r - b) (h - (k - b)) (k - b) b := by
    by_cases hcmp : fourPhase γ r (h - k) k 0 ≤
        fourPhase γ (r - b1) (h - (k - b1)) (k - b1) b1
    · exact ⟨b1, hb1, hle, hcmp⟩
    · refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · simp only [Nat.sub_zero]
        have := not_le.mp hcmp
        linarith
      · simp only [Nat.sub_zero, le_refl]
  obtain ⟨b, hb, hle', h0⟩ := key
  refine ⟨b, by omega, ?_⟩
  have e1 : r + 1 - b = (r - b) + 1 := by omega
  rw [e1]
  have hS : slope (word (r - b) (h - (k - b)) (k - b) b) = slope (word r (h - k) k 0) := by
    rw [slope_word, slope_word]
    rw [show r - b + (h - (k - b)) = r + (h - k) by omega, show k - b + b = k + 0 by omega]
  have hX0 := X0_ge γ hγ r (h - k) k hC
  rw [run_affine] at hX0
  have hT : fourPhase γ (r - b + 1) (h - (k - b)) (k - b) b =
      slope (word (r - b) (h - (k - b)) (k - b) b) * (-1) +
        fourPhase γ (r - b) (h - (k - b)) (k - b) b := by
    rw [fourPhase_eq_run, fourPhase_eq_run, ← run_affine]
    have h5 : run γ 0 (word (r - b + 1) (h - (k - b)) (k - b) b) =
        run γ (step γ false true 0) (word (r - b) (h - (k - b)) (k - b) b) := rfl
    rw [h5, step_B0]
    norm_num
  rw [hT, eval_eq_run, run_append]
  have h6 : run γ (run γ 0 u) [(false, true)] = (run γ 0 u - 2) / 2 := step_B0 γ _
  rw [h6, hS]
  rw [eval_eq_run] at hle'
  rw [fourPhase_eq_run γ r (h - k) k 0] at h0
  linarith

theorem block_move (γ : ℚ) (Y : List (Bool × Bool)) (j : ℕ) (h : γ ≤ run γ γ Y) :
    run γ 0 (Y ++ List.replicate j (false, false)) ≤
      run γ 0 (List.replicate j (false, false) ++ Y) := by
  rw [run_append, run_append, run_rep_G0, run_rep_G0,
    run_affine γ Y (γ + (0 - γ) * ((2:ℚ) ^ j)⁻¹)]
  rw [run_affine γ Y γ] at h
  have he0 := inv_two_pow_pos j
  have he1 := inv_two_pow_le_one j
  nlinarith [mul_nonneg (sub_nonneg.2 he1) (by linarith : (0:ℚ) ≤ slope Y * γ + run γ 0 Y - γ)]

theorem eval_le_gamma (γ : ℚ) (hγ : 0 < γ) (Y : List (Bool × Bool)) (j : ℕ)
    (h : run γ γ Y < γ) : eval γ (Y ++ List.replicate j (false, false)) ≤ γ := by
  rw [eval_eq_run, run_append, run_rep_G0]
  have h1 := run_mono γ Y hγ.le
  have he0 := inv_two_pow_pos j
  nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ γ - run γ 0 Y) he0.le]

theorem fp_ge (γ : ℚ) (hγ : 0 < γ) (r g k : ℕ) (hk : 2 ≤ k)
    (hC : γ * (2 ^ g - 1) ≥ 2 * (1 - 1 / 2 ^ r)) : γ ≤ fourPhase γ r g k 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hc := cond_conv γ g r hC
  have hx0 : 0 ≤ run γ (run γ 0 (List.replicate r (false, true))) (List.replicate g (false, false)) := by
    rw [run_rep_B0, run_rep_G0]
    nlinarith
  rw [fourPhase_eq_run, run_word]
  show γ ≤ run γ (step γ true false (step γ true false
    (run γ (run γ 0 (List.replicate r (false, true))) (List.replicate g (false, false)))))
    (List.replicate k' (true, false))
  generalize run γ (run γ 0 (List.replicate r (false, true))) (List.replicate g (false, false)) = X
    at hx0 ⊢
  rw [step_G1, step_G1]
  have h1 : -γ ≤ (3 * ((3 * X + γ) / 2) + γ) / 2 := by nlinarith
  have h2 := run_rep_G1_ge γ hγ k' _ h1
  nlinarith

/-! ## Decomposition by the trailing `G0` block -/

theorem decomp : ∀ w : List (Bool × Bool), ∃ (Y : List (Bool × Bool)) (j : ℕ),
    w = Y ++ List.replicate j (false, false) ∧
      (Y = [] ∨ ∃ (Y' : List (Bool × Bool)) (l : Bool × Bool), Y = Y' ++ [l] ∧ l ≠ (false, false)) := by
  intro w
  induction w with
  | nil => exact ⟨[], 0, rfl, Or.inl rfl⟩
  | cons a w ih =>
    obtain ⟨Y, j, hw, hY⟩ := ih
    rcases hY with rfl | ⟨Y', l, rfl, hl⟩
    · by_cases ha : a = (false, false)
      · subst ha
        exact ⟨[], j + 1, by rw [hw]; try rfl, Or.inl rfl⟩
      · exact ⟨[a], j, by rw [hw]; try rfl, Or.inr ⟨[], a, rfl, ha⟩⟩
    · exact ⟨a :: (Y' ++ [l]), j, by rw [hw]; try rfl, Or.inr ⟨a :: Y', l, rfl, hl⟩⟩

/-! ## Main induction -/

theorem main_k2 (γ : ℚ) (hγ : 0 < γ) (n : ℕ)
    (ih : ∀ (w : List (Bool × Bool)) (r k h : ℕ), w.length ≤ n → Rc w = r → Kc w = k →
      w.length = r + h → k ≤ h → γ * (2 ^ (h - k) - 1) ≥ 2 * (1 - 1 / 2 ^ r) →
        Concl γ r k h w)
    (w : List (Bool × Bool)) (r k h : ℕ) (hn : w.length ≤ n + 1) (hR : Rc w = r)
    (hK : Kc w = k) (hL : w.length = r + h) (hkh : k ≤ h)
    (hC : γ * (2 ^ (h - k) - 1) ≥ 2 * (1 - 1 / 2 ^ r)) (hk2 : 2 ≤ k) : Concl γ r k h w := by
  obtain ⟨Y, j, rfl, hY⟩ := decomp w
  rcases hY with rfl | ⟨Y', l, rfl, hl⟩
  · exfalso
    rw [Kc_append, Kc_rep_G0] at hK
    have : Kc ([] : List (Bool × Bool)) = 0 := rfl
    omega
  · have hY'R := Rc_le Y'
    rcases l with ⟨q, b⟩
    cases q <;> cases b
    · exact absurd rfl hl
    · -- last non-G0 letter B0
      simp only [Rc_append, Kc_append, Rc_rep_G0, Kc_rep_G0, Rc_B0, Kc_B0, List.length_append,
        List.length_replicate, List.length_singleton, add_zero] at hR hK hL hn
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      by_cases hYγ : γ ≤ run γ γ (Y' ++ [(false, true)])
      · apply concl_of_le (v := (List.replicate j (false, false) ++ Y') ++ [(false, true)])
        · rw [eval_eq_run, eval_eq_run]
          have hbm := block_move γ (Y' ++ [(false, true)]) j hYγ
          rw [← List.append_assoc] at hbm
          exact hbm
        · apply caseB0 γ hγ r' k h hkh hC (List.replicate j (false, false) ++ Y')
          apply ih _ r' k h
          · simp only [List.length_append, List.length_replicate]; omega
          · simp only [Rc_append, Rc_rep_G0]; omega
          · simp only [Kc_append, Kc_rep_G0]; omega
          · simp only [List.length_append, List.length_replicate]; omega
          · exact hkh
          · exact cond_B0 γ (h - k) r' hC
      · unfold Concl
        refine ⟨0, Nat.zero_le _, ?_⟩
        simp only [Nat.sub_zero]
        exact le_trans (eval_le_gamma γ hγ _ j (not_le.mp hYγ))
          (fp_ge γ hγ (r' + 1) (h - k) k hk2 hC)
    · -- last non-G0 letter G1
      simp only [Rc_append, Kc_append, Rc_rep_G0, Kc_rep_G0, Rc_G1, Kc_G1, List.length_append,
        List.length_replicate, List.length_singleton, add_zero] at hR hK hL hn
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      apply concl_of_le (v := (Y' ++ List.replicate j (false, false)) ++ [(true, false)])
      · rw [eval_eq_run, eval_eq_run]
        simp only [run_append]
        have hb := bubble_right γ (true, false) (false, false) (swap_G1_G0 γ hγ) j (run γ 0 Y')
        rw [run_append] at hb
        exact hb
      · apply caseG1 γ hγ r k' h' (Y' ++ List.replicate j (false, false))
        apply ih _ r k' h'
        · simp only [List.length_append, List.length_replicate]; omega
        · simp only [Rc_append, Rc_rep_G0]; omega
        · simp only [Kc_append, Kc_rep_G0]; omega
        · simp only [List.length_append, List.length_replicate]; omega
        · omega
        · rwa [Nat.add_sub_add_right] at hC
    · -- last non-G0 letter B1
      simp only [Rc_append, Kc_append, Rc_rep_G0, Kc_rep_G0, Rc_B1, Kc_B1, List.length_append,
        List.length_replicate, List.length_singleton, add_zero] at hR hK hL hn
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      by_cases hYγ : γ ≤ run γ γ (Y' ++ [(true, true)])
      · apply concl_of_le (v := (List.replicate j (false, false) ++ Y') ++ [(true, true)])
        · rw [eval_eq_run, eval_eq_run]
          have hbm := block_move γ (Y' ++ [(true, true)]) j hYγ
          rw [← List.append_assoc] at hbm
          exact hbm
        · apply caseB1 γ r' k' h (List.replicate j (false, false) ++ Y')
          apply ih _ r' k' h
          · simp only [List.length_append, List.length_replicate]; omega
          · simp only [Rc_append, Rc_rep_G0]; omega
          · simp only [Kc_append, Kc_rep_G0]; omega
          · simp only [List.length_append, List.length_replicate]; omega
          · omega
          · have h7 := cond_B1 γ hγ (h - (k' + 1)) r' hC
            have e : h - (k' + 1) + 1 = h - k' := by omega
            rw [e] at h7
            exact h7
      · unfold Concl
        refine ⟨0, Nat.zero_le _, ?_⟩
        simp only [Nat.sub_zero]
        exact le_trans (eval_le_gamma γ hγ _ j (not_le.mp hYγ))
          (fp_ge γ hγ (r' + 1) (h - (k' + 1)) (k' + 1) hk2 hC)

theorem main (γ : ℚ) (hγ : 0 < γ) : ∀ (n : ℕ) (w : List (Bool × Bool)) (r k h : ℕ),
    w.length ≤ n → Rc w = r → Kc w = k → w.length = r + h → k ≤ h →
      γ * (2 ^ (h - k) - 1) ≥ 2 * (1 - 1 / 2 ^ r) → Concl γ r k h w := by
  intro n
  induction n with
  | zero =>
    intro w r k h hn hR hK hL hkh hC
    have hk0 : k = 0 := by have := Kc_le w; omega
    subst hk0
    exact K0_concl γ hγ w r h hK hR hL
  | succ n ih =>
    intro w r k h hn hR hK hL hkh hC
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · exact K0_concl γ hγ w r h hK hR hL
      · unfold Concl
        refine ⟨0, Nat.zero_le _, ?_⟩
        simp only [Nat.sub_zero]
        exact K1_bound γ hγ w r h hK hR hL hkh hC
    · exact main_k2 γ hγ n ih w r k h hn hR hK hL hkh hC hk2

/-- **Conjecture G** (n-5fcfae26de): under `(C_g)`, some 4-phase word is at least as large as
any word with the same counts. -/
theorem conjectureG (γ : ℚ) (w : List (Bool × Bool)) :
    0 < γ →
    (w.filter (·.1)).length ≤ w.length - (w.filter (·.2)).length →
    γ * (2 ^ ((w.length - (w.filter (·.2)).length) - (w.filter (·.1)).length) - 1) ≥
      2 * (1 - 1 / 2 ^ (w.filter (·.2)).length) →
    ∃ b1 ≤ min (w.filter (·.2)).length (w.filter (·.1)).length,
      eval γ w ≤ fourPhase γ ((w.filter (·.2)).length - b1)
        ((w.length - (w.filter (·.2)).length) - ((w.filter (·.1)).length - b1))
        ((w.filter (·.1)).length - b1) b1 := by
  intro hγ hk hC
  have hle : (w.filter (·.2)).length ≤ w.length := Rc_le w
  exact main γ hγ w.length w (w.filter (·.2)).length (w.filter (·.1)).length
    (w.length - (w.filter (·.2)).length) le_rfl rfl rfl (by omega) hk hC

end CollatzConjecture.ConjectureGFourPhase
