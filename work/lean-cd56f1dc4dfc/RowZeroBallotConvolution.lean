import Collatz.Community.Ledger.TriplingFullHorizonBallotCensus

/-!
# Row-zero ballot convolution

These are the exact three integer counts from the row-zero residual estimate.
The analytic estimates for the counts and the finite mass bounds are explicit
inputs. The summation, tail comparison, and constants are checked in Lean.
-/
namespace CollatzConjecture.RowZeroBallotConvolution

open Finset FullHorizonOccupancy

private def count (gate : ℕ → ℕ → Bool) (terminal : ℕ → Prop)
    [DecidablePred terminal] (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), if terminal k then ballotCount gate n k else 0

private def gateA (i k : ℕ) : Bool := decide (1000 * 2^i < 1001 * 3^k)
private def gateW (i k : ℕ) : Bool := decide (3996 * 2^i ≤ 9000 * 3^k)
private def gateM (i k : ℕ) : Bool :=
  decide (2^i < 3^k ∧ (i ≤ 6 → k = i - if 4 ≤ i then 1 else 0))

/-- Initial good words with terminal multiplier at least 999·9K/1000. -/
def A (n : ℕ) : ℕ := count gateA (fun k => 999 * 9 * 196609 * 2^n ≤ 1000 * 3^k) n

/-- Terminal words with the weak 3996/9000 prefix barrier. -/
def W (n : ℕ) : ℕ := count gateW (fun _ => True) n

/-- Words of length L-2 with prefix 111011 and the prescribed endpoint. -/
def M (L : ℕ) : ℕ := count gateM (fun k => 2^(L+3) ≤ 3^k) (L-2)

private theorem count_eq_card (gate : ℕ → ℕ → Bool) (terminal : ℕ → Prop)
    [DecidablePred terminal] (n : ℕ) :
    count gate terminal n =
      ((Ico (2^n) (2^(n+1))).filter
        (fun x => prefixPass gate n x = true ∧ terminal (shortcutOddCount n x))).card := by
  classical
  unfold count
  simp_rw [← dyadic_ballot_cell]
  trans ∑ k ∈ range (n+1), ∑ x ∈ Ico (2^n) (2^(n+1)),
    (if prefixPass gate n x = true ∧ shortcutOddCount n x = k ∧ terminal k then 1 else 0 : ℕ)
  · apply sum_congr rfl
    intro k _
    by_cases hk : terminal k <;> simp [hk]
  · rw [sum_comm]
    simp only [card_filter]
    apply sum_congr rfl
    intro x _
    have hx : shortcutOddCount n x ∈ range (n+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (shortcutOddCount_le n x))
    by_cases hp : prefixPass gate n x = true
    · rw [sum_eq_single (shortcutOddCount n x)]
      · simp [hp]
      · intro k _ hne
        simp [Ne.symm hne]
      · exact fun h => (h hx).elim
    · simp [hp]

private theorem pass_iff (gate : ℕ → ℕ → Bool) (n x : ℕ) :
    prefixPass gate n x = true ↔
      ∀ i, 0 < i → i ≤ n → gate i (shortcutOddCount i x) = true := by
  constructor
  · induction n with
    | zero => omega
    | succ n ih =>
      simp only [prefixPass, Bool.and_eq_true]
      rintro ⟨prior, last⟩ i ip hi
      by_cases e : i = n+1
      · simpa [e] using last
      · exact ih prior i ip (by omega)
  · exact prefixPass_of_all gate n x

open scoped Classical in
/-- Exact interpretation on the dyadic shell of physical parity words. -/
theorem counts_eq_cards (n L : ℕ) :
    A n = ((Ico (2^n) (2^(n+1))).filter (fun x =>
      (∀ i, 0 < i → i ≤ n → 1000 * 2^i < 1001 * 3^(shortcutOddCount i x)) ∧
      999 * 9 * 196609 * 2^n ≤ 1000 * 3^(shortcutOddCount n x))).card ∧
    W n = ((Ico (2^n) (2^(n+1))).filter (fun x =>
      ∀ i, 0 < i → i ≤ n → 3996 * 2^i ≤ 9000 * 3^(shortcutOddCount i x))).card ∧
    M L = ((Ico (2^(L-2)) (2^(L-2+1))).filter (fun x =>
      (∀ i, 0 < i → i ≤ L-2 → 2^i < 3^(shortcutOddCount i x) ∧
        (i ≤ 6 → shortcutOddCount i x = i - if 4 ≤ i then 1 else 0)) ∧
      2^(L+3) ≤ 3^(shortcutOddCount (L-2) x))).card := by
  constructor
  · rw [A, count_eq_card]
    congr 1
    ext x
    simp [pass_iff, gateA]
  constructor
  · rw [W, count_eq_card]
    congr 1
    ext x
    simp [pass_iff, gateW]
  · rw [M, count_eq_card]
    congr 1
    ext x
    simp only [mem_filter, pass_iff, gateM, decide_eq_true_eq]

/-- The real-valued n^(-3/2) rate, used at positive arguments. -/
noncomputable def rate (x : ℝ) : ℝ := 1 / (x * Real.sqrt x)

/-- Convert word counts into masses at the common exponential scale. -/
noncomputable def mass (f : ℕ → ℕ) (ρ : ℝ) (n : ℕ) : ℝ := (f n : ℝ) / ρ^n

private theorem rate_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rate x :=
  div_nonneg zero_le_one (mul_nonneg hx (Real.sqrt_nonneg _))

private theorem rate_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : rate y ≤ rate x := by
  have hden := mul_le_mul hxy (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg x) (hx.le.trans hxy)
  exact one_div_le_one_div_of_le (mul_pos hx (Real.sqrt_pos.2 hx)) hden

private theorem rate_tail {n : ℕ} (hn : 2 ≤ n) :
    rate (n : ℝ) ≤ 2 * (1 / Real.sqrt ((n-1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
  have hprev : (0 : ℝ) < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n-1)
  have hcur : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he : (((n-1 : ℕ) : ℝ) : ℝ) + 1 = n := by
    exact_mod_cast (by omega : n-1+1=n)
  let a := Real.sqrt ((n-1 : ℕ) : ℝ)
  let b := Real.sqrt (n : ℝ)
  have ha : 0 < a := Real.sqrt_pos.2 hprev
  have hb : 0 < b := Real.sqrt_pos.2 hcur
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hb2 : b^2 = n := Real.sq_sqrt hcur.le
  have ha2 : a^2 = ((n-1 : ℕ) : ℝ) := Real.sq_sqrt hprev.le
  have hdiff : (b-a)*(b+a)=1 := by nlinarith
  have hcompare : (b+a)*a ≤ 2*b^2 := by
    calc
      (b+a)*a ≤ (b+b)*b := mul_le_mul (by linarith) hab ha.le (by positivity)
      _ = 2*b^2 := by ring
  have htel : 1 ≤ 2*b^2*(b-a)/a := by
    apply (le_div_iff₀ ha).2
    have hm := mul_le_mul_of_nonneg_right hcompare (sub_nonneg.2 hab)
    rw [show (b+a)*a*(b-a)=((b-a)*(b+a))*a by ring, hdiff] at hm
    simpa only [one_mul] using hm
  change 1 / ((n : ℝ) * b) ≤ 2 * (1 / a - 1 / b)
  apply (div_le_iff₀ (mul_pos hcur hb)).2
  rw [← hb2]
  calc
    1 ≤ 2*b^2*(b-a)/a := htel
    _ = 2*(1/a-1/b)*(b^2*b) := by field_simp

private theorem partial_mass_bound (f : ℕ → ℝ) (c base : ℝ)
    (hnon : ∀ i, 0 ≤ f i) (hc : 0 ≤ c)
    (hbase : ∑ i ∈ range 3001, f i ≤ base)
    (htail : ∀ i : ℕ, 3000 < i → f i ≤ c * rate (i : ℝ)) (m : ℕ) :
    ∑ i ∈ range (m+1), f i ≤ base + c * (2 / Real.sqrt 3000) := by
  by_cases hm : m ≤ 3000
  · have hmono : ∑ i ∈ range (m+1), f i ≤ ∑ i ∈ range 3001, f i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => hnon i)
    exact hmono.trans (hbase.trans (le_add_of_nonneg_right (by positivity)))
  · have hstrong (j : ℕ) (hj : 3000 ≤ j) :
        ∑ i ∈ range (j+1), f i ≤
          base + 2*c*(1 / Real.sqrt 3000 - 1 / Real.sqrt (j : ℝ)) := by
      induction j, hj using Nat.le_induction with
      | base => simpa using hbase
      | succ j hj ih =>
        rw [sum_range_succ]
        have next := (htail (j+1) (by omega)).trans
          (mul_le_mul_of_nonneg_left (rate_tail (by omega : 2 ≤ j+1)) hc)
        simp only [Nat.add_sub_cancel] at next
        linarith
    have hd : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
    calc
      _ ≤ base + 2*c*(1 / Real.sqrt 3000 - 1 / Real.sqrt (m : ℝ)) :=
        hstrong m (by omega)
      _ ≤ base + 2*c*(1 / Real.sqrt 3000) := by
        gcongr
        exact sub_le_self _ hd
      _ = _ := by ring

private theorem scale_comparison (m : ℕ) (hm : 2985 ≤ m) :
    rate ((m : ℝ)/2) ≤ ((201/100)*(10/7)) * rate ((m : ℝ)+8) := by
  let x : ℝ := (m : ℝ)/2
  let y : ℝ := (m : ℝ)+8
  have hm' : (2985 : ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < x := by dsimp [x]; linarith
  have hy : 0 < y := by dsimp [y]; linarith
  have hb : y ≤ (201/100)*x := by dsimp [x,y]; linarith
  have hr : Real.sqrt y ≤ (10/7)*Real.sqrt x := calc
    Real.sqrt y ≤ Real.sqrt ((10/7)^2*x) := Real.sqrt_le_sqrt (by linarith)
    _ = (10/7)*Real.sqrt x := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hd :
      y * Real.sqrt y ≤ (201/100 * (10/7)) * (x * Real.sqrt x) := calc
    _ ≤ ((201/100)*x) * ((10/7)*Real.sqrt x) :=
      mul_le_mul hb hr (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring
  change rate x ≤ _ * rate y
  unfold rate
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (mul_pos hx (Real.sqrt_pos.2 hx)) (mul_pos hy (Real.sqrt_pos.2 hy))).2
  simpa using hd

/-- Exact integer ballot inequality from the finite mass certificate and the
three stated analytic estimates. No approximation enters the conclusion. -/
theorem inequality_of_estimates (ρ : ℝ) (hρ : (1931813/10^6 : ℝ) ≤ ρ)
    (finiteA : ∑ i ∈ range 3001, mass A ρ i ≤ 33/10000)
    (finiteW : ∑ i ∈ range 3001, mass W ρ i ≤ 1923/100)
    (tailA : ∀ n : ℕ, 1493 ≤ n → mass A ρ n ≤ (7/4) * rate n)
    (tailW : ∀ n : ℕ, 1493 ≤ n → mass W ρ n ≤ 750 * rate n)
    (lowerM : ∀ L : ℕ, 3000 < L →
      (31/10)*ρ^(L-8)*rate ((L-8 : ℕ) : ℝ) ≤ (M L : ℝ))
    (L : ℕ) (hL : 3000 < L) :
    25 * (∑ j ∈ range (L-15), A j * W (L-16-j)) ≤ 16 * M L := by
  let m := L-16
  let a := mass A ρ
  let w := mass W ρ
  let x := (m : ℝ) / 2
  let y := (m : ℝ) + 8
  have hm : 2985 ≤ m := by dsimp [m]; omega
  have hm' : (2985 : ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < ρ := by have := hρ; norm_num at this; linarith
  have ha (i : ℕ) : 0 ≤ a i := by dsimp [a, mass]; positivity
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w, mass]; positivity
  have hx : 0 < x := by dsimp [x]; linarith
  have hy : 0 < y := by dsimp [y]; linarith
  have hrate : 0 ≤ rate x := rate_nonneg hx.le
  have hq : (109/2 : ℝ) ≤ Real.sqrt 3000 := by
    calc
      (109/2 : ℝ) = Real.sqrt ((109/2 : ℝ)^2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by norm_num)
  have hsmall : (2 : ℝ) / Real.sqrt 3000 ≤ 4/109 := by
    apply (div_le_iff₀ (by positivity : 0 < Real.sqrt (3000 : ℝ))).mpr
    linarith
  have sa : ∑ i ∈ range (m+1), a i ≤ 17/250 := by
    have hb := partial_mass_bound a (7/4) (33/10000) ha (by norm_num) finiteA
      (fun i hi => tailA i (by omega)) m
    linarith
  have sw : ∑ i ∈ range (m+1), w i ≤ 47 := by
    have hb := partial_mass_bound w 750 (1923/100) hw (by norm_num) finiteW
      (fun i hi => tailW i (by omega)) m
    linarith
  have term (j : ℕ) (hj : j ∈ range (m+1)) :
      a j * w (m-j) ≤ ((7/4)*rate x) * w (m-j) + (750*rate x) * a j := by
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    by_cases hhalf : m ≤ 2*j
    · have hj' : (m : ℝ) ≤ 2*(j : ℝ) := by exact_mod_cast hhalf
      have tj := rate_anti hx (show x ≤ (j : ℝ) by dsimp [x]; linarith)
      have ta := (tailA j (by omega)).trans (mul_le_mul_of_nonneg_left tj (by norm_num))
      exact (mul_le_mul_of_nonneg_right ta (hw _)).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hrate) (ha j)))
    · have hcomp : m ≤ 2*(m-j) := by omega
      have hj' : (m : ℝ) ≤ 2*((m-j : ℕ) : ℝ) := by exact_mod_cast hcomp
      have tj := rate_anti hx (show x ≤ ((m-j : ℕ) : ℝ) by dsimp [x]; linarith)
      have tw := (tailW (m-j) (by omega)).trans (mul_le_mul_of_nonneg_left tj (by norm_num))
      exact (mul_le_mul_of_nonneg_left tw (ha j)).trans (by
        rw [mul_comm (a j)]
        exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hrate) (hw _)))
  have hsum : ∑ j ∈ range (m+1), a j * w (m-j) ≤
      ((7/4)*47 + 750*(17/250)) * rate x := calc
    _ ≤ ∑ j ∈ range (m+1), (((7/4)*rate x) * w (m-j) + (750*rate x) * a j) :=
      sum_le_sum term
    _ = ((7/4)*rate x) * (∑ j ∈ range (m+1), w j) +
          (750*rate x) * (∑ j ∈ range (m+1), a j) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      have hreflect := sum_range_reflect w (m+1)
      simpa only [Nat.add_sub_cancel] using congrArg
        (fun t : ℝ => ((7/4)*rate x)*t + (750*rate x)*(∑ j ∈ range (m+1), a j)) hreflect
    _ ≤ ((7/4)*47 + 750*(17/250)) * rate x := by
      have hr := rate_nonneg hx.le
      calc
        _ ≤ ((7/4)*rate x)*47 + (750*rate x)*(17/250) :=
          add_le_add (mul_le_mul_of_nonneg_left sw (by positivity))
            (mul_le_mul_of_nonneg_left sa (by positivity))
        _ = _ := by ring
  have hnorm :
      ρ^m * (∑ j ∈ range (m+1), a j * w (m-j)) =
        ∑ j ∈ range (m+1), ((A j * W (m-j) : ℕ) : ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have he : ρ^m = ρ^j * ρ^(m-j) := by rw [← pow_add, Nat.add_sub_of_le hjm]
    dsimp [a, w, mass]
    rw [he, Nat.cast_mul]
    field_simp
  have hs : (L-8 : ℕ) = m+8 := by dsimp [m]; omega
  have hsy : (((L-8 : ℕ) : ℝ)) = y := by rw [hs, Nat.cast_add]; norm_num [y]
  have hscale := scale_comparison m hm
  have hconstant : (25 : ℝ) * ((7/4)*47 + 750*(17/250)) * (201/100*(10/7))
        ≤ 16*(31/10)*ρ^8 := by
    calc
      _ ≤ 16*(31/10)*(1931813/10^6 : ℝ)^8 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hρ 8) (by norm_num)
  have hfinal : 25 * (∑ j ∈ range (m+1), ((A j * W (m-j) : ℕ) : ℝ)) ≤
      16 * (M L : ℝ) := calc
    _ = 25 * ρ^m * (∑ j ∈ range (m+1), a j * w (m-j)) := by rw [← hnorm]; ring
    _ ≤ 25 * ρ^m * (((7/4)*47 + 750*(17/250)) * rate x) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 25 * ρ^m * (((7/4)*47 + 750*(17/250)) * ((201/100)*(10/7) * rate y)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale (by norm_num)) (by positivity)
    _ = (25*((7/4)*47 + 750*(17/250))*(201/100*(10/7))) * (ρ^m * rate y) := by ring
    _ ≤ (16*(31/10)*ρ^8) * (ρ^m * rate y) :=
      mul_le_mul_of_nonneg_right hconstant (mul_nonneg (by positivity) (rate_nonneg hy.le))
    _ = 16 * ((31/10)*ρ^(L-8)*rate ((L-8 : ℕ) : ℝ)) := by
      rw [hs, pow_add, ← hs, hsy]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (lowerM L hL) (by norm_num)
  have hlength : L-15=m+1 := by dsimp [m]; omega
  rw [hlength]
  exact_mod_cast hfinal

#print axioms counts_eq_cards
#print axioms inequality_of_estimates

/-- One word-count mass rounded up, in units of 10^-12, at the rational
lower bound for the common scale ρ. -/
def roundedMass (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (f n * 10^12 * 1000000^n + 1931813^n - 1) / 1931813^n

private theorem le_ceiling_mul (a b : ℕ) (hb : 0 < b) :
    a ≤ ((a+b-1)/b)*b := by
  have hdiv := Nat.div_add_mod (a+b-1) b
  have hmod := Nat.mod_lt (a+b-1) hb
  rw [Nat.mul_comm b] at hdiv
  omega

private theorem mass_le_rounded (f : ℕ → ℕ) (ρ : ℝ)
    (hρ : (1931813/10^6 : ℝ) ≤ ρ) (n : ℕ) :
    mass f ρ n ≤ (roundedMass f n : ℝ) / 10^12 := by
  have hpos : 0 < ρ := by
    calc
      0 < (1931813/10^6 : ℝ) := by norm_num
      _ ≤ ρ := hρ
  have hc := le_ceiling_mul (f n * 10^12 * 1000000^n) (1931813^n) (by positivity)
  change f n * 10^12 * 1000000^n ≤ roundedMass f n * 1931813^n at hc
  have hcast : (f n : ℝ) * 10^12 * (1000000 : ℝ)^n ≤
      (roundedMass f n : ℝ) * (1931813 : ℝ)^n := by exact_mod_cast hc
  have hpow : (1931813 : ℝ)^n ≤ ρ^n * (1000000 : ℝ)^n := by
    have hb : (1931813 : ℝ) ≤ ρ * 1000000 := by
      linarith
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) hb n
  have hcomb := hcast.trans (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (roundedMass f n : ℝ)))
  have hh : (f n : ℝ) * 10^12 ≤ (roundedMass f n : ℝ)*ρ^n := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (1000000 : ℝ)^n)
    simpa only [mul_assoc] using hcomb
  exact (div_le_div_iff₀ (pow_pos hpos _) (by norm_num)).2 hh

/-- Soundness of the integer-only upward rounding used for the two finite masses. -/
theorem finite_mass_of_certificate (f : ℕ → ℕ) (ρ : ℝ)
    (hρ : (1931813/10^6 : ℝ) ≤ ρ) (N cap : ℕ)
    (cert : ∑ n ∈ range N, roundedMass f n ≤ cap) :
    ∑ n ∈ range N, mass f ρ n ≤ (cap : ℝ) / 10^12 := calc
  _ ≤ ∑ n ∈ range N, (roundedMass f n : ℝ) / 10^12 :=
    sum_le_sum (fun n _ => mass_le_rounded f ρ hρ n)
  _ = ((∑ n ∈ range N, roundedMass f n : ℕ) : ℝ) / 10^12 := by
    rw [← sum_div, Nat.cast_sum]
  _ ≤ _ := by gcongr

/-- The paper bound follows from the exact integer certificate and the
three analytic count bounds. Their roles are kept as explicit hypotheses. -/
theorem inequality_of_certificate (ρ : ℝ) (hρ : (1931813/10^6 : ℝ) ≤ ρ)
    (finiteA : ∑ i ∈ range 3001, roundedMass A i ≤ 3300000000)
    (finiteW : ∑ i ∈ range 3001, roundedMass W i ≤ 19230000000000)
    (tailA : ∀ n : ℕ, 1493 ≤ n → mass A ρ n ≤ (7/4) * rate n)
    (tailW : ∀ n : ℕ, 1493 ≤ n → mass W ρ n ≤ 750 * rate n)
    (lowerM : ∀ L : ℕ, 3000 < L →
      (31/10)*ρ^(L-8)*rate ((L-8 : ℕ) : ℝ) ≤ (M L : ℝ))
    (L : ℕ) (hL : 3000 < L) :
    25 * (∑ j ∈ range (L-15), A j * W (L-16-j)) ≤ 16 * M L := by
  have a := finite_mass_of_certificate A ρ hρ 3001 _ finiteA
  have w := finite_mass_of_certificate W ρ hρ 3001 _ finiteW
  norm_num at a w ⊢
  exact inequality_of_estimates ρ hρ a w tailA tailW lowerM L hL

#print axioms finite_mass_of_certificate
#print axioms inequality_of_certificate

end CollatzConjecture.RowZeroBallotConvolution
