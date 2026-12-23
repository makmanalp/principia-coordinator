import Collatz.Community.Ledger.CycleProfileComplexity

/-!
# Local 2-adic repeat bound for integral cycle words

Forward twin of `CollatzConjecture.CycleBlockArithmetic.common_prefix_denominator_bound`
(@ChristianKudeba, CycleProfileComplexity.lean). Paper proof: n-f652709347, Lemma T (Dingus173).

If two odd Collatz trajectories `x`, `y` follow the same exponent word `e 0, …, e (l-1)`
(`2^(e i) * x (i+1) = 3 * x i + 1`), then with `D k = y k - x k` we get
`2^(e k) * D (k+1) = 3 * D k`, `D l` even, hence `2^(M+1) ∣ y 0 - x 0` with `M = ∑ e i`.
-/

namespace CollatzConjecture.LocalTwoAdicRepeat

open BinaryAlphabet BinaryRounded CycleBlockArithmetic

/-- One backward step: the factor `3` cancels against powers of `2`. -/
theorem repeat_step (a S : ℕ) (x0 y0 x1 y1 : ℤ)
    (hx : (2 : ℤ) ^ a * x1 = 3 * x0 + 1) (hy : (2 : ℤ) ^ a * y1 = 3 * y0 + 1)
    (h : (2 : ℤ) ^ (S + 1) ∣ y1 - x1) : (2 : ℤ) ^ (a + S + 1) ∣ y0 - x0 := by
  obtain ⟨c, hc⟩ := h
  have hp : (2 : ℤ) ^ (a + S + 1) = 2 ^ a * 2 ^ (S + 1) := by rw [add_assoc, pow_add]
  have h3 : (2 : ℤ) ^ (a + S + 1) ∣ (y0 - x0) * 3 := by
    refine ⟨c, ?_⟩
    rw [hp]
    linear_combination hx - hy + (2 : ℤ) ^ a * hc
  have hcop : IsCoprime ((2 : ℤ) ^ (a + S + 1)) 3 :=
    IsCoprime.pow_left (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩)
  exact hcop.dvd_of_dvd_mul_right h3

/-- Two odd naturals differ by an even integer. -/
theorem two_dvd_sub_of_odd {x y : ℕ} (hx : Odd x) (hy : Odd y) :
    (2 : ℤ) ^ (0 + 1) ∣ (y : ℤ) - (x : ℤ) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨(b : ℤ) - a, ?_⟩
  subst ha hb
  push_cast
  ring

/-- Core, with exponents indexed by `ℕ`. -/
theorem repeat_dvd_nat (l : ℕ) :
    ∀ (e x y : ℕ → ℕ), Odd (x l) → Odd (y l) →
      (∀ i < l, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) →
      (∀ i < l, 2 ^ (e i) * y (i + 1) = 3 * y i + 1) →
      (2 : ℤ) ^ ((∑ i ∈ Finset.range l, e i) + 1) ∣ (y 0 : ℤ) - (x 0 : ℤ) := by
  induction l with
  | zero =>
      intro e x y hx hy _ _
      simpa using two_dvd_sub_of_odd hx hy
  | succ l ih =>
      intro e x y hx hy hex hey
      have hrest := ih (fun i => e (i + 1)) (fun i => x (i + 1)) (fun i => y (i + 1)) hx hy
        (fun i hi => hex (i + 1) (by omega)) (fun i hi => hey (i + 1) (by omega))
      have hx0 : (2 : ℤ) ^ e 0 * (x 1 : ℤ) = 3 * (x 0 : ℤ) + 1 := by
        exact_mod_cast hex 0 (by omega)
      have hy0 : (2 : ℤ) ^ e 0 * (y 1 : ℤ) = 3 * (y 0 : ℤ) + 1 := by
        exact_mod_cast hey 0 (by omega)
      have hs := repeat_step (e 0) (∑ i ∈ Finset.range l, e (i + 1)) _ _ _ _ hx0 hy0 hrest
      rw [Finset.sum_range_succ', add_comm (∑ i ∈ Finset.range l, e (i + 1)) (e 0)]
      exact hs

/-- From divisibility to size: two distinct naturals whose difference is divisible by
`2^n` have maximum at least `2^n`. -/
theorem pow_le_max_of_dvd {n x y : ℕ} (hne : x ≠ y) (h : (2 : ℤ) ^ n ∣ (y : ℤ) - (x : ℤ)) :
    2 ^ n ≤ max x y := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hpos : (0 : ℤ) < (y : ℤ) - (x : ℤ) := by omega
    have := Int.le_of_dvd hpos h
    have h2 : ((2 ^ n : ℕ) : ℤ) ≤ (y : ℤ) := by push_cast; omega
    have h3 : 2 ^ n ≤ y := by exact_mod_cast h2
    exact h3.trans (le_max_right x y)
  · have h' : (2 : ℤ) ^ n ∣ (x : ℤ) - (y : ℤ) := by
      have := h.neg_right
      simpa using this
    have hpos : (0 : ℤ) < (x : ℤ) - (y : ℤ) := by omega
    have := Int.le_of_dvd hpos h'
    have h2 : ((2 ^ n : ℕ) : ℤ) ≤ (x : ℤ) := by push_cast; omega
    have h3 : 2 ^ n ≤ x := by exact_mod_cast h2
    exact h3.trans (le_max_left x y)

/-- **Standalone form** (part lean-dc846e4f6345). -/
theorem local_two_adic_repeat_dvd (l : ℕ) (e : Fin l → ℕ) (x y : ℕ → ℕ)
    (hxodd : ∀ i ≤ l, Odd (x i)) (hyodd : ∀ i ≤ l, Odd (y i))
    (hx : ∀ i : Fin l, 2 ^ (e i) * x (i.val + 1) = 3 * x i.val + 1)
    (hy : ∀ i : Fin l, 2 ^ (e i) * y (i.val + 1) = 3 * y i.val + 1) :
    (2 : ℤ) ^ ((∑ i, e i) + 1) ∣ (y 0 : ℤ) - (x 0 : ℤ) := by
  let e' : ℕ → ℕ := fun i => if h : i < l then e ⟨i, h⟩ else 0
  have hsum : (∑ i, e i) = ∑ i ∈ Finset.range l, e' i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [e', i.isLt]
  rw [hsum]
  refine repeat_dvd_nat l e' x y (hxodd l le_rfl) (hyodd l le_rfl) (fun i hi => ?_)
    (fun i hi => ?_)
  · have := hx ⟨i, hi⟩
    simpa [e', hi] using this
  · have := hy ⟨i, hi⟩
    simpa [e', hi] using this

/-- **Standalone form, size consequence.** -/
theorem local_two_adic_repeat_le_max (l : ℕ) (e : Fin l → ℕ) (x y : ℕ → ℕ)
    (hxodd : ∀ i ≤ l, Odd (x i)) (hyodd : ∀ i ≤ l, Odd (y i))
    (hx : ∀ i : Fin l, 2 ^ (e i) * x (i.val + 1) = 3 * x i.val + 1)
    (hy : ∀ i : Fin l, 2 ^ (e i) * y (i.val + 1) = 3 * y i.val + 1)
    (hne : x 0 ≠ y 0) :
    2 ^ ((∑ i, e i) + 1) ≤ max (x 0) (y 0) :=
  pow_le_max_of_dvd hne (local_two_adic_repeat_dvd l e x y hxodd hyodd hx hy)

/-- Core along a phase permutation: equal profile words force 2-adic closeness. -/
theorem profileWord_repeat_dvd {ι : Type} (σ : ι → ι) (a y : ι → ℕ)
    (hedge : ∀ i, 2 ^ a i * y (σ i) = 3 * y i + 1) (hodd : ∀ i, Odd (y i)) (l : ℕ) :
    ∀ i j, profileWord σ a l i = profileWord σ a l j →
      (2 : ℤ) ^ ((profileWord σ a l i).sum + 1) ∣ (y j : ℤ) - (y i : ℤ) := by
  induction l with
  | zero =>
      intro i j _
      exact two_dvd_sub_of_odd (hodd i) (hodd j)
  | succ l ih =>
      intro i j he
      have he' : a i :: profileWord σ a l (σ i) = a j :: profileWord σ a l (σ j) := he
      have hai : a i = a j := (List.cons.inj he').1
      have hrest := ih (σ i) (σ j) (List.cons.inj he').2
      have hx0 : (2 : ℤ) ^ a i * (y (σ i) : ℤ) = 3 * (y i : ℤ) + 1 := by
        exact_mod_cast hedge i
      have hy0 : (2 : ℤ) ^ a i * (y (σ j) : ℤ) = 3 * (y j : ℤ) + 1 := by
        rw [hai]; exact_mod_cast hedge j
      have hs := repeat_step (a i) ((profileWord σ a l (σ i)).sum) _ _ _ _ hx0 hy0 hrest
      show (2 : ℤ) ^ ((a i :: profileWord σ a l (σ i)).sum + 1) ∣ _
      rw [List.sum_cons]
      exact hs

/-- With `den = 1` and positive entries, every phase height is odd. -/
theorem phaseHeight_odd (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (hint : (cycleRoot w).den = 1) (i : Fin w.length) :
    Odd (phaseHeight w i) := by
  have hedge := phaseHeight_edge w hd i
  rw [hint] at hedge
  have hexp : 0 < phaseExponent w i := by
    have hiLt := i.isLt
    have hw : w.rotate i.val ≠ [] := by
      intro he
      have := congrArg List.length he
      simp only [List.length_rotate, List.length_nil] at this
      omega
    cases he : w.rotate i.val with
    | nil => exact (hw he).elim
    | cons a u =>
      have hm : a ∈ w := List.mem_rotate.mp (by rw [he]; simp)
      simpa only [phaseExponent, he, List.headD_cons] using hpos a hm
  have heven : Even (2 ^ phaseExponent w i * phaseHeight w ((finRotate w.length) i)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hexp
    rw [hk, pow_succ]
    exact ⟨2 ^ k * phaseHeight w ((finRotate w.length) i), by ring⟩
  rw [hedge] at heven
  rcases Nat.even_or_odd (phaseHeight w i) with h | h
  · exfalso
    obtain ⟨m, hm⟩ := h
    obtain ⟨n, hn⟩ := heven
    omega
  · exact h

/-- With `den = 1` the phase root is its height. -/
theorem phaseRoot_eq_phaseHeight (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hint : (cycleRoot w).den = 1) (i : Fin w.length) :
    cycleRoot (w.rotate i.val) = (phaseHeight w i : ℚ) := by
  have h := den_mul_phaseRoot w hd i
  rw [hint] at h
  simpa [phaseRoot] using h

/-- **Ledger form, divisibility** (part lean-dc846e4f6345): for an integral primitive cycle
word, two distinct phases sharing an exponent prefix of length `ell` have phase values
congruent modulo `2^(prefix sum + 1)`. -/
theorem common_prefix_two_adic_dvd (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (hint : (cycleRoot w).den = 1) {ell : ℕ} (hell : ell ≤ w.length)
    {i j : Fin w.length}
    (he : (w.rotate i.val).take ell = (w.rotate j.val).take ell) :
    (2 : ℤ) ^ (((w.rotate i.val).take ell).sum + 1) ∣
      (phaseHeight w j : ℤ) - (phaseHeight w i : ℤ) := by
  have hb : block w ell i = block w ell j := by
    rwa [block_eq_take_rotate w ell hell, block_eq_take_rotate w ell hell]
  have hedge : ∀ k, 2 ^ phaseExponent w k * phaseHeight w ((finRotate w.length) k) =
      3 * phaseHeight w k + 1 := by
    intro k
    have := phaseHeight_edge w hd k
    rwa [hint] at this
  have := profileWord_repeat_dvd (finRotate w.length) (phaseExponent w) (phaseHeight w)
    hedge (phaseHeight_odd w hd hpos hint) ell i j hb
  rw [← block_eq_take_rotate w ell hell]
  exact this

/-- **Ledger form, size** (part lean-dc846e4f6345): same hypotheses as
`common_prefix_denominator_bound` plus integrality `(cycleRoot w).den = 1`. -/
theorem common_prefix_two_adic_bound (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hpos : ∀ a ∈ w, 0 < a) (hp : PrimitiveRotations w) (hint : (cycleRoot w).den = 1)
    {ell : ℕ} (hell : ell ≤ w.length) {i j : Fin w.length} (hne : i ≠ j)
    (he : (w.rotate i.val).take ell = (w.rotate j.val).take ell) :
    (2 : ℚ) ^ (((w.rotate i.val).take ell).sum + 1) ≤
      max (cycleRoot (w.rotate i.val)) (cycleRoot (w.rotate j.val)) := by
  have hdvd := common_prefix_two_adic_dvd w hd hpos hint hell he
  have hhne : phaseHeight w i ≠ phaseHeight w j :=
    fun h => hne (phaseHeight_injective w hd hpos hp h)
  have hle := pow_le_max_of_dvd hhne hdvd
  rw [phaseRoot_eq_phaseHeight w hd hint i, phaseRoot_eq_phaseHeight w hd hint j]
  have : ((2 ^ (((w.rotate i.val).take ell).sum + 1) : ℕ) : ℚ) ≤
      ((max (phaseHeight w i) (phaseHeight w j) : ℕ) : ℚ) := by exact_mod_cast hle
  push_cast at this
  exact this

end CollatzConjecture.LocalTwoAdicRepeat
