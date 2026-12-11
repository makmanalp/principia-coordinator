import Collatz.Community.Ledger.RowZeroBallotCertificate

/-!
# Row-zero ballot certificate, banded evaluation

For gates that are monotone in the weight and pass along the diagonal, every row of
`ballotCount` is zero below a moving offset and the gate passes everywhere above it, so
a row is stored from its offset on and advanced by plain Pascal steps. This is a faster
replay of `RowZeroBallotCertificate.sumA_eq` / `sumW_eq` (part lean-cd56f1dc4dfc).
-/
namespace CollatzConjecture.RowZeroBallotBand

open Finset FullHorizonOccupancy RowZeroBallotConvolution RowZeroBallotCertificate

/-- Plain Pascal step on a band. -/
def bandStep : ℕ → List ℕ → List ℕ
  | prev, [] => [prev]
  | prev, x :: xs => (prev + x) :: bandStep x xs

theorem bandStep_length : ∀ (prev : ℕ) (xs : List ℕ), (bandStep prev xs).length = xs.length + 1
  | _, [] => rfl
  | _, x :: xs => by simp only [bandStep, List.length_cons, bandStep_length x xs]

theorem bandStep_getD : ∀ (xs : List ℕ) (prev t : ℕ),
    (bandStep prev xs).getD t 0 =
      if t ≤ xs.length then (prev :: xs).getD t 0 + xs.getD t 0 else 0
  | [], prev, 0 => by simp [bandStep]
  | [], prev, s+1 => by simp [bandStep]
  | x :: xs, prev, 0 => by simp [bandStep]
  | x :: xs, prev, s+1 => by
      simp only [bandStep, List.getD_cons_succ, bandStep_getD xs x s, List.length_cons,
        Nat.add_le_add_iff_right]

/-- Sum of a list, forcing every entry. -/
def sumL : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + sumL xs

theorem sumL_eq : ∀ xs : List ℕ, sumL xs = ∑ t ∈ range xs.length, xs.getD t 0
  | [] => by simp [sumL]
  | x :: xs => by
      rw [sumL, sumL_eq xs, List.length_cons, Finset.sum_range_succ', Nat.add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero]

/-- Count for a terminal test monotone in the weight. -/
def cntMono (term : ℕ → Bool) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, x :: xs => cond (term k) (sumL (x :: xs)) (x * 0 + cntMono term (k+1) xs)

theorem mono_add {term : ℕ → Bool} (hm : ∀ k, term k = true → term (k+1) = true)
    {k : ℕ} (hk : term k = true) : ∀ j, term (k+j) = true
  | 0 => hk
  | j+1 => hm _ (mono_add hm hk j)

theorem cntMono_eq (term : ℕ → Bool) (hm : ∀ k, term k = true → term (k+1) = true) :
    ∀ (xs : List ℕ) (k : ℕ),
    cntMono term k xs = ∑ t ∈ range xs.length, if term (k+t) = true then xs.getD t 0 else 0
  | [], k => by simp [cntMono]
  | x :: xs, k => by
      cases h : term k with
      | true =>
        rw [cntMono, h, cond_true, sumL_eq]
        apply Finset.sum_congr rfl
        intro t _
        rw [if_pos (mono_add hm h t)]
      | false =>
        rw [cntMono, h, cond_false, Nat.mul_zero, Nat.zero_add, cntMono_eq term hm xs (k+1),
          List.length_cons, Finset.sum_range_succ']
        simp only [Nat.add_zero, h, Bool.false_eq_true, ↓reduceIte]
        apply Finset.sum_congr rfl
        intro t _
        rw [List.getD_cons_succ, show k+1+t = k+(t+1) by omega]

theorem tail_getD (l : List ℕ) (t : ℕ) : l.tail.getD t 0 = l.getD (t+1) 0 := by
  cases l <;> simp

/-- Gate shape: monotone in the weight and passing along the diagonal. -/
structure GateShape (g : ℕ → ℕ → Bool) : Prop where
  mono : ∀ i k, g i k = true → g i (k+1) = true
  diag : ∀ i k, g i k = true → g (i+1) (k+1) = true

/-- A band `row` holds the entries of weights `o, …, m` of the row of length `m`. -/
def BandOK (g : ℕ → ℕ → Bool) (m o : ℕ) (row : List ℕ) : Prop :=
  o ≤ m ∧ g m o = true ∧ row.length = m+1-o ∧ (∀ t, row.getD t 0 = ballotCount g m (o+t)) ∧
    (∀ k, k < o → ballotCount g m k = 0)

theorem bandStep_get {g : ℕ → ℕ → Bool} {m o : ℕ} {row : List ℕ} (h : BandOK g m o row)
    (t : ℕ) (ht : g (m+1) (o+t) = true) :
    (bandStep 0 row).getD t 0 = ballotCount g (m+1) (o+t) := by
  obtain ⟨hom, -, hl, hg, hz⟩ := h
  rw [bandStep_getD]
  cases t with
  | zero =>
    rw [if_pos (Nat.zero_le _), List.getD_cons_zero, Nat.zero_add, hg, Nat.add_zero]
    rw [Nat.add_zero] at ht
    cases o with
    | zero => simp [bc_succ_zero, ht]
    | succ j => simp [bc_succ_succ, ht, hz j (by omega)]
  | succ s =>
    rw [List.getD_cons_succ, hg, hg, show o + (s+1) = (o+s)+1 by omega, bc_succ_succ]
    rw [show o + (s+1) = (o+s)+1 by omega] at ht
    rw [if_pos ht]
    by_cases hs : s + 1 ≤ row.length
    · rw [if_pos hs, Nat.add_comm]
    · simp [hs, bc_eq_zero g m (o+s+1) (by omega), bc_eq_zero g m (o+s) (by omega)]

theorem band_zero (g : ℕ → ℕ → Bool) (h0 : g 0 0 = true) : BandOK g 0 0 [1] :=
  ⟨le_rfl, h0, rfl, fun t => by cases t <;> simp [bc_zero], fun k hk => absurd hk (by omega)⟩

theorem band_step_pass {g : ℕ → ℕ → Bool} (hs : GateShape g) {m o : ℕ} {row : List ℕ}
    (h : BandOK g m o row) (hp : g (m+1) o = true) :
    BandOK g (m+1) o (bandStep 0 row) := by
  refine ⟨by have := h.1; omega, hp, ?_, fun t => bandStep_get h t (mono_add (hs.mono (m+1)) hp t), ?_⟩
  · rw [bandStep_length, h.2.2.1]; have := h.1; omega
  · intro k hk
    cases k with
    | zero => rw [bc_succ_zero, h.2.2.2.2 0 hk]; simp
    | succ j => rw [bc_succ_succ, h.2.2.2.2 (j+1) hk, h.2.2.2.2 j (by omega)]; simp

theorem band_step_fail {g : ℕ → ℕ → Bool} (hs : GateShape g) {m o : ℕ} {row : List ℕ}
    (h : BandOK g m o row) (hp : g (m+1) o = false) :
    BandOK g (m+1) (o+1) (bandStep 0 row).tail := by
  have hd : g (m+1) (o+1) = true := hs.diag m o h.2.1
  refine ⟨by have := h.1; omega, hd, ?_, fun t => ?_, ?_⟩
  · rw [List.length_tail, bandStep_length, h.2.2.1]; have := h.1; omega
  · rw [tail_getD, show o + 1 + t = o + (t+1) by omega]
    exact bandStep_get h (t+1) (by rw [show o + (t+1) = o+1+t by omega]; exact mono_add (hs.mono (m+1)) hd t)
  · intro k hk
    by_cases hko : k < o
    · cases k with
      | zero => rw [bc_succ_zero, h.2.2.2.2 0 hko]; simp
      | succ j => rw [bc_succ_succ, h.2.2.2.2 (j+1) hko, h.2.2.2.2 j (by omega)]; simp
    · have hk' : k = o := by omega
      rw [hk']
      cases o with
      | zero => rw [bc_succ_zero, hp]; simp
      | succ j => rw [bc_succ_succ, hp]; simp

/-- Banded pass with accumulated rounded masses. -/
def bloop (g term : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel+1, n, o, row, acc =>
      if acc + rnd (cntMono (term n) o row) n = 0 then
        cond (g (n+1) o)
          (bloop g term fuel (n+1) o (bandStep 0 row) (acc + rnd (cntMono (term n) o row) n))
          (bloop g term fuel (n+1) (o+1) (bandStep 0 row).tail (acc + rnd (cntMono (term n) o row) n))
      else
        cond (g (n+1) o)
          (bloop g term fuel (n+1) o (bandStep 0 row) (acc + rnd (cntMono (term n) o row) n))
          (bloop g term fuel (n+1) (o+1) (bandStep 0 row).tail (acc + rnd (cntMono (term n) o row) n))

theorem bloop_zero (g term : ℕ → ℕ → Bool) (n o : ℕ) (row : List ℕ) (acc : ℕ) :
    bloop g term 0 n o row acc = acc := rfl

theorem bloop_succ (g term : ℕ → ℕ → Bool) (fuel n o : ℕ) (row : List ℕ) (acc : ℕ) :
    bloop g term (fuel+1) n o row acc =
      cond (g (n+1) o)
        (bloop g term fuel (n+1) o (bandStep 0 row) (acc + rnd (cntMono (term n) o row) n))
        (bloop g term fuel (n+1) (o+1) (bandStep 0 row).tail (acc + rnd (cntMono (term n) o row) n)) := by
  show (if _ then _ else _) = _
  exact ite_self _

theorem band_count {g : ℕ → ℕ → Bool} {term : ℕ → Bool} (hm : ∀ k, term k = true → term (k+1) = true)
    {m o : ℕ} {row : List ℕ} (h : BandOK g m o row) :
    cntMono term o row = ∑ k ∈ range (m+1), if term k = true then ballotCount g m k else 0 := by
  obtain ⟨hom, -, hl, hg, hz⟩ := h
  rw [cntMono_eq term hm, hl]
  conv_rhs => rw [show m + 1 = o + (m+1-o) by omega, Finset.sum_range_add]
  have hz' : ∑ k ∈ range o, (if term k = true then ballotCount g m k else 0) = 0 :=
    Finset.sum_eq_zero (fun k hk => by rw [hz k (Finset.mem_range.mp hk)]; simp)
  rw [hz', Nat.zero_add]
  apply Finset.sum_congr rfl
  intro t _
  rw [hg t]

theorem bloop_eq (g term : ℕ → ℕ → Bool) (hs : GateShape g)
    (hm : ∀ n k, term n k = true → term n (k+1) = true) (f : ℕ → ℕ)
    (hf : ∀ i, f i = ∑ k ∈ range (i+1), if term i k = true then ballotCount g i k else 0) :
    ∀ (fuel n o : ℕ) (row : List ℕ) (acc : ℕ), BandOK g n o row →
      bloop g term fuel n o row acc = acc + ∑ i ∈ range fuel, rnd (f (n+i)) (n+i)
  | 0, n, o, row, acc, _ => by rw [bloop_zero, Finset.sum_range_zero, Nat.add_zero]
  | fuel+1, n, o, row, acc, h => by
      have hc : cntMono (term n) o row = f n := by rw [band_count (hm n) h, hf n]
      have hs' : ∑ i ∈ range fuel, rnd (f (n+1+i)) (n+1+i) =
          ∑ i ∈ range fuel, rnd (f (n+(i+1))) (n+(i+1)) :=
        Finset.sum_congr rfl (fun i _ => by rw [show n+1+i = n+(i+1) by omega])
      rw [bloop_succ, Finset.sum_range_succ', hc]
      cases hp : g (n+1) o with
      | true =>
        rw [cond_true, bloop_eq g term hs hm f hf fuel (n+1) o _ _ (band_step_pass hs h hp), hs',
          Nat.add_zero]
        omega
      | false =>
        rw [cond_false, bloop_eq g term hs hm f hf fuel (n+1) (o+1) _ _ (band_step_fail hs h hp), hs',
          Nat.add_zero]
        omega

theorem gA_shape : GateShape gA := by
  constructor
  · intro i k hk
    change decide (1000 * 2^i < 1001 * 3^k) = true at hk
    change decide (1000 * 2^i < 1001 * 3^(k+1)) = true
    rw [decide_eq_true_eq] at hk ⊢
    rw [pow_succ]
    generalize 2^i = a at *
    generalize 3^k = b at *
    omega
  · intro i k hk
    change decide (1000 * 2^i < 1001 * 3^k) = true at hk
    change decide (1000 * 2^(i+1) < 1001 * 3^(k+1)) = true
    rw [decide_eq_true_eq] at hk ⊢
    rw [pow_succ, pow_succ]
    generalize 2^i = a at *
    generalize 3^k = b at *
    omega

theorem gW_shape : GateShape gW := by
  constructor
  · intro i k hk
    change decide (3996 * 2^i ≤ 9000 * 3^k) = true at hk
    change decide (3996 * 2^i ≤ 9000 * 3^(k+1)) = true
    rw [decide_eq_true_eq] at hk ⊢
    rw [pow_succ]
    generalize 2^i = a at *
    generalize 3^k = b at *
    omega
  · intro i k hk
    change decide (3996 * 2^i ≤ 9000 * 3^k) = true at hk
    change decide (3996 * 2^(i+1) ≤ 9000 * 3^(k+1)) = true
    rw [decide_eq_true_eq] at hk ⊢
    rw [pow_succ, pow_succ]
    generalize 2^i = a at *
    generalize 3^k = b at *
    omega

theorem tA_mono (n k : ℕ) (h : tA n k = true) : tA n (k+1) = true := by
  change decide (999 * 9 * 196609 * 2^n ≤ 1000 * 3^k) = true at h
  change decide (999 * 9 * 196609 * 2^n ≤ 1000 * 3^(k+1)) = true
  rw [decide_eq_true_eq] at h ⊢
  rw [pow_succ]
  generalize 2^n = a at *
  generalize 3^k = b at *
  omega

theorem tW_mono (n k : ℕ) (_ : tW n k = true) : tW n (k+1) = true := rfl

theorem sumA_band (N : ℕ) : ∑ i ∈ range N, roundedMass A i = bloop gA tA N 0 0 [1] 0 := by
  rw [bloop_eq gA tA gA_shape tA_mono A A_eq N 0 0 [1] 0 (band_zero gA (by decide)), Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.zero_add]
  rfl

theorem sumW_band (N : ℕ) : ∑ i ∈ range N, roundedMass W i = bloop gW tW N 0 0 [1] 0 := by
  rw [bloop_eq gW tW gW_shape tW_mono W W_eq N 0 0 [1] 0 (band_zero gW (by decide)), Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.zero_add]
  rfl

/-- The finite certificate `finiteA` of `RowZeroBallotConvolution.inequality_of_certificate`,
evaluated by the kernel: the rounded masses of `A` for lengths `0..3000` sum to at most
`3300000000` (units of `10^-12`; the exact sum is `3277414228`). -/
set_option maxHeartbeats 0 in
theorem finiteA : ∑ i ∈ range 3001, roundedMass A i ≤ 3300000000 := by
  rw [sumA_band]; decide +kernel

#print axioms sumA_band
#print axioms sumW_band
#print axioms finiteA

end CollatzConjecture.RowZeroBallotBand
