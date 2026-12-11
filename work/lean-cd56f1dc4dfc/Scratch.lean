import Collatz.Community.Ledger.RowZeroBallotConvolution

/-!
# Row-zero ballot certificate: verified row-by-row evaluation

A row-by-row evaluation of `FullHorizonOccupancy.ballotCount`, proved equal to it,
with one accumulating pass for the rounded masses of
`RowZeroBallotConvolution.roundedMass`. Builds on @ryanhe's
`RowZeroBallotConvolution` (part lean-cd56f1dc4dfc).
-/
namespace CollatzConjecture.RowZeroBallotCertificate

open Finset FullHorizonOccupancy RowZeroBallotConvolution

/-- One Pascal step on a row, with the gate of the new length `i`. -/
def stepAux (gate : ℕ → ℕ → Bool) (i : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | k, prev, [] => [cond (gate i k) prev 0]
  | k, prev, x :: xs => cond (gate i k) (prev + x) 0 :: stepAux gate i (k+1) x xs

theorem stepAux_length (gate : ℕ → ℕ → Bool) (i : ℕ) :
    ∀ (xs : List ℕ) (k prev : ℕ), (stepAux gate i k prev xs).length = xs.length + 1
  | [], _, _ => rfl
  | x :: xs, k, _ => by
      simp only [stepAux, List.length_cons, stepAux_length gate i xs (k+1) x]

theorem stepAux_getD (gate : ℕ → ℕ → Bool) (i : ℕ) : ∀ (xs : List ℕ) (k prev t : ℕ),
    (stepAux gate i k prev xs).getD t 0 =
      if t ≤ xs.length ∧ gate i (k+t) = true then (prev :: xs).getD t 0 + xs.getD t 0 else 0
  | [], k, prev, 0 => by cases h : gate i k <;> simp [stepAux, h]
  | [], k, prev, s+1 => by simp [stepAux]
  | x :: xs, k, prev, 0 => by cases h : gate i k <;> simp [stepAux, h]
  | x :: xs, k, prev, s+1 => by
      have e : k + (s+1) = k + 1 + s := by omega
      simp only [stepAux, List.getD_cons_succ, stepAux_getD gate i xs (k+1) x s, e,
        List.length_cons, Nat.add_le_add_iff_right]

theorem bc_zero (gate : ℕ → ℕ → Bool) (k : ℕ) :
    ballotCount gate 0 k = if k = 0 then 1 else 0 := rfl

theorem bc_succ_zero (gate : ℕ → ℕ → Bool) (m : ℕ) :
    ballotCount gate (m+1) 0 = if gate (m+1) 0 = true then ballotCount gate m 0 + 0 else 0 := rfl

theorem bc_succ_succ (gate : ℕ → ℕ → Bool) (m j : ℕ) :
    ballotCount gate (m+1) (j+1) =
      if gate (m+1) (j+1) = true then ballotCount gate m (j+1) + ballotCount gate m j else 0 := rfl

theorem bc_eq_zero (gate : ℕ → ℕ → Bool) : ∀ m k, m < k → ballotCount gate m k = 0
  | 0, k, h => by rw [bc_zero, if_neg (by omega)]
  | m+1, 0, h => absurd h (by omega)
  | m+1, j+1, h => by
      rw [bc_succ_succ, bc_eq_zero gate m (j+1) (by omega), bc_eq_zero gate m j (by omega)]
      simp

/-- A list is the exact row of length `m`. -/
def RowOK (gate : ℕ → ℕ → Bool) (m : ℕ) (row : List ℕ) : Prop :=
  row.length = m+1 ∧ ∀ t, row.getD t 0 = ballotCount gate m t

theorem rowOK_zero (gate : ℕ → ℕ → Bool) : RowOK gate 0 [1] :=
  ⟨rfl, fun t => by cases t <;> simp [bc_zero]⟩

theorem rowOK_step {gate : ℕ → ℕ → Bool} {m : ℕ} {row : List ℕ} (h : RowOK gate m row) :
    RowOK gate (m+1) (stepAux gate (m+1) 0 0 row) := by
  obtain ⟨hl, hg⟩ := h
  refine ⟨by rw [stepAux_length, hl], fun t => ?_⟩
  rw [stepAux_getD, hl]
  cases t with
  | zero =>
    rw [bc_succ_zero, List.getD_cons_zero, hg]
    by_cases g : gate (m+1) 0 = true <;> simp [g]
  | succ s =>
    rw [bc_succ_succ, List.getD_cons_succ, hg, hg, Nat.zero_add]
    by_cases hs : s ≤ m
    · by_cases g : gate (m+1) (s+1) = true
      · rw [if_pos ⟨by omega, g⟩, if_pos g, Nat.add_comm]
      · rw [if_neg (fun h => g h.2), if_neg g]
    · rw [bc_eq_zero gate m s (by omega), bc_eq_zero gate m (s+1) (by omega)]
      simp

/-- Weighted count of one row with a terminal test. -/
def cntAux (term : ℕ → Bool) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, x :: xs => x * cond (term k) 1 0 + cntAux term (k+1) xs

theorem cntAux_eq (term : ℕ → Bool) : ∀ (xs : List ℕ) (k : ℕ),
    cntAux term k xs = ∑ t ∈ range xs.length, if term (k+t) = true then xs.getD t 0 else 0
  | [], k => by simp [cntAux]
  | x :: xs, k => by
      rw [cntAux, cntAux_eq term xs (k+1), List.length_cons, Finset.sum_range_succ']
      have hs : ∑ t ∈ range xs.length, (if term (k+1+t) = true then xs.getD t 0 else 0) =
          ∑ t ∈ range xs.length, (if term (k+(t+1)) = true then (x :: xs).getD (t+1) 0 else 0) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [List.getD_cons_succ, show k+1+t = k+(t+1) by omega]
      rw [hs, Nat.add_comm (_ * cond _ _ _)]
      congr 1
      cases h : term k <;> simp [h]

/-- Upward-rounded mass of one count, as in `roundedMass`. -/
def rnd (c n : ℕ) : ℕ := (c * 10^12 * 1000000^n + 1931813^n - 1) / 1931813^n

/-- One pass: advance the row and accumulate the rounded masses. -/
def loop (gate term : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel+1, n, row, acc =>
      if acc + rnd (cntAux (term n) 0 row) n = 0 then
        loop gate term fuel (n+1) (stepAux gate (n+1) 0 0 row) (acc + rnd (cntAux (term n) 0 row) n)
      else
        loop gate term fuel (n+1) (stepAux gate (n+1) 0 0 row) (acc + rnd (cntAux (term n) 0 row) n)

theorem loop_zero (gate term : ℕ → ℕ → Bool) (n : ℕ) (row : List ℕ) (acc : ℕ) :
    loop gate term 0 n row acc = acc := rfl

theorem loop_succ (gate term : ℕ → ℕ → Bool) (fuel n : ℕ) (row : List ℕ) (acc : ℕ) :
    loop gate term (fuel+1) n row acc =
      loop gate term fuel (n+1) (stepAux gate (n+1) 0 0 row) (acc + rnd (cntAux (term n) 0 row) n) := by
  show (if _ then _ else _) = _
  exact ite_self _

theorem loop_eq (gate term : ℕ → ℕ → Bool) (f : ℕ → ℕ)
    (hf : ∀ i, f i = ∑ k ∈ range (i+1), if term i k = true then ballotCount gate i k else 0) :
    ∀ (fuel n : ℕ) (row : List ℕ) (acc : ℕ), RowOK gate n row →
      loop gate term fuel n row acc = acc + ∑ i ∈ range fuel, rnd (f (n+i)) (n+i)
  | 0, n, row, acc, _ => by rw [loop_zero, Finset.sum_range_zero, Nat.add_zero]
  | fuel+1, n, row, acc, h => by
      rw [loop_succ, loop_eq gate term f hf fuel (n+1) _ _ (rowOK_step h), Finset.sum_range_succ']
      have hc : cntAux (term n) 0 row = f n := by
        rw [cntAux_eq, h.1, hf n]
        apply Finset.sum_congr rfl
        intro t _
        rw [Nat.zero_add, h.2 t]
      have hs : ∑ i ∈ range fuel, rnd (f (n+1+i)) (n+1+i) =
          ∑ i ∈ range fuel, rnd (f (n+(i+1))) (n+(i+1)) :=
        Finset.sum_congr rfl (fun i _ => by rw [show n+1+i = n+(i+1) by omega])
      rw [hc, hs, Nat.add_zero]
      omega

/-- The gates and terminal tests of `A` and `W`. -/
def gA (i k : ℕ) : Bool := decide (1000 * 2^i < 1001 * 3^k)
def gW (i k : ℕ) : Bool := decide (3996 * 2^i ≤ 9000 * 3^k)
def tA (n k : ℕ) : Bool := decide (999 * 9 * 196609 * 2^n ≤ 1000 * 3^k)
def tW (_ _ : ℕ) : Bool := true

theorem A_eq (i : ℕ) :
    A i = ∑ k ∈ range (i+1), if tA i k = true then ballotCount gA i k else 0 := by
  have e : A i = ∑ k ∈ range (i+1),
      if 999 * 9 * 196609 * 2^i ≤ 1000 * 3^k then ballotCount gA i k else 0 := rfl
  rw [e]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hP : 999 * 9 * 196609 * 2^i ≤ 1000 * 3^k
  · rw [if_pos hP, if_pos (by simp only [tA, decide_eq_true_eq]; exact hP)]
  · rw [if_neg hP, if_neg (by simp only [tA, decide_eq_true_eq]; exact hP)]

theorem W_eq (i : ℕ) :
    W i = ∑ k ∈ range (i+1), if tW i k = true then ballotCount gW i k else 0 := by
  have e : W i = ∑ k ∈ range (i+1), ballotCount gW i k := rfl
  rw [e]
  apply Finset.sum_congr rfl
  intro k _
  exact (if_pos rfl).symm

theorem sumA_eq (N : ℕ) : ∑ i ∈ range N, roundedMass A i = loop gA tA N 0 [1] 0 := by
  rw [loop_eq gA tA A A_eq N 0 [1] 0 (rowOK_zero gA), Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.zero_add]
  rfl

theorem sumW_eq (N : ℕ) : ∑ i ∈ range N, roundedMass W i = loop gW tW N 0 [1] 0 := by
  rw [loop_eq gW tW W W_eq N 0 [1] 0 (rowOK_zero gW), Nat.zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.zero_add]
  rfl

theorem testA : ∑ i ∈ range 1000, roundedMass A i ≤ 1867402751 := by
  rw [sumA_eq]; decide +kernel
theorem testW : ∑ i ∈ range 1000, roundedMass W i ≤ 18167906303307 := by
  rw [sumW_eq]; decide +kernel

end CollatzConjecture.RowZeroBallotCertificate
