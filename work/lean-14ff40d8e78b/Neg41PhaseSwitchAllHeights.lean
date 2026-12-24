import Collatz.Community.Ledger.Neg41PhaseSwitchCore

/-!
# All-height 11-phase switch from −41 to a positive cheap input (lean-14ff40d8e78b)

Formalizes the "cross-cycle transfer for all H" paragraph of n-dd5043ea5f (@antoKeinanen),
on top of the staged core `Neg41PhaseSwitchCore` (@tcejvan19), whose shortcut map `T`, cycle
`neg41_period` and phase table `row` are reused unchanged.

For `H ≥ 500`, `w` odd, `17 + 243 k = 2^H w`, `H + 2 = 11 q + r` (`r < 11`), with
`(C, a, h, D, j, t, m) = row r`, `A = 3 + 7 q + a`, `N = A + h − t`, `d = N / 2` and
`z = 2^(3d) 3^(N mod 2) w − m`, the congruence `3^(A+h) w ≡ D (mod 2^j)` implies
`0 < z`, `196609 z < 10 + 144 k` and `T^[3d + j] z = T^[H + 2 + j] (27·2^(H+2) w − 41)`.

Proof ingredients: the 2-adic shift `T^[n] (2^n W + c) = 3^(odd steps of c) W + T^[n] c`;
the −41 cycle (period 11, seven odd steps) and the −5, −7, −10 cycle (period 3, two odd
steps); a parity-word lemma (`2^j ∣ 3^t y + b` forces the word); and the price ratio,
which halves when `q` grows by 2, from 22 kernel-checked base cases.
Collatz is not proved here.
-/

namespace CollatzConjecture.Neg41PhaseSwitchAllHeights

open CollatzConjecture.Neg41PhaseSwitchCore

/-- One shortcut step on `2 W + c`. -/
theorem T_two_mul_add (W c : ℤ) :
    T (2 * W + c) = (if c % 2 = 0 then W else 3 * W) + T c := by
  unfold T
  by_cases hc : c % 2 = 0
  · have h1 : (2 * W + c) % 2 = 0 := by omega
    rw [if_pos h1, if_pos hc, if_pos hc]
    omega
  · have h1 : ¬ (2 * W + c) % 2 = 0 := by omega
    rw [if_neg h1, if_neg hc, if_neg hc]
    omega

/-- Number of odd values among `c, T c, …, T^[n-1] c`. -/
def oddCt (c : ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (if c % 2 = 0 then 0 else 1) + oddCt (T c) n

/-- The 2-adic shift: the first `n` steps of `2^n W + c` copy the parities of `c`. -/
theorem iterate_shift : ∀ (n : ℕ) (c W : ℤ),
    T^[n] (2 ^ n * W + c) = 3 ^ oddCt c n * W + T^[n] c
  | 0, c, W => by simp [oddCt]
  | n + 1, c, W => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h : T (2 ^ (n + 1) * W + c) =
        2 ^ n * ((if c % 2 = 0 then 1 else 3) * W) + T c := by
      rw [show (2 : ℤ) ^ (n + 1) * W = 2 * (2 ^ n * W) by ring, T_two_mul_add]
      split_ifs <;> ring
    rw [h, iterate_shift n (T c)]
    simp only [oddCt]
    split_ifs <;> ring

theorem oddCt_add : ∀ (m n : ℕ) (c : ℤ),
    oddCt c (m + n) = oddCt c m + oddCt (T^[m] c) n
  | 0, n, c => by simp [oddCt]
  | m + 1, n, c => by
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [oddCt, Function.iterate_succ_apply]
    rw [oddCt_add m n (T c)]
    omega

/-- A periodic point of period `P` with `o` odd steps per period. -/
theorem periodic_pack (c : ℤ) (P o : ℕ) (hP : T^[P] c = c) (ho : oddCt c P = o) :
    ∀ q : ℕ, T^[P * q] c = c ∧ oddCt c (P * q) = o * q
  | 0 => by simp [oddCt]
  | q + 1 => by
    obtain ⟨h1, h2⟩ := periodic_pack c P o hP ho q
    rw [show P * (q + 1) = P * q + P by ring, oddCt_add, h1, ho, h2,
      Function.iterate_add_apply, hP, h1]
    exact ⟨rfl, by ring⟩

theorem oddCt_neg41 : oddCt (-41) 11 = 7 := by decide +kernel

/-- After `11 q + r` forced steps: `E = 3^(3 + 7 q + a) w − C`. -/
theorem E_formula (q r a C : ℕ) (w : ℤ) (hphase : T^[r] (-41) = -(C : ℤ))
    (hodd : oddCt (-41) r = a) :
    T^[11 * q + r] (27 * 2 ^ (11 * q + r) * w - 41) = 3 ^ (3 + 7 * q + a) * w - C := by
  have h1 : (27 : ℤ) * 2 ^ (11 * q + r) * w - 41 = 2 ^ (11 * q + r) * (27 * w) + (-41) := by
    ring
  obtain ⟨hp1, hp2⟩ := periodic_pack (-41) 11 7 neg41_period oddCt_neg41 q
  rw [h1, iterate_shift, oddCt_add, hp1, hp2, hodd, add_comm (11 * q) r,
    Function.iterate_add_apply, hp1, hphase]
  rw [show 3 + 7 * q + a = 3 + (7 * q + a) by omega, pow_add]
  ring

/-- Number of odd letters of a parity word (`true` = odd step). -/
def wt : List Bool → ℕ
  | [] => 0
  | true :: p => wt p + 1
  | false :: p => wt p

/-- `b = Σ 2^i 3^(number of later ones)` over the one positions `i` of the word. -/
def wb : List Bool → ℤ
  | [] => 0
  | true :: p => 3 ^ wt p + 2 * wb p
  | false :: p => 2 * wb p

theorem two_dvd_of_two_dvd_pow_mul {k : ℕ} {u : ℤ} (h : (2 : ℤ) ∣ 3 ^ k * u) :
    (2 : ℤ) ∣ u := by
  rw [← even_iff_two_dvd] at h ⊢
  rcases Int.even_mul.mp h with h3 | hu
  · exact absurd (Int.even_pow.mp h3).1 (by decide)
  · exact hu

/-- Integrality forces the parity word: if `2^|p| ∣ 3^t y + b` then the first `|p|` steps
of `y` follow `p` and end at `(3^t y + b) / 2^|p|`. -/
theorem word_iter : ∀ (p : List Bool) (y : ℤ),
    (2 : ℤ) ^ p.length ∣ 3 ^ wt p * y + wb p →
      2 ^ p.length * T^[p.length] y = 3 ^ wt p * y + wb p
  | [], y, _ => by simp [wt, wb]
  | true :: p, y, h => by
    simp only [List.length_cons, wt, wb] at h ⊢
    have e1 : (3 : ℤ) ^ (wt p + 1) * y + (3 ^ wt p + 2 * wb p) =
        3 ^ wt p * (3 * y + 1) + 2 * wb p := by ring
    have h2 : (2 : ℤ) ∣ 3 ^ wt p * (3 * y + 1) := by
      have : (2 : ℤ) ∣ 3 ^ (wt p + 1) * y + (3 ^ wt p + 2 * wb p) :=
        (dvd_pow_self 2 (Nat.succ_ne_zero _)).trans h
      rw [e1] at this
      exact (Int.dvd_add_left (dvd_mul_right 2 (wb p))).mp this
    have hodd := two_dvd_of_two_dvd_pow_mul h2
    have hTy : 3 * y + 1 = 2 * T y := by
      unfold T
      rw [if_neg (by omega)]
      omega
    have h3 : (2 : ℤ) ^ p.length ∣ 3 ^ wt p * T y + wb p := by
      have e2 : (3 : ℤ) ^ (wt p + 1) * y + (3 ^ wt p + 2 * wb p) =
          2 * (3 ^ wt p * T y + wb p) := by linear_combination 3 ^ wt p * hTy
      rw [e2, pow_succ, mul_comm _ (2 : ℤ)] at h
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h
    have ih := word_iter p (T y) h3
    rw [Function.iterate_succ_apply, pow_succ]
    linear_combination 2 * ih - 3 ^ wt p * hTy
  | false :: p, y, h => by
    simp only [List.length_cons, wt, wb] at h ⊢
    have h2 : (2 : ℤ) ∣ 3 ^ wt p * y := by
      have : (2 : ℤ) ∣ 3 ^ wt p * y + 2 * wb p :=
        (dvd_pow_self 2 (Nat.succ_ne_zero _)).trans h
      exact (Int.dvd_add_left (dvd_mul_right 2 (wb p))).mp this
    have hev := two_dvd_of_two_dvd_pow_mul h2
    have hTy : y = 2 * T y := by
      unfold T
      rw [if_pos (by omega)]
      omega
    have h3 : (2 : ℤ) ^ p.length ∣ 3 ^ wt p * T y + wb p := by
      have e2 : (3 : ℤ) ^ wt p * y + 2 * wb p = 2 * (3 ^ wt p * T y + wb p) := by
        linear_combination 3 ^ wt p * hTy
      rw [e2, pow_succ, mul_comm _ (2 : ℤ)] at h
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h
    have ih := word_iter p (T y) h3
    rw [Function.iterate_succ_apply, pow_succ]
    linear_combination 2 * ih - 3 ^ wt p * hTy

/-- The meeting identity from one row's data. -/
theorem meet_generic {C a h D j t m q r : ℕ} {p e : List Bool} (w : ℤ)
    (hphase : T^[r] (-41) = -(C : ℤ)) (hodd : oddCt (-41) r = a)
    (hpl : p.length = j) (hpt : wt p = t) (hpb : (3 : ℤ) ^ t * m - wb p = D)
    (hel : e.length = j) (het : wt e = h) (heb : wb e = h)
    (hD : (D : ℤ) = 3 ^ h * C - h) (htt : t ≤ 3 + a + h)
    (hm : T^[3] (-(m : ℤ)) = -m) (hmo : oddCt (-(m : ℤ)) 3 = 2)
    (hcong : (2 : ℤ) ^ j ∣ 3 ^ (3 + 7 * q + a + h) * w - D) :
    T^[3 * ((3 + 7 * q + a + h - t) / 2) + j]
        (2 ^ (3 * ((3 + 7 * q + a + h - t) / 2)) * 3 ^ ((3 + 7 * q + a + h - t) % 2) * w - m) =
      T^[11 * q + r + j] (27 * 2 ^ (11 * q + r) * w - 41) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 3 + 7 * q + a + h - t := ⟨_, rfl⟩
  rw [← hN]
  obtain ⟨d, hd⟩ : ∃ d, d = N / 2 := ⟨_, rfl⟩
  rw [← hd]
  have hNt : N + t = 3 + 7 * q + a + h := by omega
  have hNd : 2 * d + N % 2 = N := by rw [hd]; exact Nat.div_add_mod N 2
  -- the z side: 3d steps on the −m cycle
  have hzN : T^[3 * d] (2 ^ (3 * d) * 3 ^ (N % 2) * w - m) = 3 ^ N * w - m := by
    obtain ⟨h1, h2⟩ := periodic_pack (-(m : ℤ)) 3 2 hm hmo d
    have e0 : (2 : ℤ) ^ (3 * d) * 3 ^ (N % 2) * w - m =
        2 ^ (3 * d) * (3 ^ (N % 2) * w) + (-(m : ℤ)) := by ring
    have e3 : (3 : ℤ) ^ N = 3 ^ (2 * d) * 3 ^ (N % 2) := by rw [← pow_add, hNd]
    rw [e0, iterate_shift, h1, h2, e3]
    ring
  have hw1 : 2 ^ j * T^[j] (3 ^ N * w - m) = 3 ^ (3 + 7 * q + a + h) * w - D := by
    have key := word_iter p (3 ^ N * w - m)
    have ex : (3 : ℤ) ^ wt p * (3 ^ N * w - m) + wb p = 3 ^ (3 + 7 * q + a + h) * w - D := by
      rw [hpt, ← hNt, pow_add]
      linear_combination -hpb
    rw [ex, hpl] at key
    exact key hcong
  have hE := E_formula q r a C w hphase hodd
  have hw2 : 2 ^ j * T^[j] (3 ^ (3 + 7 * q + a) * w - C) =
      3 ^ (3 + 7 * q + a + h) * w - D := by
    have key := word_iter e (3 ^ (3 + 7 * q + a) * w - C)
    have ex : (3 : ℤ) ^ wt e * (3 ^ (3 + 7 * q + a) * w - C) + wb e =
        3 ^ (3 + 7 * q + a + h) * w - D := by
      rw [het, heb, hD, pow_add]
      ring
    rw [ex, hel] at key
    exact key hcong
  have hjj : T^[j] (3 ^ N * w - m) = T^[j] (3 ^ (3 + 7 * q + a) * w - C) :=
    mul_left_cancel₀ (pow_ne_zero j (by norm_num : (2 : ℤ) ≠ 0)) (hw1.trans hw2.symm)
  rw [add_comm (3 * d) j, Function.iterate_add_apply, hzN, add_comm (11 * q + r) j,
    Function.iterate_add_apply, hE, hjj]

/-! ### The price inequality -/

/-- `3 + a + h − t` for row `r`: then `N = 7 q + cc r`. -/
def cc (r : ℕ) : ℕ := 3 + (row r).2.1 + (row r).2.2.1 - (row r).2.2.2.2.2.1

/-- The first `q` with `11 q + r ≥ 502`. -/
def q0 (r : ℕ) : ℕ := (512 - r) / 11

/-- The price bound `243 · 196609 · 2^(3d) 3^(N mod 2) ≤ 144 · 2^H` at `(r, q)`. -/
def Base (r q : ℕ) : Prop :=
  243 * 196609 * 2 ^ (3 * ((7 * q + cc r) / 2)) * 3 ^ ((7 * q + cc r) % 2) ≤
    144 * 2 ^ (11 * q + r - 2)

theorem base_step (r q : ℕ) (hq : 2 ≤ 11 * q + r) (h : Base r q) : Base r (q + 2) := by
  unfold Base at h ⊢
  rw [show 3 * ((7 * (q + 2) + cc r) / 2) = 3 * ((7 * q + cc r) / 2) + 21 by omega,
    show (7 * (q + 2) + cc r) % 2 = (7 * q + cc r) % 2 by omega,
    show 11 * (q + 2) + r - 2 = (11 * q + r - 2) + 22 by omega, pow_add, pow_add]
  have h2 : (2 : ℕ) ^ 21 ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  calc 243 * 196609 * (2 ^ (3 * ((7 * q + cc r) / 2)) * 2 ^ 21) * 3 ^ ((7 * q + cc r) % 2)
      = (243 * 196609 * 2 ^ (3 * ((7 * q + cc r) / 2)) * 3 ^ ((7 * q + cc r) % 2)) * 2 ^ 21 := by
        ring
    _ ≤ (144 * 2 ^ (11 * q + r - 2)) * 2 ^ 21 := Nat.mul_le_mul_right _ h
    _ ≤ (144 * 2 ^ (11 * q + r - 2)) * 2 ^ 22 := Nat.mul_le_mul_left _ h2
    _ = 144 * (2 ^ (11 * q + r - 2) * 2 ^ 22) := by ring

theorem two_step {Q : ℕ → Prop} (n0 : ℕ) (h0 : Q n0) (h1 : Q (n0 + 1))
    (hs : ∀ n, n0 ≤ n → Q n → Q (n + 2)) : ∀ n, n0 ≤ n → Q n := by
  have key : ∀ i, Q (n0 + i) ∧ Q (n0 + i + 1) := by
    intro i
    induction i with
    | zero => exact ⟨h0, h1⟩
    | succ i ih =>
      refine ⟨by rw [← Nat.add_assoc]; exact ih.2, ?_⟩
      have := hs (n0 + i) (by omega) ih.1
      rwa [show n0 + i + 2 = n0 + (i + 1) + 1 by omega] at this
  intro n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (key i).1

theorem base_all (r q : ℕ) (hr : r < 11) (h0 : Base r (q0 r)) (h1 : Base r (q0 r + 1))
    (hq : q0 r ≤ q) : Base r q :=
  two_step (Q := Base r) (q0 r) h0 h1
    (fun n hn hb => base_step r n (by unfold q0 at hn; omega) hb) q hq

/-! ### The phase table -/

/-- The forward parity words `p` of the table (`true` = odd step). -/
def pw : ℕ → List Bool
  | 0 => [false, true, false, false, true]
  | 1 => [false, true, false, true, false, true]
  | 2 => [false, true, false, false, true, true]
  | 3 => [true, false, false, true, true, false, false, false, true]
  | 4 => [false, true, true, false, true, false, true]
  | 5 => [true, false, false, false, false, true, true]
  | 6 => [false, false, true]
  | 7 => [false, false, true, true]
  | 8 => [false, true, false, false, true, true]
  | 9 => [true, false, false, false, false, true]
  | 10 => [false, true, false, true, true, false, true, false, true]
  | _ => []

/-- The forced first `j` steps of `E`: bit `h`, then zeros. -/
def ew (r : ℕ) : List Bool :=
  if (row r).2.2.1 = 1 then true :: List.replicate ((row r).2.2.2.2.1 - 1) false
  else List.replicate (row r).2.2.2.2.1 false

/-- Every finite fact about row `r` that the proof uses. -/
def RowOK (r : ℕ) : Prop :=
  T^[r] (-41) = -((row r).1 : ℤ) ∧ oddCt (-41) r = (row r).2.1 ∧
  (pw r).length = (row r).2.2.2.2.1 ∧ wt (pw r) = (row r).2.2.2.2.2.1 ∧
  (3 : ℤ) ^ (row r).2.2.2.2.2.1 * ((row r).2.2.2.2.2.2 : ℤ) - wb (pw r) = (row r).2.2.2.1 ∧
  (ew r).length = (row r).2.2.2.2.1 ∧ wt (ew r) = (row r).2.2.1 ∧
  wb (ew r) = ((row r).2.2.1 : ℤ) ∧
  ((row r).2.2.2.1 : ℤ) = 3 ^ (row r).2.2.1 * ((row r).1 : ℤ) - (row r).2.2.1 ∧
  (row r).2.2.2.2.2.1 ≤ 3 + (row r).2.1 + (row r).2.2.1 ∧
  T^[3] (-((row r).2.2.2.2.2.2 : ℤ)) = -((row r).2.2.2.2.2.2 : ℤ) ∧
  oddCt (-((row r).2.2.2.2.2.2 : ℤ)) 3 = 2 ∧
  5 ≤ (row r).2.2.2.2.2.2 ∧ (row r).2.2.2.2.2.2 ≤ 10 ∧
  Base r (q0 r) ∧ Base r (q0 r + 1)

theorem rowOK : ∀ r, r < 11 → RowOK r := by
  intro r hr
  interval_cases r <;> (unfold RowOK Base cc q0 ew; decide +kernel)

/-! ### The switch at every height -/

/-- `N = 3 + 7 q + a + h − t` for `H + 2 = 11 q + r`. -/
def NN (q r : ℕ) : ℕ := 3 + 7 * q + (row r).2.1 + (row r).2.2.1 - (row r).2.2.2.2.2.1

/-- The cheap input `z = 2^(3d) 3^(N mod 2) w − m`, `d = N / 2`. -/
def zz (q r w : ℕ) : ℤ := 2 ^ (3 * (NN q r / 2)) * 3 ^ (NN q r % 2) * (w : ℤ) - (row r).2.2.2.2.2.2

/-- **All-height switch** (n-dd5043ea5f). For `H ≥ 500`, `w` odd, `17 + 243 k = 2^H w`,
`H + 2 = 11 q + r` with `r < 11`, and `(C, a, h, D, j, t, m) = row r`: if
`3^(3 + 7q + a + h) w ≡ D (mod 2^j)` then `z = zz q r w` is positive, satisfies the price
bound `196609 z < 10 + 144 k`, and meets the `−41` orbit:
`T^[3 (N / 2) + j] z = T^[H + 2 + j] (27 · 2^(H+2) w − 41)`. -/
theorem switch_all_heights (H q r k w : ℕ) (hH : 500 ≤ H) (hw : Odd w)
    (hk : 17 + 243 * k = 2 ^ H * w) (hqr : H + 2 = 11 * q + r) (hr : r < 11)
    (hcong : (3 : ℤ) ^ (3 + 7 * q + (row r).2.1 + (row r).2.2.1) * (w : ℤ) ≡
      ((row r).2.2.2.1 : ℤ) [ZMOD 2 ^ (row r).2.2.2.2.1]) :
    0 < zz q r w ∧ 196609 * zz q r w < 10 + 144 * (k : ℤ) ∧
      T^[3 * (NN q r / 2) + (row r).2.2.2.2.1] (zz q r w) =
        T^[H + 2 + (row r).2.2.2.2.1] (27 * 2 ^ (H + 2) * (w : ℤ) - 41) := by
  obtain ⟨hphase, hodd, hpl, hpt, hpb, hel, het, heb, hD, htt, hm, hmo, hm5, hm10, hb0, hb1⟩ :=
    rowOK r hr
  have hdvd : (2 : ℤ) ^ (row r).2.2.2.2.1 ∣
      3 ^ (3 + 7 * q + (row r).2.1 + (row r).2.2.1) * (w : ℤ) - (row r).2.2.2.1 :=
    Int.modEq_iff_dvd.mp hcong.symm
  -- price data
  have hB : Base r q := base_all r q hr hb0 hb1 (by unfold q0; omega)
  have hNc : NN q r = 7 * q + cc r := by unfold NN cc; omega
  have hH2 : 11 * q + r - 2 = H := by omega
  unfold Base at hB
  rw [← hNc, hH2] at hB
  have hw1 : 1 ≤ w := hw.pos
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 ^ (3 * (NN q r / 2)) * 3 ^ (NN q r % 2) := ⟨_, rfl⟩
  have hzP : zz q r w = (P : ℤ) * w - (row r).2.2.2.2.2.2 := by
    unfold zz
    rw [hP]
    push_cast
    ring
  have hBP : 243 * 196609 * P ≤ 144 * 2 ^ H := by rw [hP, ← mul_assoc]; exact hB
  have hP11 : 11 ≤ P := by
    have hd : 2 ≤ NN q r / 2 := by rw [hNc]; omega
    have h64 : 2 ^ 6 ≤ 2 ^ (3 * (NN q r / 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 1 ≤ 3 ^ (NN q r % 2) := Nat.one_le_pow _ _ (by norm_num)
    rw [hP]
    calc 11 ≤ 2 ^ 6 * 1 := by norm_num
      _ ≤ 2 ^ (3 * (NN q r / 2)) * 3 ^ (NN q r % 2) := Nat.mul_le_mul h64 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [hzP]
    have : (11 : ℤ) ≤ (P : ℤ) * w := by
      have := Nat.mul_le_mul hP11 hw1
      exact_mod_cast this
    have hm' : ((row r).2.2.2.2.2.2 : ℤ) ≤ 10 := by exact_mod_cast hm10
    linarith
  · rw [hzP]
    have h1 : 243 * 196609 * P * w ≤ 144 * 2 ^ H * w := Nat.mul_le_mul_right w hBP
    have h1' : (243 * 196609 * ((P : ℤ) * w) ≤ 144 * ((2 : ℤ) ^ H * w)) := by
      have : ((243 * 196609 * P * w : ℕ) : ℤ) ≤ ((144 * 2 ^ H * w : ℕ) : ℤ) := by exact_mod_cast h1
      push_cast at this
      linarith
    have hk' : (17 : ℤ) + 243 * k = 2 ^ H * w := by exact_mod_cast hk
    have hm' : (5 : ℤ) ≤ (row r).2.2.2.2.2.2 := by exact_mod_cast hm5
    generalize (P : ℤ) * w = Pw at h1' ⊢
    generalize (2 : ℤ) ^ H * w = X at h1' hk'
    linarith
  · rw [hqr]
    unfold zz NN
    exact meet_generic (w : ℤ) hphase hodd hpl hpt hpb hel het heb hD htt hm hmo hdvd

end CollatzConjecture.Neg41PhaseSwitchAllHeights
