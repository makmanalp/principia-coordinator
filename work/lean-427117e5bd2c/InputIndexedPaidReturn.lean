import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OriginalParentReturnWords

/-! # Input-indexed two-ended paid return on disjoint ternary parent cylinders

Formalizes @kelvinleung's construction in findings n-03389d5371 (part lean-427117e5bd2c)
for every `j`. Put `H = 48j+64`, `D_j = 32·32768^j`, `A_0 = 5`, `A_(j+1) = 81 A_j + 5462 D_j`.
For every `B = 10+144k` with `D_j B = A_j + 3^(H+4j) u` the sources
`y = 2^(H-7)·3^5·u - 1` and `z = 2^(H+1)·u - 1` are positive, pay the original wallet
`196609·y ≤ B`, `196609·z ≤ B`, and reach `T^(63j+62) y = B`, `T^(63j+70) z = 9B-1`
(`T = shortcutStep`), both clocks within the inclusive horizon `log2 B + 1`.
Hence `TriplingFullHorizonResidual.fullPair k = true`, the parent lies outside `Residual4`,
and `StepOn` holds on the whole family. Each `j`-th return reuses
`OriginalParentReturnWords.physical` (15 shortcut steps, both arms). The index is recovered
from the parent: `3^(4j+2) ∣ 32687B-5462` and `¬ 3^(4j+3) ∣ 32687B-5462`, so the cylinders
are pairwise disjoint; each cylinder has members above every bound.
The general `StepOn Residual4` remains open. -/

namespace CollatzConjecture.InputIndexedPaidReturn
open Function

def D (j : ℕ) : ℕ := 32*32768^j

def A : ℕ → ℕ
  | 0 => 5
  | j+1 => 81*A j + 5462*D j

def H (j : ℕ) : ℕ := 48*j+64

theorem D_eq (j : ℕ) : D j = 2^(15*j+5) := by
  show 32*32768^j = 2^(15*j+5)
  rw [pow_add, pow_mul]; norm_num [mul_comm]

theorem D_succ (j : ℕ) : D (j+1) = 32768*D j := by
  show 32*32768^(j+1) = 32768*(32*32768^j); ring

theorem D_pos (j : ℕ) : 0 < D j := by rw [D_eq]; positivity

theorem D_coprime (j : ℕ) : Nat.Coprime (D j) 3 := by
  rw [D_eq]; exact Nat.Coprime.pow_left _ (by norm_num)

theorem A_succ (j : ℕ) : A (j+1) = 81*A j + 5462*D j := rfl

theorem A_le_mod (j : ℕ) : A j ≤ D j ∧ A j % 9 = D j % 9 := by
  induction j with
  | zero => exact ⟨by decide, by decide⟩
  | succ j ih =>
    rw [A_succ, D_succ]
    obtain ⟨h1, h2⟩ := ih
    constructor <;> omega

theorem A_pos (j : ℕ) : 0 < A j := by
  cases j with
  | zero => decide
  | succ j => rw [A_succ]; have := D_pos j; omega

/-- `32687 A_j - 5462 D_j = -11349·81^j`. -/
theorem E_identity (j : ℕ) : 32687*A j + 11349*81^j = 5462*D j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [A_succ, D_succ, pow_succ]
    calc 32687*(81*A j + 5462*D j) + 11349*(81^j*81)
        = 81*(32687*A j + 11349*81^j) + 32687*5462*D j := by ring
      _ = 81*(5462*D j) + 32687*5462*D j := by rw [ih]
      _ = 5462*(32768*D j) := by ring

/-! ## Shortcut runs -/

private theorem ev (x : ℕ) (h : x % 2 = 0) : shortcutStep x = x/2 := by
  rw [shortcutStep, if_pos (Nat.even_iff.mpr h)]

private theorem od (x : ℕ) (h : x % 2 = 1) : shortcutStep x = (3*x+1)/2 := by
  have h' : ¬ Even x := by rw [Nat.even_iff]; omega
  rw [shortcutStep, if_neg h']

private theorem odd_step (N : ℕ) (hN : 0 < N) : shortcutStep (2*N-1) = 3*N-1 := by
  rw [od _ (by omega)]; omega

theorem odd_run (m : ℕ) : ∀ c, 0 < c → shortcutStep^[m] (2^m*c-1) = 3^m*c-1 := by
  induction m with
  | zero => intro c _; simp
  | succ m ih =>
    intro c hc
    have hp : 0 < 2^m*c := Nat.mul_pos (by positivity) hc
    rw [iterate_succ_apply, show 2^(m+1)*c = 2*(2^m*c) by ring, odd_step _ hp,
      show 3*(2^m*c) = 2^m*(3*c) by ring, ih _ (by omega), pow_succ]
    congr 1; ring

private theorem five_lower (n : ℕ) : shortcutStep^[5] (32*n+2) = 9*n+1 := by
  have s1 : shortcutStep (32*n+2) = 16*n+1 := by rw [ev _ (by omega)]; omega
  have s2 : shortcutStep (16*n+1) = 24*n+2 := by rw [od _ (by omega)]; omega
  have s3 : shortcutStep (24*n+2) = 12*n+1 := by rw [ev _ (by omega)]; omega
  have s4 : shortcutStep (12*n+1) = 18*n+2 := by rw [od _ (by omega)]; omega
  have s5 : shortcutStep (18*n+2) = 9*n+1 := by rw [ev _ (by omega)]; omega
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (32*n+2))))) = 9*n+1
  rw [s1, s2, s3, s4, s5]

private theorem five_upper (m : ℕ) : shortcutStep^[5] (96*m+80) = 9*m+8 := by
  have s1 : shortcutStep (96*m+80) = 48*m+40 := by rw [ev _ (by omega)]; omega
  have s2 : shortcutStep (48*m+40) = 24*m+20 := by rw [ev _ (by omega)]; omega
  have s3 : shortcutStep (24*m+20) = 12*m+10 := by rw [ev _ (by omega)]; omega
  have s4 : shortcutStep (12*m+10) = 6*m+5 := by rw [ev _ (by omega)]; omega
  have s5 : shortcutStep (6*m+5) = 9*m+8 := by rw [od _ (by omega)]; omega
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (96*m+80))))) = 9*m+8
  rw [s1, s2, s3, s4, s5]

/-- The two-ended seed at the top ancestor `B0` with `32 B0 = 5 + 3^(G+7) u`. -/
theorem seed (G u B0 : ℕ) (h : 32*B0 = 5 + 3^(G+7)*u) :
    shortcutStep^[G+5] (2^G*3^5*u-1) = B0 ∧ shortcutStep^[G+13] (2^(G+8)*u-1) = 9*B0-1 := by
  have h9 : 3^(G+7)*u = 9*(3^(G+5)*u) := by
    ring
  rw [h9] at h
  obtain ⟨V, hV⟩ : ∃ V, V = 3^(G+5)*u := ⟨_, rfl⟩
  rw [← hV] at h
  obtain ⟨n, hn, hB⟩ : ∃ n, V = 32*n+3 ∧ B0 = 9*n+1 := ⟨V/32, by omega, by omega⟩
  have up : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hV; omega)
  constructor
  · rw [show G+5 = 5+G by omega, iterate_add_apply, mul_assoc,
      odd_run G _ (Nat.mul_pos (by positivity) up),
      show 3^G*(3^5*u) = V by rw [hV]; ring, hn,
      show 32*n+3-1 = 32*n+2 by omega, five_lower, hB]
  · rw [show G+13 = 5+(G+8) by omega, iterate_add_apply, odd_run (G+8) _ up,
      show 3^(G+8)*u = 27*V by rw [hV]; ring, hn,
      show 27*(32*n+3)-1 = 96*(9*n)+80 by omega, five_upper, hB]
    omega

/-! ## Undoing the physical return `j` times -/

private theorem step_arith (d a X B : ℕ) (hd : Nat.Coprime d 3)
    (h : 32768*d*B = 81*a + 5462*d + 81*X) :
    ∃ t, B = 10+81*t ∧ d*(3978+32768*t) = a + X := by
  have hz : (d:ℤ)*(32768*B-5462) = 81*(a+X) := by
    have := congrArg (fun n : ℕ => (n:ℤ)) h
    push_cast at this
    linear_combination this
  have cop : IsCoprime (81:ℤ) (d:ℤ) := by
    have h81 : Nat.Coprime 81 d := by simpa using (Nat.Coprime.pow_right 4 hd).symm
    have := Nat.isCoprime_iff_coprime.mpr h81
    exact_mod_cast this
  have dv : (81:ℤ) ∣ (32768*(B:ℤ)-5462) :=
    cop.dvd_of_dvd_mul_left ⟨(a:ℤ)+X, hz⟩
  obtain ⟨c, hc⟩ := dv
  obtain ⟨t, rfl⟩ : ∃ t, B = 10+81*t := ⟨B/81, by omega⟩
  refine ⟨t, rfl, ?_⟩
  have h81 : (81:ℤ)*((d:ℤ)*(3978+32768*t)) = 81*((a:ℤ)+X) := by
    rw [← hz]; push_cast; ring
  have := mul_left_cancel₀ (by norm_num : (81:ℤ) ≠ 0) h81
  exact_mod_cast this

/-- From the `i`-th cylinder congruence, `i` reversed physical returns reach a top
ancestor `B0` with `32 B0 = 5 + 3^G u`, simultaneously on both arms. -/
theorem chain (G : ℕ) : ∀ i B u, D i * B = A i + 3^(G+4*i)*u →
    ∃ B0, 32*B0 = 5 + 3^G*u ∧ shortcutStep^[15*i] B0 = B ∧
      shortcutStep^[15*i] (9*B0-1) = 9*B-1 := by
  intro i
  induction i with
  | zero =>
    intro B u h
    refine ⟨B, ?_, rfl, rfl⟩
    change 32*32768^0*B = 5 + 3^(G+4*0)*u at h
    simpa using h
  | succ i ih =>
    intro B u h
    rw [D_succ, A_succ, show G+4*(i+1) = (G+4*i)+4 by ring, pow_add] at h
    have h' : 32768*D i*B = 81*A i + 5462*D i + 81*(3^(G+4*i)*u) := by
      calc 32768*D i*B = 81*A i + 5462*D i + 3^(G+4*i)*3^4*u := h
        _ = _ := by ring
    obtain ⟨t, hBt, hP⟩ := step_arith (D i) (A i) (3^(G+4*i)*u) B (D_coprime i) h'
    obtain ⟨B0, h0, e1, e2⟩ := ih (3978+32768*t) u hP
    have ends := OriginalParentReturnWords.physical.endpoints t
    change (shortcutStep^[15] (3978+32768*t), shortcutStep^[15] (9*(3978+32768*t)-1)) =
      (10+81*t, 9*(10+81*t)-1) at ends
    rw [Prod.mk.injEq] at ends
    refine ⟨B0, h0, ?_, ?_⟩
    · rw [show 15*(i+1) = 15+15*i by ring, iterate_add_apply, e1, ends.1, hBt]
    · rw [show 15*(i+1) = 15+15*i by ring, iterate_add_apply, e2, ends.2, hBt]

/-! ## The paid two-ended return -/

private theorem exp_cyl (j : ℕ) : H j + 4*j = 52*j+64 := by
  show 48*j+64+4*j = _; ring

private theorem two_three (j : ℕ) : 2^(78*j+96) ≤ 3^(52*j+64) := by
  have := Nat.pow_le_pow_left (show 8 ≤ 9 by norm_num) (26*j+32)
  calc 2^(78*j+96) = 8^(26*j+32) := by
        rw [show 78*j+96 = 3*(26*j+32) by ring, pow_mul]; norm_num
    _ ≤ 9^(26*j+32) := this
    _ = 3^(52*j+64) := by rw [show 52*j+64 = 2*(26*j+32) by ring, pow_mul]; norm_num

/-- Core form with the cylinder exponent written out (`H+4j = 52j+64`). -/
theorem paid_core (j B u : ℕ) (h : D j * B = A j + 3^(52*j+64)*u) :
    0 < u ∧ 0 < 2^(48*j+57)*3^5*u-1 ∧ 2^(48*j+57)*3^5*u-1 ≤ 2^(48*j+65)*u-1 ∧
    196609*(2^(48*j+57)*3^5*u-1) ≤ B ∧ 196609*(2^(48*j+65)*u-1) ≤ B ∧
    shortcutStep^[63*j+62] (2^(48*j+57)*3^5*u-1) = B ∧
    shortcutStep^[63*j+70] (2^(48*j+65)*u-1) = 9*B-1 ∧
    63*j+70 ≤ B.log2+1 ∧ 2^(63*j+91) ≤ B := by
  have h' : D j * B = A j + 3^((48*j+57+7)+4*j)*u := by
    rw [show (48*j+57+7)+4*j = 52*j+64 by ring]; exact h
  obtain ⟨B0, h0, e1, e2⟩ := chain (48*j+57+7) j B u h'
  obtain ⟨s1, s2⟩ := seed (48*j+57) u B0 h0
  have hu : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at h0; omega)
  have key : 2^(63*j+91)*u ≤ B := by
    have h3 : 2^(15*j+5) * (2^(63*j+91)*u) ≤ 2^(15*j+5)*B := by
      rw [← D_eq, h, D_eq, ← mul_assoc, ← pow_add, show 15*j+5+(63*j+91) = 78*j+96 by ring]
      exact le_add_left (Nat.mul_le_mul_right _ (two_three j))
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)
  have big : 2^(63*j+91) ≤ B := le_trans (Nat.le_mul_of_pos_right _ hu) key
  have zpay : 196609*(2^(48*j+65)*u-1) ≤ B := by
    calc 196609*(2^(48*j+65)*u-1) ≤ 196609*(2^(48*j+65)*u) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ ≤ 2^18*(2^(48*j+65)*u) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 2^(48*j+83)*u := by ring
      _ ≤ 2^(63*j+91)*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ B := key
  have yz : 2^(48*j+57)*3^5*u-1 ≤ 2^(48*j+65)*u-1 := by
    apply Nat.sub_le_sub_right
    rw [show (2:ℕ)^(48*j+65) = 2^(48*j+57)*2^8 by rw [← pow_add]]
    have h35 : (3:ℕ)^5 ≤ 2^8 := by norm_num
    exact Nat.mul_le_mul_right u (Nat.mul_le_mul_left (2^(48*j+57)) h35)
  have ypos : 0 < 2^(48*j+57)*3^5*u-1 := by
    have : 1*3^5*1 ≤ 2^(48*j+57)*3^5*u :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ Nat.one_le_two_pow) hu
    omega
  refine ⟨hu, ypos, yz, le_trans (Nat.mul_le_mul_left _ yz) zpay, zpay, ?_, ?_, ?_, big⟩
  · rw [show 63*j+62 = 15*j+(48*j+57+5) by ring, iterate_add_apply, s1, e1]
  · rw [show 63*j+70 = 15*j+(48*j+57+13) by ring, iterate_add_apply,
      show 48*j+65 = 48*j+57+8 by ring, s2, e2]
  · have := (Nat.le_log2 (by omega : B ≠ 0)).mpr
      (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : 63*j+69 ≤ 63*j+91)) big)
    omega

/-- The family statement of n-03389d5371, in the note's notation. -/
theorem paid_return (j k u : ℕ) (hcyl : D j * (10+144*k) = A j + 3^(H j + 4*j)*u) :
    0 < u ∧ 0 < 2^(H j - 7)*3^5*u-1 ∧ 2^(H j - 7)*3^5*u-1 ≤ 2^(H j + 1)*u-1 ∧
    196609*(2^(H j - 7)*3^5*u-1) ≤ 10+144*k ∧ 196609*(2^(H j + 1)*u-1) ≤ 10+144*k ∧
    shortcutStep^[63*j+62] (2^(H j - 7)*3^5*u-1) = 10+144*k ∧
    shortcutStep^[63*j+70] (2^(H j + 1)*u-1) = 9*(10+144*k)-1 ∧
    63*j+70 ≤ (10+144*k).log2+1 := by
  rw [exp_cyl] at hcyl
  rw [show H j - 7 = 48*j+57 by show 48*j+64-7 = _; omega,
    show H j + 1 = 48*j+65 by show 48*j+64+1 = _; omega]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, _⟩ := paid_core j _ u hcyl
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩

/-- Both endpoints are found by the original inclusive-horizon search: `fullPair k = true`. -/
theorem fullPair_true (j k u : ℕ) (hcyl : D j * (10+144*k) = A j + 3^(H j + 4*j)*u) :
    TriplingFullHorizonResidual.fullPair k = true := by
  obtain ⟨_, a2, a3, a4, a5, a6, a7, a8⟩ := paid_return j k u hcyl
  show (TriplingShortAncestorResidual.search (10+144*k) ((10+144*k).log2+1) (10+144*k) &&
    TriplingShortAncestorResidual.search (10+144*k) ((10+144*k).log2+1) (9*(10+144*k)-1)) = true
  rw [Bool.and_eq_true]
  exact ⟨(TriplingShortAncestorResidual.search_iff _ _ _).mpr ⟨_, 63*j+62, a2, a4, by omega, a6⟩,
    (TriplingShortAncestorResidual.search_iff _ _ _).mpr
      ⟨_, 63*j+70, by omega, a5, a8, a7⟩⟩

theorem outside_residual4 (j k u : ℕ) (hcyl : D j * (10+144*k) = A j + 3^(H j + 4*j)*u) :
    ¬ TriplingFullHorizonResidual.Residual4 (10+144*k) := by
  intro hR
  change TriplingFullHorizonResidual.test4 ((10+144*k)/144) = false at hR
  rw [show (10+144*k)/144 = k by omega] at hR
  change (TriplingSymmetricResidual.test k || TriplingFullHorizonResidual.fullPair k) = false at hR
  rw [fullPair_true j k u hcyl, Bool.or_true] at hR
  exact absurd hR (by decide)

/-- The union of the input-indexed cylinders. -/
def Family (B : ℕ) : Prop :=
  ∃ j k u, B = 10+144*k ∧ D j * (10+144*k) = A j + 3^(H j + 4*j)*u

/-- Paid `Q(B)` on the whole family, through the original `Below` and `outside_r4_step`. -/
theorem stepOn_family : OneFamilyResidual.StepOn Family := by
  intro P hp B pB hS hF below
  obtain ⟨j, k, u, rfl, hcyl⟩ := hF
  exact TriplingFullHorizonResidual.outside_r4_step P hp _ pB hS
    (outside_residual4 j k u hcyl) below

/-! ## Recovering `j` from the parent, disjointness and cofinality -/

theorem three_adic (j B u : ℕ) (h : D j * B = A j + 3^(52*j+64)*u) :
    3^(4*j+2) ∣ 32687*B-5462 ∧ ¬ 3^(4*j+3) ∣ 32687*B-5462 := by
  have hA := A_pos j
  have hB1 : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · rw [h0, mul_zero] at h; omega
    · exact h0
  have hle : 5462 ≤ 32687*B := by omega
  have hE := E_identity j
  have hZ : ((D j:ℕ):ℤ)*((32687*B-5462 : ℕ):ℤ) =
      3^(4*j+2)*(32687*3^(48*j+62)*(u:ℤ) - 1261) := by
    have hB' := congrArg (fun n : ℕ => (n:ℤ)) h
    have hE' := congrArg (fun n : ℕ => (n:ℤ)) hE
    push_cast at hB' hE'
    have p1 : (81:ℤ)^j*9 = 3^(4*j+2) := by rw [pow_add, pow_mul]; norm_num
    have p2 : (3:ℤ)^(52*j+64) = 3^(4*j+2)*3^(48*j+62) := by
      rw [← pow_add]; congr 1; ring
    rw [Nat.cast_sub hle]
    push_cast
    linear_combination 32687*hB' + hE' + 32687*(u:ℤ)*p2 - 1261*p1
  have cop : IsCoprime ((3:ℤ)^(4*j+2)) ((D j:ℕ):ℤ) := by
    have := Nat.isCoprime_iff_coprime.mpr ((D_coprime j).pow_right (4*j+2)).symm
    exact_mod_cast this
  constructor
  · have : (3:ℤ)^(4*j+2) ∣ ((32687*B-5462 : ℕ):ℤ) :=
      cop.dvd_of_dvd_mul_left ⟨32687*3^(48*j+62)*(u:ℤ) - 1261, hZ⟩
    exact_mod_cast this
  · intro hd
    have hd' : (3:ℤ)^(4*j+3) ∣ ((D j:ℕ):ℤ)*((32687*B-5462 : ℕ):ℤ) :=
      Dvd.dvd.mul_left (by exact_mod_cast hd) _
    rw [hZ, show 4*j+3 = (4*j+2)+1 by ring, pow_succ] at hd'
    have h3 := (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^(4*j+2) ≠ 0)).mp hd'
    have h4 : (3:ℤ) ∣ 32687*3^(48*j+62)*(u:ℤ) :=
      Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 3 (by omega)) _) _
    have h5 := dvd_sub h4 h3
    rw [sub_sub_cancel] at h5
    omega

/-- The index `j` is determined by the parent: the cylinders are pairwise disjoint. -/
theorem index_unique {j j' k u u' : ℕ}
    (h : D j * (10+144*k) = A j + 3^(H j + 4*j)*u)
    (h' : D j' * (10+144*k) = A j' + 3^(H j' + 4*j')*u') : j = j' := by
  rw [exp_cyl] at h h'
  obtain ⟨a1, a2⟩ := three_adic j _ u h
  obtain ⟨b1, b2⟩ := three_adic j' _ u' h'
  rcases lt_trichotomy j j' with hl | he | hg
  · exact absurd ((pow_dvd_pow 3 (by omega : 4*j+3 ≤ 4*j'+2)).trans b1) a2
  · exact he
  · exact absurd ((pow_dvd_pow 3 (by omega : 4*j'+3 ≤ 4*j+2)).trans a1) b2

/-- Every cylinder has members `B = 10+144k` with `k` above any bound. -/
theorem cofinal (j N : ℕ) : ∃ k u, N < k ∧ D j * (10+144*k) = A j + 3^(H j + 4*j)*u := by
  rw [exp_cyl]
  obtain ⟨hAD, hmod⟩ := A_le_mod j
  obtain ⟨r, hr⟩ : ∃ r, A j + 9*r = 10*D j := ⟨(10*D j - A j)/9, by omega⟩
  have hDp := D_pos j
  have cop : Nat.Coprime (16*D j) (3^(52*j+62)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_mul_iff_left.mpr ⟨by norm_num, D_coprime j⟩)
  have hm : 0 < 3^(52*j+62) := by positivity
  have ht : 0 < Nat.totient (3^(52*j+62)) := Nat.totient_pos.mpr hm
  have hc : 16*D j * (16*D j)^(Nat.totient (3^(52*j+62)) - 1) ≡ 1 [MOD 3^(52*j+62)] := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt ht)]
    exact Nat.ModEq.pow_totient cop
  obtain ⟨inv, hinv⟩ : ∃ inv, inv = (16*D j)^(Nat.totient (3^(52*j+62)) - 1) := ⟨_, rfl⟩
  rw [← hinv] at hc
  have hpos : 1 ≤ 16*D j*inv := by
    rw [hinv]; exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hpos).mp hc.symm
  have hcinv : 16*D j*inv = 3^(52*j+62)*q + 1 := (Nat.sub_eq_iff_eq_add hpos).mp hq
  obtain ⟨m', hm'⟩ : ∃ m', 3^(52*j+62) = m'+1 := ⟨3^(52*j+62)-1, by omega⟩
  refine ⟨m'*r*inv + 3^(52*j+62)*(N+1), r + q*m'*r + 16*D j*(N+1), ?_, ?_⟩
  · have : N+1 ≤ 3^(52*j+62)*(N+1) := Nat.le_mul_of_pos_left _ hm
    omega
  · have p3 : (3:ℕ)^(52*j+64) = 9*3^(52*j+62) := by
      ring
    have hr' := congrArg (fun n : ℕ => (n:ℤ)) hr
    have hc' := congrArg (fun n : ℕ => (n:ℤ)) hcinv
    have hm'' := congrArg (fun n : ℕ => (n:ℤ)) hm'
    have p3' := congrArg (fun n : ℕ => (n:ℤ)) p3
    push_cast at hr' hc' hm'' p3'
    have goal : ((D j:ℕ):ℤ)*(10+144*((m':ℤ)*r*inv + 3^(52*j+62)*(N+1))) =
        (A j:ℤ) + 3^(52*j+64)*((r:ℤ) + q*m'*r + 16*(D j:ℤ)*(N+1)) := by
      linear_combination (-1:ℤ)*hr' + (-9*(r:ℤ))*hm'' + 9*(m':ℤ)*r*hc' -
        ((r:ℤ) + q*m'*r + 16*(D j:ℤ)*(N+1))*p3'
    exact_mod_cast goal

#print axioms paid_return
#print axioms fullPair_true
#print axioms stepOn_family
#print axioms index_unique
#print axioms cofinal

end CollatzConjecture.InputIndexedPaidReturn
