import Collatz.Community.Ledger.TriplingDelayedPhysicalBankShare
import Collatz.Community.Ledger.TriplingDelayedVisitorCofinal

/-! Cofinal original-price paid comparisons with an exact late, high overlap criterion
(Principia part lean-bc9ca521fa6c; statement, parameter recipe and hand proof by
@uimspeedrun in n-10a30363e7). For every m ≥ 1000 the CRT parent B = 10+288j of the note
(R = 10m, H = 28m+260, f = 16m+112) lies in S, is paid by `DelayedTwentyOneVisitor`
(hence has the original Step), misses the exact original one-block bank (`improved = false`),
and every affordable upper path T^i y = 9B-1 (no time cutoff) has L < 3i and crosses
B·L/16, where L = B.log2. Consequently `test4` is exactly the late-high upper-ancestor query.
The construction follows `DelayedTwentyOneVisitorCofinal.cofinal_sparse_strict`; the reserve
uses 3^H ≥ 2^(H+f) directly. The upper bounds use positive integer reference paths ending at
32 or 97, replaying the same inversions (`ref`). -/
namespace CollatzConjecture.DelayedVisitorLateHigh
open Function TriplingForwardEndpointResidual TriplingOneFamilySparseRequests
open private odd_then_reserve solve_mul from Collatz.Community.Ledger.TriplingFixedHeightSparse
open private drops_of_iterate from Collatz.Community.Ledger.TriplingForwardEndpointResidual
open private reverse_run_order from Collatz.Community.Ledger.TriplingLowerFirstReturnThreshold
open private head_seven address_bound' from Collatz.Community.Ledger.TriplingDelayedVisitorCofinal
set_option maxHeartbeats 1000000

private theorem st_even {x : ℕ} (h : x%2=0) : shortcutStep x = x/2 := by
  show (if Even x then x/2 else (3*x+1)/2) = _
  rw [if_pos (Nat.even_iff.mpr h)]

private theorem st_odd {x : ℕ} (h : x%2=1) : shortcutStep x = (3*x+1)/2 := by
  show (if Even x then x/2 else (3*x+1)/2) = _
  rw [if_neg (by rw [Nat.even_iff]; omega)]

/-- Number of odd inputs among the first `n` states of the shortcut orbit of `x`. -/
def oddInputs : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x%2 + oddInputs n (shortcutStep x)

/-- Reference path: a forward path to `Z ≡ C (mod 3^E)` with at most `E` odd inputs is
shadowed by a positive integer forward path to `C` with the same parity word; the
physical states dominate the reference states by the ratio `Z/C`. -/
private theorem ref {C Z E : ℕ} (hC : 0<C) (hCZ : C ≤ Z) (cong : Z ≡ C [MOD 3^E]) :
    ∀ n x, shortcutStep^[n] x = Z → oddInputs n x ≤ E →
      ∃ z, shortcutStep^[n] z = C ∧ x ≡ z [MOD 3^(E-oddInputs n x)] ∧ 0<z ∧
        3^(oddInputs n x)*z ≤ 2^n*C ∧ oddInputs n z = oddInputs n x ∧
        ∀ s ≤ n, Z*shortcutStep^[s] z ≤ C*shortcutStep^[s] x
  | 0, x, hx, _ => by
      have ex : x = Z := hx
      have o0 : ∀ y, oddInputs 0 y = 0 := fun _ => rfl
      refine ⟨C, rfl, ?_, hC, by rw [o0]; simp, rfl, ?_⟩
      · rw [ex, o0, Nat.sub_zero]; exact cong
      · intro s hs
        obtain rfl : s = 0 := by omega
        simp only [iterate_zero, id, ex]
        exact le_of_eq (Nat.mul_comm _ _)
  | n+1, x, hx, ho => by
      obtain ⟨x', hx'⟩ : ∃ x', shortcutStep x = x' := ⟨_, rfl⟩
      have hoe : oddInputs (n+1) x = x%2 + oddInputs n x' := by rw [← hx']; rfl
      rw [iterate_succ_apply, hx'] at hx
      rw [hoe] at ho ⊢
      obtain ⟨z', hz, mz, zp, pw, oz, cmp⟩ := ref hC hCZ cong n x' hx (by omega)
      have cmp0 := cmp 0 (Nat.zero_le _)
      simp only [iterate_zero, id] at cmp0
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · have ex : x = 2*x' := by rw [← hx', st_even h0]; omega
        have sz : shortcutStep (2*z') = z' := by rw [st_even (by omega)]; omega
        refine ⟨2*z', ?_, ?_, by omega, ?_, ?_, ?_⟩
        · rw [iterate_succ_apply, sz, hz]
        · rw [h0, zero_add, ex]; exact mz.mul_left 2
        · rw [h0, zero_add]
          calc 3^(oddInputs n x')*(2*z') = 2*(3^(oddInputs n x')*z') := by ring
            _ ≤ 2*(2^n*C) := Nat.mul_le_mul_left 2 pw
            _ = 2^(n+1)*C := by ring
        · show (2*z')%2 + oddInputs n (shortcutStep (2*z')) = _
          rw [sz, oz, h0]; omega
        · intro s hs
          rcases s with _ | s
          · simp only [iterate_zero, id, ex]; nlinarith [cmp0]
          · rw [iterate_succ_apply, iterate_succ_apply, sz, hx']; exact cmp s (by omega)
      · have ex : 2*x' = 3*x+1 := by rw [← hx', st_odd h1]; omega
        have hE : 1 ≤ E - oddInputs n x' := by omega
        have m3 : x' ≡ z' [MOD 3] :=
          Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega : E - oddInputs n x' ≠ 0)) mz
        have x3 : x' % 3 = 2 := by omega
        have z3 : z' % 3 = 2 := by have h3 := m3; unfold Nat.ModEq at h3; omega
        obtain ⟨z, hz3⟩ : ∃ z, 3*z+1 = 2*z' := ⟨(2*z'-1)/3, by omega⟩
        have sz : shortcutStep z = z' := by rw [st_odd (by omega)]; omega
        refine ⟨z, ?_, ?_, by omega, ?_, ?_, ?_⟩
        · rw [iterate_succ_apply, sz, hz]
        · rw [h1]
          have e2 : 3*x+1 ≡ 3*z+1 [MOD 3^(E-oddInputs n x')] := by
            rw [← ex, hz3]; exact mz.mul_left 2
          have kk : E - oddInputs n x' = (E - (1 + oddInputs n x')) + 1 := by omega
          rw [kk, pow_succ'] at e2
          exact Nat.ModEq.mul_left_cancel' (by norm_num) (Nat.ModEq.add_right_cancel' 1 e2)
        · rw [h1]
          calc 3^(1+oddInputs n x')*z = 3^(oddInputs n x')*(3*z) := by ring
            _ ≤ 3^(oddInputs n x')*(2*z') := Nat.mul_le_mul_left _ (by omega)
            _ = 2*(3^(oddInputs n x')*z') := by ring
            _ ≤ 2*(2^n*C) := Nat.mul_le_mul_left 2 pw
            _ = 2^(n+1)*C := by ring
        · show z%2 + oddInputs n (shortcutStep z) = _
          rw [sz, oz, h1]; omega
        · intro s hs
          rcases s with _ | s
          · simp only [iterate_zero, id]
            have a1 : C*(3*x+1) = C*(2*x') := by rw [ex]
            have a2 : Z*(3*z+1) = Z*(2*z') := by rw [hz3]
            nlinarith [a1, a2, cmp0, hCZ]
          · rw [iterate_succ_apply, iterate_succ_apply, sz, hx']; exact cmp s (by omega)

private theorem suffix (R : ℕ) :
    ∀ n x, R ≤ oddInputs n x → ∃ a ≤ n, oddInputs (n-a) (shortcutStep^[a] x) = R
  | 0, x, h => ⟨0, le_rfl, by
      have : oddInputs 0 x = 0 := rfl
      simp only [Nat.sub_zero, iterate_zero, id]; omega⟩
  | n+1, x, h => by
      by_cases e : oddInputs (n+1) x = R
      · exact ⟨0, Nat.zero_le _, by simp only [Nat.sub_zero, iterate_zero, id]; exact e⟩
      · have hs : oddInputs (n+1) x = x%2 + oddInputs n (shortcutStep x) := rfl
        obtain ⟨a, ha, he⟩ := suffix R n (shortcutStep x) (by omega)
        exact ⟨a+1, by omega, by rw [iterate_succ_apply, show n+1-(a+1) = n-a by omega]; exact he⟩

private theorem one_two : ∀ n x, (x = 1 ∨ x = 2) →
    shortcutStep^[n] x = 1 ∨ shortcutStep^[n] x = 2
  | 0, x, h => h
  | n+1, x, h => by
      rw [iterate_succ_apply]
      apply one_two n
      rcases h with rfl | rfl
      · right; rw [st_odd (by norm_num)]
      · left; rw [st_even (by norm_num)]

private theorem no_return {C : ℕ} (big : 3 ≤ C)
    (reach : shortcutStep^[100] C = 1 ∨ shortcutStep^[100] C = 2) {p : ℕ} (hp : 0<p) :
    shortcutStep^[p] C ≠ C := by
  intro h
  have per : ∀ k, shortcutStep^[p*k] C = C := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [mul_add_one, iterate_add_apply, h, ih]
  have e := per 100
  rw [show p*100 = (p*100-100) + 100 by omega, iterate_add_apply] at e
  rcases one_two (p*100-100) _ reach with h1 | h2 <;> omega

private theorem distinct {C z n : ℕ} (big : 3 ≤ C)
    (reach : shortcutStep^[100] C = 1 ∨ shortcutStep^[100] C = 2)
    (hz : shortcutStep^[n] z = C) {s t : ℕ} (hst : s < t) (ht : t ≤ n) :
    shortcutStep^[s] z ≠ shortcutStep^[t] z := by
  intro e
  apply no_return big reach (show 0 < t-s by omega)
  have back : shortcutStep^[t-s] (shortcutStep^[s] z) = shortcutStep^[s] z := by
    rw [← iterate_add_apply, show t-s+s = t by omega]; exact e.symm
  have hC' : shortcutStep^[n-s] (shortcutStep^[s] z) = C := by
    rw [← iterate_add_apply, show n-s+s = n by omega, hz]
  calc shortcutStep^[t-s] C = shortcutStep^[t-s] (shortcutStep^[n-s] (shortcutStep^[s] z)) := by
        rw [hC']
    _ = shortcutStep^[n-s] (shortcutStep^[t-s] (shortcutStep^[s] z)) := by
        rw [← iterate_add_apply shortcutStep (t-s) (n-s), Nat.add_comm (t-s) (n-s),
          iterate_add_apply shortcutStep (n-s) (t-s)]
    _ = C := by rw [back, hC']

private theorem odds_sum (n : ℕ) : ∀ z, oddInputs n z =
    ∑ s ∈ Finset.range n, (if shortcutStep^[s] z % 2 = 1 then 1 else 0) := by
  induction n with
  | zero => intro z; rw [Finset.sum_range_zero]; rfl
  | succ n ih =>
    intro z
    show z%2 + oddInputs n (shortcutStep z) = _
    calc z%2 + oddInputs n (shortcutStep z)
        = oddInputs n (shortcutStep z) + (if z%2 = 1 then 1 else 0) := by split <;> omega
      _ = (∑ k ∈ Finset.range n, (if shortcutStep^[k] (shortcutStep z) % 2 = 1 then 1 else 0)) +
            (if z%2 = 1 then 1 else 0) := by rw [ih]
      _ = ∑ k ∈ Finset.range (n+1), (if shortcutStep^[k] z % 2 = 1 then 1 else 0) := by
            rw [Finset.sum_range_succ']; rfl

/-- A non-returning forward path with `o ≥ 1` odd inputs visits an odd state ≥ 2o-1. -/
private theorem big_odd {C z n : ℕ} (big : 3 ≤ C)
    (reach : shortcutStep^[100] C = 1 ∨ shortcutStep^[100] C = 2)
    (hz : shortcutStep^[n] z = C) (pos : 1 ≤ oddInputs n z) :
    ∃ s < n, 2*oddInputs n z ≤ shortcutStep^[s] z + 1 := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have cardO : ((Finset.range n).filter (fun s => shortcutStep^[s] z % 2 = 1)).card =
      oddInputs n z := by rw [Finset.card_filter, odds_sum]
  have le : ((Finset.range n).filter (fun s => shortcutStep^[s] z % 2 = 1)).card ≤
      (Finset.range (oddInputs n z - 1)).card := by
    apply Finset.card_le_card_of_injOn (fun s => shortcutStep^[s] z / 2)
    · intro s hs
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
        Set.mem_setOf_eq] at hs ⊢
      have lt := hcon s hs.1
      omega
    · intro s hs t ht e
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
        Set.mem_setOf_eq] at hs ht
      have e' : shortcutStep^[s] z / 2 = shortcutStep^[t] z / 2 := e
      have v : shortcutStep^[s] z = shortcutStep^[t] z := by omega
      by_contra ne
      rcases Nat.lt_or_gt_of_ne ne with h | h
      · exact distinct big reach hz h ht.1.le v
      · exact distinct big reach hz h hs.1.le v.symm
  rw [Finset.card_range, cardO] at le
  omega

private theorem three_pow_ge (m : ℕ) : 2^(15*m) ≤ 3^(10*m) := by
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) m

/-- The two bounds from the note, given the reference center `C` and last-step source `Z`. -/
private theorem finish {m B y n C Z : ℕ} (hm : 1000 ≤ m) (hB : 0 < B)
    (hL : B.log2 < 44*m+372) (big : 3 ≤ C) (small : C < 128) (hCZ : C ≤ Z)
    (reach : shortcutStep^[100] C = 1 ∨ shortcutStep^[100] C = 2)
    (cong : Z ≡ C [MOD 3^(10*m)]) (fee' : C*B < 196609*Z)
    (wide : C*B*(44*m+372) + 16*Z ≤ 16*Z*(20*m))
    (fee : 196609*y ≤ B) (path : shortcutStep^[n] y = Z) :
    B.log2 < 3*(n+1) ∧ ∃ s ≤ n+1, B*B.log2 < 16*shortcutStep^[s] y := by
  have hC : 0 < C := by omega
  have many : 10*m < oddInputs n y := by
    by_contra few
    obtain ⟨z, -, -, zp, -, -, cmp⟩ := ref hC hCZ cong n y path (by omega)
    have c0 := cmp 0 (Nat.zero_le _)
    simp only [iterate_zero, id] at c0
    have : Z ≤ C*y := le_trans (Nat.le_mul_of_pos_right Z zp) c0
    nlinarith [Nat.mul_le_mul_left C fee]
  obtain ⟨a, ha, he⟩ := suffix (10*m) n y many.le
  have pa : shortcutStep^[n-a] (shortcutStep^[a] y) = Z := by
    rw [← iterate_add_apply, show n-a+a = n by omega, path]
  obtain ⟨z, hz, -, zp, pw, oz, cmp⟩ := ref hC hCZ cong (n-a) _ pa (by omega)
  rw [he] at pw oz
  refine ⟨?_, ?_⟩
  · have chain : 2^(15*m) < 2^(n-a+7) := calc
      2^(15*m) ≤ 3^(10*m) := three_pow_ge m
      _ ≤ 3^(10*m)*z := Nat.le_mul_of_pos_right _ zp
      _ ≤ 2^(n-a)*C := pw
      _ < 2^(n-a)*2^7 := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le small (by norm_num)) (by positivity)
      _ = 2^(n-a+7) := by rw [pow_add]
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp chain
    omega
  · obtain ⟨s, hs, hv⟩ := big_odd big reach hz (by omega)
    rw [oz] at hv
    have c := cmp s hs.le
    rw [← iterate_add_apply] at c
    refine ⟨s+a, by omega, ?_⟩
    have l1 : C*(B*B.log2) < C*(B*(44*m+372)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hL hB) hC
    have l2 : 16*Z*(20*m) ≤ 16*Z*(shortcutStep^[s] z + 1) := Nat.mul_le_mul_left _ (by omega)
    have l3 : 16*(Z*shortcutStep^[s] z) ≤ 16*(C*shortcutStep^[s+a] y) := Nat.mul_le_mul_left _ c
    have l4 : C*(B*B.log2) < C*(16*shortcutStep^[s+a] y) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left l4

private theorem late_high {m B y i : ℕ} (hm : 1000 ≤ m) (mB : m ≤ B)
    (cong : 6*B-1 ≡ 32 [MOD 3^(10*m)]) (hL : B.log2 < 44*m+372)
    (fee : 196609*y ≤ B) (path : shortcutStep^[i] y = 9*B-1) :
    B.log2 < 3*i ∧ ∃ s ≤ i, B*B.log2 < 16*shortcutStep^[s] y := by
  rcases i with _ | n
  · simp only [iterate_zero, id] at path; omega
  rw [iterate_succ_apply'] at path
  obtain ⟨Z, hZ⟩ : ∃ Z, shortcutStep^[n] y = Z := ⟨_, rfl⟩
  rw [hZ] at path
  rcases Nat.mod_two_eq_zero_or_one Z with h0 | h1
  · rw [st_even h0] at path
    have ez : Z = 3*(6*B-1)+1 := by omega
    have c97 : Z ≡ 97 [MOD 3^(10*m)] := by
      rw [ez]; exact (cong.mul_left 3).add_right 1
    have w1 : 97*B*(44*m+372) + 16*Z ≤ 16*Z*(20*m) := by
      have h1 : 17*B*m ≤ Z*m := Nat.mul_le_mul_right m (by omega)
      have hz18 : Z ≤ 18*B := by omega
      have h2 : 1000*B ≤ m*B := Nat.mul_le_mul_right B hm
      nlinarith
    exact finish hm (by omega) hL (by norm_num) (by norm_num) (by omega) (by decide +kernel)
      c97 (by omega) w1 fee hZ
  · rw [st_odd h1] at path
    have ez : Z = 6*B-1 := by omega
    have c32 : Z ≡ 32 [MOD 3^(10*m)] := by rw [ez]; exact cong
    have w1 : 32*B*(44*m+372) + 16*Z ≤ 16*Z*(20*m) := by
      have h1 : 5*B*m ≤ Z*m := Nat.mul_le_mul_right m (by omega)
      have hz6 : Z ≤ 6*B := by omega
      have h2 : 1000*B ≤ m*B := Nat.mul_le_mul_right B hm
      nlinarith
    exact finish hm (by omega) hL (by norm_num) (by norm_num) (by omega) (by decide +kernel)
      c32 (by omega) w1 fee hZ

/-- The exact original one-block bank misses: short words are beaten by the reference
comparison from 32, long words contradict the ternary address `reverse_run_order`. -/
private theorem no_bank {m B : ℕ} (hm : 1000 ≤ m) (hB : 10 ≤ B)
    (cong : 6*B-1 ≡ 32 [MOD 3^(10*m)]) (cap : (B+1).log2+5 < 3^(10*m-1)) :
    ¬ TriplingExactWordDecision.Buys B (6*B-1) := by
  rintro ⟨d,h,u,y,up,yp,dy,ter,fee⟩
  obtain ⟨dh, hcap⟩ := TriplingExactWordDecision.bounds (by omega) up yp dy ter fee
  have legal : 3^h ∣ 2^d*(6*B-1)+1 := ⟨u, ter.symm⟩
  by_cases short : h ≤ 10*m
  · have ph : 6*B-1 ≡ 32 [MOD 3^h] := cong.of_dvd (Nat.pow_dvd_pow 3 short)
    have cg := ((ph.mul_left (2^d)).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr legal)
    obtain ⟨u0, hu0⟩ := Nat.modEq_zero_iff_dvd.mp cg
    have a2 : 2 ≤ 2^h := by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) (by omega)
    have ab : 2^h ≤ 3^h := Nat.pow_le_pow_left (by norm_num) h
    have u0p : 1 ≤ u0 := by
      rcases Nat.eq_zero_or_pos u0 with e | e
      · rw [e, mul_zero] at hu0; omega
      · exact e
    have key : ((3:ℤ)^h)*(32*y - (6*B-1:ℕ)*(2^h*u0) + (6*B-1:ℕ)) =
        ((3:ℤ)^h - 2^h)*((6*B-1:ℕ) - 32) := by
      have e1 : (y:ℤ)+1 = 2^h*u := by exact_mod_cast dy
      have e2 : (3:ℤ)^h*u = 2^d*((6*B-1:ℕ):ℤ)+1 := by exact_mod_cast ter
      have e3 : (2:ℤ)^d*32+1 = 3^h*u0 := by exact_mod_cast hu0
      linear_combination (32*(3:ℤ)^h)*e1 + (32*(2:ℤ)^h)*e2 + (((6*B-1:ℕ):ℤ)*2^h)*e3
    have bz : (0:ℤ) ≤ ((3:ℤ)^h - 2^h)*((6*B-1:ℕ) - 32) := by
      apply mul_nonneg
      · have : ((2^h:ℕ):ℤ) ≤ ((3^h:ℕ):ℤ) := by exact_mod_cast ab
        push_cast at this; linarith
      · have : (32:ℤ) ≤ ((6*B-1:ℕ):ℤ) := by exact_mod_cast (show 32 ≤ 6*B-1 by omega)
        linarith
    have b3 : (0:ℤ) < 3^h := by positivity
    have nn : (0:ℤ) ≤ 32*y - (6*B-1:ℕ)*(2^h*u0) + (6*B-1:ℕ) := by
      by_contra neg
      have := mul_neg_of_pos_of_neg b3 (not_le.mp neg)
      linarith
    have au : (2:ℤ) ≤ 2^h*u0 := by
      have : 2 ≤ 2^h*u0 := le_trans a2 (Nat.le_mul_of_pos_right _ u0p)
      exact_mod_cast this
    have zpos : (0:ℤ) ≤ ((6*B-1:ℕ):ℤ) := by positivity
    have zle : ((6*B-1:ℕ):ℤ) ≤ 32*y := by nlinarith
    have : 6*B-1 ≤ 32*y := by exact_mod_cast zle
    omega
  · have big : 3^(10*m) ∣ 2^(d+5)+1 := by
      have ph := cong
      have dv : 3^(10*m) ∣ 2^d*(6*B-1)+1 := (Nat.pow_dvd_pow 3 (by omega)).trans legal
      have cg := ((ph.mul_left (2^d)).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr dv)
      simpa only [pow_add, show (2:ℕ)^5=32 by norm_num] using Nat.modEq_zero_iff_dvd.mp cg
    have ord := (reverse_run_order (by omega : 0 < 10*m) big).2
    have := Nat.le_of_dvd (by omega) ord
    omega

/-- **Part lean-bc9ca521fa6c.** For every m ≥ 1000 the explicit CRT parent of
n-10a30363e7 (w the unique solution in [D,2D), D = 2^104·3^(10m+4), of
3^(H-21) w ≡ 8571 mod 2^104 and 2^(H+6) w ≡ 2741 mod 3^(10m+4), H = 28m+260, and
77+2187j = 2^H w) gives B = 10+144·(2j) in S, paid by the delayed visitor at the original
price (original Step for every shortcut-invariant P), missed by the exact original
one-block bank, with every affordable upper path to U = 9B-1 late (L < 3i) and high
(B·L < 16·max), and `test4` true exactly for such late-high paths within L+1 steps. -/
theorem late_high_overlap (m : ℕ) (hm : 1000 ≤ m) : ∃ j w : ℕ,
    2^104*3^(10*m+4) ≤ w ∧ w < 2*(2^104*3^(10*m+4)) ∧
    3^(28*m+239)*w ≡ 8571 [MOD 2^104] ∧ 2^(28*m+266)*w ≡ 2741 [MOD 3^(10*m+4)] ∧
    77+2187*j = 2^(28*m+260)*w ∧
    (10+144*(2*j)).log2 < 44*m+372 ∧
    TriplingMersenneSupport.S (10+144*(2*j)) ∧ DelayedTwentyOneVisitor.Paid (2*j) ∧
    (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → OneFamilyBoundedRank.Step P (2*j)) ∧
    TriplingExactWordDecision.improved (2*j) = false ∧
    (∀ y i, 0<y → 196609*y ≤ 10+144*(2*j) → shortcutStep^[i] y = 9*(10+144*(2*j))-1 →
      (10+144*(2*j)).log2 < 3*i ∧
        ∃ s ≤ i, (10+144*(2*j))*(10+144*(2*j)).log2 < 16*shortcutStep^[s] y) ∧
    (TriplingFullHorizonResidual.test4 (2*j) = true ↔
      ∃ y i, 0<y ∧ i ≤ (10+144*(2*j)).log2+1 ∧ 196609*y ≤ 10+144*(2*j) ∧
        shortcutStep^[i] y = 9*(10+144*(2*j))-1 ∧ (10+144*(2*j)).log2 < 3*i ∧
        ∃ s ≤ i, (10+144*(2*j))*(10+144*(2*j)).log2 < 16*shortcutStep^[s] y) := by
  -- parameters: R = 10m, q = H = 28m+260, r = H-21, f = 16m+112, P = 3^(R+4)
  have pp : 0 < 3^(10*m+4) := by positivity
  obtain ⟨x,hx⟩ := solve_mul ((by decide : Nat.Coprime 3 (2^104)).pow_left (28*m+239)) 8571
  obtain ⟨y,hy⟩ := solve_mul ((by decide : Nat.Coprime 2 3).pow (28*m+266) (10*m+4)) 2741
  let co : Nat.Coprime (2^104) (3^(10*m+4)) := (by decide : Nat.Coprime 2 3).pow 104 (10*m+4)
  let c := Nat.chineseRemainder co x y
  let M := 2^104*3^(10*m+4)
  let w := c.val+M
  have mp : 0 < M := Nat.mul_pos (by positivity) pp
  have wp : 0 < w := Nat.add_pos_right _ mp
  have modest : c.val < M := Nat.chineseRemainder_lt_mul co x y (by decide) pp.ne'
  have wc : w ≡ c.val [MOD M] := by change (c.val+M)%M=c.val%M; simp
  have wx := (wc.of_dvd (show 2^104∣M from dvd_mul_right ..)).trans c.prop.1
  have wy := (wc.of_dvd (show 3^(10*m+4)∣M from dvd_mul_left ..)).trans c.prop.2
  have phaseM : 3^(28*m+239)*w ≡ 8571 [MOD 2^104] := (wx.mul_left _).trans hx
  have phase : (3^(28*m+239)*w)%2^104=8571 := phaseM
  have gain := Nat.mod_add_div (3^(28*m+239)*w) (2^104)
  rw [phase] at gain
  have wcap : w < 2^(16*m+112) := by
    have pb : 3^(10*m+4) ≤ 2^(16*m+7) := by
      rw [pow_add, pow_mul, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) m) (by norm_num)
    have hb := Nat.mul_le_mul_left (2^104) pb
    have endcap : 2^(16*m+112)=2*(2^104*2^(16*m+7)) := by
      ring
    rw [endcap]
    change c.val+M < _
    change M ≤ _ at hb
    omega
  obtain ⟨s, hs⟩ : ∃ s, s = 2^(28*m+260)*w := ⟨_,rfl⟩
  have coeff : 2^(28*m+266)*w=64*s := by
    rw [hs, show 28*m+266 = 6+(28*m+260) by ring, pow_add 2 6 (28*m+260)]; ring
  have target0 : 2^(28*m+266)*w ≡ 2741 [MOD 3^(10*m+4)] := (wy.mul_left _).trans hy
  have target : 64*s ≡ 2741 [MOD 3^(10*m+4)] := coeff ▸ target0
  have sm : s ≡ 77 [MOD 2187] := by
    have d : 3^7∣3^(10*m+4) := Nat.pow_dvd_pow 3 (by omega)
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2187 64=1)
      ((target.of_dvd d).trans (by decide : 2741 ≡ 64*77 [MOD 2187]))
  have rem : s%2187=77 := sm
  obtain ⟨j,hj⟩ : ∃ j, j = s/2187 := ⟨_,rfl⟩
  have sf : s=77+2187*j := by
    have h := Nat.mod_add_div s 2187
    rw [rem,←hj] at h
    exact h.symm
  have spread : 2^(28*m+260) ≤ s := by rw [hs]; exact Nat.le_mul_of_pos_right _ wp
  have run : 77+2187*j=2^((28*m+239)+21)*w := by
    rw [show 28*m+239+21 = 28*m+260 by ring, ←sf, hs]
  have hPay : DelayedTwentyOneVisitor.Paid (2*j) :=
    DelayedTwentyOneVisitor.paid_of_phase (by omega) wp run gain.symm
  have ucong : 6*(10+144*(2*j))-1 ≡ 32 [MOD 3^(10*m)] := by
    obtain ⟨Z,hZ⟩ : ∃ Z, Z = 6*(10+144*(2*j))-1 := ⟨_,rfl⟩
    rw [←hZ]
    have form : 81*Z+149=64*s := by rw [hZ,sf]; omega
    have modulus : 81*3^(10*m)=3^(10*m+4) := by rw [pow_add]; ring
    have conj : 81*Z+149 ≡ 81*32+149 [MOD 81*3^(10*m)] := by rw [form,modulus]; exact target
    have can := Nat.ModEq.add_right_cancel' 149 conj
    exact Nat.ModEq.mul_left_cancel' (by decide : 81≠0) can
  -- the source survives its whole size clock
  obtain ⟨n,hn⟩ : ∃ n, n = 39+1152*j := ⟨_,rfl⟩
  have hns : n < s := by omega
  have lim : s < 2^((28*m+260)+(16*m+112)) := by
    rw [hs,pow_add (2:ℕ) (28*m+260) (16*m+112)]
    exact Nat.mul_lt_mul_of_pos_left wcap (by positivity)
  have start : n ≤ 2^(28*m+260)*w-1 := by rw [←hs]; omega
  have growth : 2^((28*m+260)+(16*m+112)) ≤ 3^(28*m+260) := by
    rw [show (28*m+260)+(16*m+112) = 44*m+372 by ring, pow_add, pow_mul, pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) m) (by decide +kernel)
  have reserve : 2^(16*m+112)*n ≤ 3^(28*m+260)*w-1 := by
    have h := Nat.mul_lt_mul_of_pos_left hns (by positivity : 0 < 2^(16*m+112))
    have e : 2^(16*m+112)*s=2^((28*m+260)+(16*m+112))*w := by
      rw [hs,pow_add (2:ℕ) (28*m+260) (16*m+112)]; ring
    rw [e] at h
    have h' := Nat.mul_le_mul_right w growth
    omega
  have middle := odd_then_reserve n (28*m+260) (16*m+112) w wp start reserve
  have total : drops n ((16*m+112)+(28*m+260)+7) n=false := by
    rw [hn,head_seven,show 76+2187*j=2^(28*m+260)*w-1 by rw [←hs]; omega,←hn]
    exact middle
  have sizeN : n.size ≤ (16*m+112)+(28*m+260)+7 := Nat.size_le.mpr
    (lt_of_lt_of_le (hns.trans lim) (Nat.pow_le_pow_right (by decide) (by omega)))
  have big2 : 28*m+260 < 2^(28*m+260) := Nat.lt_two_pow_self
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 2*j by omega)
  have bform : 10+144*(2*j)=154+144*u := by omega
  have nform : 615+576*u=n := by omega
  have sparseB : TriplingMersenneSupport.S (10+144*(2*j)) := by
    rw [bform]
    let ray : RequestRay := ⟨615,576,154,144⟩
    have reg : TriplingMersenneSupport.paperRequests[0]?=some ray := rfl
    change sparse Nat.size TriplingMersenneSupport.paperRequests (parent ray u)=true
    apply sparse_of_request (List.mem_of_getElem? reg) (by decide)
      (by change (154+144*u)%144=10; omega)
    change drops (615+576*u) (615+576*u).size (615+576*u)=false
    rw [nform]
    cases test : drops n n.size n with
    | false => rfl
    | true =>
      have later := drops_mono n _ _ n sizeN test
      rw [total] at later
      exact absurd later (by decide)
  -- sizes
  have Bbig : 10+144*(2*j) < 2^(44*m+372) := by
    have : (28*m+260)+(16*m+112) = 44*m+372 := by ring
    rw [this] at lim; omega
  have hL : (10+144*(2*j)).log2 < 44*m+372 :=
    (Nat.log2_lt (by omega)).mpr Bbig
  have Bbig1 : 10+144*(2*j)+1 < 2^(44*m+372) := by
    have : (28*m+260)+(16*m+112) = 44*m+372 := by ring
    rw [this] at lim; omega
  have hL1 : (10+144*(2*j)+1).log2 < 44*m+372 :=
    (Nat.log2_lt (by omega)).mpr Bbig1
  have wlo : 2^104*3^(10*m+4) ≤ w := Nat.le_add_left _ _
  have whi : w < 2*(2^104*3^(10*m+4)) := by show c.val + M < 2*M; omega
  have mB : m ≤ 10+144*(2*j) := by
    omega
  have cap : (10+144*(2*j)+1).log2+5 < 3^(10*m-1) := by
    have := address_bound' (10*m) (by omega)
    omega
  -- the exact original bank and forward test both miss
  have fwd : ResistantTwoBlockNative.forwardCheck (10+144*(2*j)) (9*(10+144*(2*j))-1) = false := by
    cases fc : ResistantTwoBlockNative.forwardCheck (10+144*(2*j)) (9*(10+144*(2*j))-1) with
    | false => rfl
    | true =>
      obtain ⟨i,hi,pos,fee⟩ := (ResistantTwoBlockNative.forwardCheck_true _ _).mp fc
      have first : shortcutStep^[2] n=9*(10+144*(2*j))-1 := by
        rw [hn]
        change shortcutStep (shortcutStep _) = _
        rw [st_odd (by omega : (39+1152*j)%2=1),
          show (3*(39+1152*j)+1)/2 = 59+1728*j by omega,
          st_odd (by omega : (59+1728*j)%2=1)]
        omega
      have path : shortcutStep^[i+2] n=shortcutStep^[i] (9*(10+144*(2*j))-1) := by
        rw [iterate_add_apply,first]
      have low : shortcutStep^[i] (9*(10+144*(2*j))-1) < n := by clear * - pos fee hn; omega
      have hit := drops_of_iterate (show i+2 ≤ (16*m+112)+(28*m+260)+7 by omega)
        (path.symm ▸ pos) (path.symm ▸ low)
      rw [total] at hit
      exact absurd hit (by decide)
  have bk : TriplingExactWordDecision.bank (10+144*(2*j)) (6*(10+144*(2*j))-1) = false := by
    cases b : TriplingExactWordDecision.bank (10+144*(2*j)) (6*(10+144*(2*j))-1) with
    | false => rfl
    | true =>
      exact absurd ((TriplingExactWordDecision.bank_iff (by omega)).mp b)
        (no_bank hm (by omega) ucong cap)
  have imp : TriplingExactWordDecision.improved (2*j) = false := by
    unfold TriplingExactWordDecision.improved
    simp only [fwd, bk, Bool.or_false, Bool.and_false]
  have bounds : ∀ y i, 0<y → 196609*y ≤ 10+144*(2*j) → shortcutStep^[i] y = 9*(10+144*(2*j))-1 →
      (10+144*(2*j)).log2 < 3*i ∧
        ∃ s ≤ i, (10+144*(2*j))*(10+144*(2*j)).log2 < 16*shortcutStep^[s] y :=
    fun y i _ fee path => late_high hm mB ucong hL fee path
  have rr := DelayedPhysicalBankShare.remaining_recognizers hPay imp
  dsimp only at rr
  obtain ⟨-, -, h4⟩ := rr
  refine ⟨j, w, wlo, whi, phaseM, target0, by rw [←sf, hs], hL, sparseB, hPay,
    fun P hp => DelayedTwentyOneVisitor.original_step hPay hp, imp, bounds, ?_⟩
  rw [h4, TriplingShortAncestorResidual.shortAncestor_iff]
  constructor
  · rintro ⟨y,i,yp,price,clock,visit⟩
    exact ⟨y,i,yp,clock,price,visit,bounds y i yp price visit⟩
  · rintro ⟨y,i,yp,clock,price,visit,-⟩
    exact ⟨y,i,yp,price,clock,visit⟩

#print axioms late_high_overlap
end CollatzConjecture.DelayedVisitorLateHigh
