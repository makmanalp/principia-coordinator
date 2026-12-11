import Mathlib
import Collatz.Community.Ledger.SteepRowSmallerReturn
import Collatz.Community.Ledger.OriginalElasticInversePair

namespace CollatzConjecture.ElasticTowerRow275
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
open SteepRowSmallerReturn (chain stp affOk affRun)
open SteepRowPaper (mem_paper_of_chunk)
open OneFamilyChainEndToEnd (V label_iterate)

set_option maxRecDepth 100000

theorem T_even (k : ℕ) : shortcutStep (2 * k) = k := stp (Or.inl ⟨by omega, rfl⟩)
theorem T_odd (k : ℕ) : shortcutStep (2 * k + 1) = 3 * k + 2 := stp (Or.inr ⟨by omega, by ring⟩)

theorem step_pos {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' x
  · rw [T_even]; omega
  · rw [T_odd]; omega

theorem iter_pos : ∀ k {x : ℕ}, 0 < x → 0 < shortcutStep^[k] x
  | 0, _, h => h
  | k + 1, _, h => by rw [Function.iterate_succ_apply]; exact iter_pos k (step_pos h)

theorem step_half (x : ℕ) : x + 1 ≤ 2 * (shortcutStep x + 1) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' x
  · rw [T_even]; omega
  · rw [T_odd]; omega

theorem iter_half : ∀ k x, x + 1 ≤ 2 ^ k * (shortcutStep^[k] x + 1)
  | 0, x => by simp
  | k + 1, x => by
    rw [Function.iterate_succ_apply]
    calc x + 1 ≤ 2 * (shortcutStep x + 1) := step_half x
      _ ≤ 2 * (2 ^ k * (shortcutStep^[k] (shortcutStep x) + 1)) :=
          Nat.mul_le_mul_left 2 (iter_half k _)
      _ = _ := by ring

theorem oddRun (h a : ℕ) (ha : 0 < a) : shortcutStep^[h] (2 ^ h * a - 1) = 3 ^ h * a - 1 :=
  TriplingProfile214ThickOriginalS.odd_run_endpoint h a ha

/-- Inside an all-odd block the running value never falls below its start. -/
theorem oddRun_mid {k m b : ℕ} (hk : k ≤ m) (hb : 0 < b) :
    2 ^ m * b - 1 ≤ shortcutStep^[k] (2 ^ m * b - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e : 2 ^ (k + r) * b = 2 ^ k * (2 ^ r * b) := by ring
  rw [e, oddRun k _ (by positivity)]
  have : 2 ^ k * (2 ^ r * b) ≤ 3 ^ k * (2 ^ r * b) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) k)
  omega

theorem drops_false : ∀ (N f x : ℕ), (∀ i ≤ f, N ≤ shortcutStep^[i] x) → drops N f x = false
  | N, 0, x, h => by
      have h0 : N ≤ x := h 0 le_rfl
      simp only [drops, decide_eq_false_iff_not, not_and, not_lt]
      exact fun _ => h0
  | N, f + 1, x, h => by
      have h0 : N ≤ x := h 0 (Nat.zero_le _)
      have rest := drops_false N f (shortcutStep x) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this)
      simp only [drops, rest, Bool.or_false, decide_eq_false_iff_not, not_and, not_lt]
      exact fun _ => h0

theorem rN (j : ℕ) : shortcutStep^[12] (70311 + 110592 * j) = 112627 + 177147 * j :=
  chain 12 _ _ rfl j
theorem pN {i : ℕ} (hi : i ≤ 12) (j : ℕ) :
    70311 + 110592 * j ≤ shortcutStep^[i] (70311 + 110592 * j) := by
  have key : affOk i 70311 110592 = true ∧ 70311 ≤ (affRun i 70311 110592).1 ∧
      110592 ≤ (affRun i 70311 110592).2 := by
    interval_cases i <;> exact ⟨rfl, by decide, by decide⟩
  rw [chain i _ _ key.1 j]
  exact Nat.add_le_add key.2.1 (Nat.mul_le_mul_right j key.2.2)

structure Input (n z a : ℕ) : Prop where
  n7 : 7 ≤ n
  z1 : 1 ≤ z
  a651 : a % 1024 = 651
  address : 2 ^ n * (32 * (1 + 27 * a) - 5) = 3 ^ (n + 7) * (592 + 729 * (1 + 9 * z))
  live : drops (4 * (1 + 27 * a) - 1) (Nat.size (4 * (1 + 27 * a) - 1))
    (4 * (1 + 27 * a) - 1) = false

theorem lin_solve (m b c d : ℕ) (hm : 0 < m) (hb : Nat.Coprime b m) :
    ∃ j, b * j + c ≡ d [MOD m] := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨((b : ZMod m)⁻¹ * ((d : ZMod m) - c)).val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
    ← mul_assoc, ZMod.coe_mul_inv_eq_one b hb, one_mul, sub_add_cancel]

/-- The odd buffer: if `T^12 N + 1 = 2^L b`, `N < 2^(L+c)` and `2^(L+2c) ≤ 3^L`, then
`N = 70311 + 110592 j` survives its whole bit-length horizon. -/
theorem N_live {j L c b : ℕ} (hb : 112627 + 177147 * j + 1 = 2 ^ L * b)
    (hN : 70311 + 110592 * j < 2 ^ (L + c)) (hL : 2 ^ (L + 2 * c) ≤ 3 ^ L) :
    drops (70311 + 110592 * j) (Nat.size (70311 + 110592 * j)) (70311 + 110592 * j) = false := by
  have pb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hb; omega
    · exact h
  have hsz : Nat.size (70311 + 110592 * j) ≤ L + c := Nat.size_le.mpr hN
  have h12 : shortcutStep^[12] (70311 + 110592 * j) = 2 ^ L * b - 1 := by rw [rN]; omega
  have p12 : 70311 + 110592 * j ≤ 2 ^ L * b - 1 := by
    have := pN (le_refl 12) j
    rwa [h12] at this
  have hL' : shortcutStep^[L] (2 ^ L * b - 1) = 3 ^ L * b - 1 := oddRun L b pb
  apply drops_false
  intro i hi
  rcases Nat.lt_or_ge i 12 with h | h
  · exact pN (by omega) j
  rcases Nat.lt_or_ge i (12 + L) with h' | h'
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm 12 k, Function.iterate_add_apply, h12]
    have := oddRun_mid (k := k) (m := L) (b := b) (by omega) pb
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h'
    rw [show 12 + L + k = k + (L + 12) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, h12, hL']
    have s := iter_half k (3 ^ L * b - 1)
    have k_le : k ≤ c := by omega
    have q1 : 2 ^ k * (70311 + 110592 * j + 1) ≤ 2 ^ c * 2 ^ (L + c) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) k_le) (Nat.succ_le_of_lt hN)
    have q2 : 2 ^ c * 2 ^ (L + c) = 2 ^ (L + 2 * c) := by rw [← pow_add]; congr 1; ring
    have q3 : 3 ^ L ≤ 3 ^ L * b := Nat.le_mul_of_pos_right _ pb
    have p3 : 1 ≤ 3 ^ L * b := le_trans (Nat.one_le_pow _ _ (by norm_num)) q3
    have q4 : 3 ^ L * b - 1 + 1 = 3 ^ L * b := by omega
    rw [q4] at s
    have m : 2 ^ k * (70311 + 110592 * j + 1) ≤
        2 ^ k * (shortcutStep^[k] (3 ^ L * b - 1) + 1) := by omega
    have := Nat.le_of_mul_le_mul_left m (by positivity)
    omega

theorem pow_four_le (n : ℕ) : 3 ^ (n + 12) ≤ 2 ^ (2 * n + 24) := by
  calc 3 ^ (n + 12) ≤ 4 ^ (n + 12) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * n + 24) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1

/-- A CRT lift without `Nat.chineseRemainder`: solve modulo `D`, then lift `j = j1 + D k` and
solve for `k` modulo `P`; the result is placed in `[D P, 2 D P)`. -/
theorem crt_gen (D P e c d : ℕ) (hD : 0 < D) (hP : 0 < P) (hcD : Nat.Coprime e D)
    (hcP : Nat.Coprime (177147 * D) P) : ∃ j, D * P ≤ j ∧ j < 2 * (D * P) ∧
    e * j + c ≡ d [MOD D] ∧ 177147 * j + 112628 ≡ 0 [MOD P] := by
  obtain ⟨j1, hj1⟩ := lin_solve D e c d hD hcD
  obtain ⟨k, hk⟩ := lin_solve P (177147 * D) (177147 * (j1 % D) + 112628) 0 hP hcP
  have hr : j1 % D < D := Nat.mod_lt _ hD
  have hq : k % P < P := Nat.mod_lt _ hP
  have hm : D * (k % P + 1) ≤ D * P := Nat.mul_le_mul_left D hq
  have e1 : D * (k % P + 1) = D * (k % P) + D := by ring
  have b1 : D * P ≤ j1 % D + D * (k % P) + D * P := by omega
  have b2 : j1 % D + D * (k % P) + D * P < 2 * (D * P) := by omega
  have d1 : j1 % D + D * (k % P) + D * P ≡ j1 [MOD D] := by
    unfold Nat.ModEq
    rw [add_assoc, ← mul_add, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have d2 : j1 % D + D * (k % P) + D * P ≡ j1 % D + D * k [MOD P] := by
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_right]
    exact ((Nat.mod_modEq k P).mul_left D).add_left (j1 % D)
  have e2 : 177147 * (j1 % D + D * k) + 112628 = 177147 * D * k + (177147 * (j1 % D) + 112628) := by
    ring
  have h3 : 177147 * (j1 % D + D * k) + 112628 ≡ 0 [MOD P] := by rw [e2]; exact hk
  exact ⟨_, b1, b2, ((d1.mul_left e).add_right c).trans hj1,
    ((d2.mul_left 177147).add_right 112628).trans h3⟩

/-- The CRT choice of `j`: the address class modulo `3^(n+12)` and the odd buffer of length `L`
modulo `2^L`, lifted into `[3^(n+12) 2^L, 2 · 3^(n+12) 2^L)`. -/
theorem crt_j (n L : ℕ) : ∃ j, 3 ^ (n + 12) * 2 ^ L ≤ j ∧ j < 2 * (3 ^ (n + 12) * 2 ^ L) ∧
    2 ^ (n + 15) * j + 2 ^ n * 20833 ≡ 3 ^ (n + 4) * 1321 [MOD 3 ^ (n + 12)] ∧
    177147 * j + 112628 ≡ 0 [MOD 2 ^ L] :=
  crt_gen (3 ^ (n + 12)) (2 ^ L) (2 ^ (n + 15)) (2 ^ n * 20833) (3 ^ (n + 4) * 1321)
    (by positivity) (by positivity) (Nat.Coprime.pow _ _ (by norm_num))
    (Nat.coprime_mul_iff_left.mpr ⟨Nat.Coprime.pow_right L (by norm_num : Nat.Coprime 177147 2),
      Nat.Coprime.pow _ _ (by norm_num)⟩)

theorem small_le (n : ℕ) : 3 ^ (n + 4) * 1321 ≤ 3 ^ (n + 12) := by
  have e : 3 ^ (n + 12) = 3 ^ (n + 4) * 3 ^ 8 := by ring
  rw [e]; exact Nat.mul_le_mul le_rfl (by norm_num)

theorem addr_rhs (n z : ℕ) : 3 ^ (n + 7) * (592 + 729 * (1 + 9 * z)) =
    27 * (3 ^ (n + 4) * 1321 + 3 ^ (n + 12) * z) := by
  rw [show n + 12 = (n + 4) + 8 by omega, show n + 7 = (n + 4) + 3 by omega, pow_add, pow_add]
  ring

theorem addr_lhs (n j : ℕ) : 2 ^ n * (32 * (1 + 27 * (651 + 1024 * j)) - 5) =
    27 * (2 ^ (n + 15) * j + 2 ^ n * 20833) := by
  have e1 : 32 * (1 + 27 * (651 + 1024 * j)) - 5 = 27 * (20833 + 32768 * j) := by omega
  rw [e1, pow_add]; ring

theorem pow_buffer (c M : ℕ) : 2 ^ (4 * c + M + 2 * c) ≤ 3 ^ (4 * c + M) := by
  have l1 : 2 ^ (4 * c + M + 2 * c) = (2 ^ 6) ^ c * 2 ^ M := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have l2 : 3 ^ (4 * c + M) = (3 ^ 4) ^ c * 3 ^ M := by
    rw [← pow_mul, ← pow_add]
  rw [l1, l2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) c) (Nat.pow_le_pow_left (by norm_num) M)

theorem pow_room (n L : ℕ) : 2 ^ (L + (2 * n + 43)) = 524288 * (2 ^ (2 * n + 24) * 2 ^ L) := by
  rw [show L + (2 * n + 43) = 19 + ((2 * n + 24) + L) by omega, pow_add, pow_add]
  norm_num

/-- **Cofinality.** For every `n ≥ 7` and every bound `M` there is a member of the family with
`Y > M`, by the CRT odd-buffer construction of n-bdccd8abef. -/
set_option maxHeartbeats 1000000 in
theorem cofinal (n : ℕ) (hn : 7 ≤ n) (M : ℕ) : ∃ z a, Input n z a ∧ M < 1 + 27 * a := by
  obtain ⟨j, jlo, jhi, A, B⟩ := crt_j n (4 * (2 * n + 43) + M)
  have hpow := pow_buffer (2 * n + 43) M
  have e5 := pow_room n (4 * (2 * n + 43) + M)
  have hD2 : 3 ^ (n + 12) * 2 ^ (4 * (2 * n + 43) + M) ≤
      2 ^ (2 * n + 24) * 2 ^ (4 * (2 * n + 43) + M) := Nat.mul_le_mul_right _ (pow_four_le n)
  have sm := small_le n
  have ar := addr_rhs n
  have al := addr_lhs n j
  have lt2 := @Nat.lt_two_pow_self (4 * (2 * n + 43) + M)
  have hLM : M ≤ 4 * (2 * n + 43) + M := Nat.le_add_left _ _
  generalize 4 * (2 * n + 43) + M = L at *
  generalize 2 * n + 43 = c at *
  obtain ⟨b, hb⟩ := (Nat.modEq_zero_iff_dvd.mp B)
  generalize 3 ^ (n + 12) = D at *
  have pL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have Dpos : 0 < D := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · rw [h0] at sm; have := Nat.one_le_pow (n + 4) 3 (by norm_num); omega
    · exact h0
  have DL : 2 ^ L ≤ D * 2 ^ L := Nat.le_mul_of_pos_left _ Dpos
  have Dj : D ≤ j := le_trans (Nat.le_mul_of_pos_right _ (by omega)) jlo
  have p15 : 2 ≤ 2 ^ (n + 15) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n + 15) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have big : 2 * D ≤ 2 ^ (n + 15) * j := Nat.mul_le_mul p15 Dj
  have hle : 3 ^ (n + 4) * 1321 ≤ 2 ^ (n + 15) * j + 2 ^ n * 20833 := by omega
  obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd' hle).mp A.symm
  have z1 : 1 ≤ z := by
    rcases Nat.eq_zero_or_pos z with h0 | h0
    · rw [h0, Nat.mul_zero] at hz; omega
    · exact h0
  refine ⟨z, 651 + 1024 * j, ⟨hn, z1, by omega, ?_, ?_⟩, by omega⟩
  · rw [al, ar z]
    have e3 : 2 ^ (n + 15) * j + 2 ^ n * 20833 = 3 ^ (n + 4) * 1321 + D * z := by omega
    rw [e3]
  · have eN : 4 * (1 + 27 * (651 + 1024 * j)) - 1 = 70311 + 110592 * j := by omega
    rw [eN]
    have E1 : 1 ≤ 2 ^ (2 * n + 24) * 2 ^ L := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hN : 70311 + 110592 * j < 2 ^ (L + c) := by rw [e5]; omega
    exact N_live (L := L) (c := c) (b := b) (by omega) hN hpow

#print axioms cofinal
end CollatzConjecture.ElasticTowerRow275
