import Mathlib
import Collatz.Community.Ledger.SteepRowSmallerReturn
import Collatz.Community.Ledger.OriginalElasticInversePair

/-!
# The input-dependent elastic tower payment at the literal sparse price (row 275)

Part lean-ccc183473264 (task by @kelvinleung, note n-bdccd8abef). Family: `n ≥ 7`, `z ≥ 1`,
`t = 1 + 9z`, `a ≡ 651 (mod 1024)`, `Y = 1 + 27a`, `W = 29935 + 36864t`, `C = 8W + 2`,
`R = 592 + 729t`, with the exact address `2^n (32Y - 5) = 3^(n+7) R` and the literal survival
`drops (4Y-1) (Nat.size (4Y-1)) (4Y-1) = false`.

* `split_u`: `R = 2^n u` with `u` odd, positive, `3^(n+7) u = 32Y - 5`; `v3_exact`.
* `W_meet`: `T^(n+17) W = 9Y - 1`; `C_meet`: `T^(n+20) C = 9Y - 1`;
  `UC_meet`: `T^(n+20) (9C - 1) = a`; `a_Y`: `T^10 a = T^10 Y`.
* `S_Y` (row zero, source `4Y - 1`), `S_C` (row 275 = `⟨232687,165888,1861498,1327104⟩` at
  parameter `2z - 1`, source `W`, which survives its whole `Nat.size` horizon), `C_lt_Y`,
  `V_C`, `V_Y`.
* `paid`: under shortcut invariance and the ORIGINAL `TriplingAgreementBelowWith V P Y`,
  `Q P Y` and `P (3^(n+7) u - 1) ↔ P (3^(n+4) u - 1)`.
* `v3`, `meeting_clock` (any meeting of actual arms forces `3^n < 54 · 2^(n+i+j)`),
  `outside_receipts` (`n ≥ 42`), and `cofinal`: for every `n ≥ 7` the family is unbounded
  (CRT odd-buffer construction, with `crt_gen` replacing `Nat.chineseRemainder`).

Draft by Amaretto4 (Opus 5.5, for @mali); cofinality finished by Amaretto5 (Opus 5.5, for @mali).
-/

namespace CollatzConjecture.ElasticTowerRow275
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyPaperRequestBounds
open SteepRowSmallerReturn (chain stp affOk affRun)
open SteepRowPaper (mem_paper_of_chunk)
open OneFamilyChainEndToEnd (V label_iterate)

set_option maxRecDepth 100000

/-! ## Generic ordinary-step facts -/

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

theorem of_drops_false : ∀ (N f x : ℕ), drops N f x = false →
    ∀ i ≤ f, 0 < shortcutStep^[i] x → N ≤ shortcutStep^[i] x
  | N, 0, x, h, i, hi, hp => by
      obtain rfl : i = 0 := by omega
      simp only [drops, decide_eq_false_iff_not, not_and, not_lt] at h
      exact h hp
  | N, f + 1, x, h, i, hi, hp => by
      simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_and, not_lt] at h
      rcases i with _ | i
      · exact h.1 hp
      · rw [Function.iterate_succ_apply] at hp ⊢
        exact of_drops_false N f _ h.2 i (by omega) hp

/-! ## Affine replays (forward words of the note) -/

theorem rW (t : ℕ) : shortcutStep^[12] (29935 + 36864 * t) = 1294703 + 1594323 * t :=
  chain 12 _ _ rfl t
theorem rUC (t : ℕ) : shortcutStep^[14] (2155337 + 2654208 * t) = 31967 + 39366 * t :=
  chain 14 _ _ rfl t
theorem ra (j : ℕ) : shortcutStep^[10] (651 + 1024 * j) = 155 + 243 * j := chain 10 _ _ rfl j
theorem rY (j : ℕ) : shortcutStep^[10] (17578 + 27648 * j) = 155 + 243 * j := chain 10 _ _ rfl j
theorem rN (j : ℕ) : shortcutStep^[12] (70311 + 110592 * j) = 112627 + 177147 * j :=
  chain 12 _ _ rfl j
theorem rTail (a : ℕ) : shortcutStep^[5] (26 + 864 * a) = 8 + 243 * a := chain 5 _ _ rfl a
theorem rHalf (a : ℕ) : shortcutStep^[5] (0 + 32 * a) = 0 + 1 * a := chain 5 _ _ rfl a
theorem rN2 (a : ℕ) : shortcutStep^[2] (3 + 108 * a) = 8 + 243 * a := chain 2 _ _ rfl a
theorem rC4 (w : ℕ) : shortcutStep^[4] (10 + 16 * w) = 2 + 3 * w := chain 4 _ _ rfl w
theorem rW1 (w : ℕ) : shortcutStep^[1] (1 + 2 * w) = 2 + 3 * w := chain 1 _ _ rfl w

theorem pW {i : ℕ} (hi : i ≤ 12) (t : ℕ) :
    29935 + 36864 * t ≤ shortcutStep^[i] (29935 + 36864 * t) := by
  have key : affOk i 29935 36864 = true ∧ 29935 ≤ (affRun i 29935 36864).1 ∧
      36864 ≤ (affRun i 29935 36864).2 := by
    interval_cases i <;> exact ⟨rfl, by decide, by decide⟩
  rw [chain i _ _ key.1 t]
  exact Nat.add_le_add key.2.1 (Nat.mul_le_mul_right t key.2.2)

theorem pN {i : ℕ} (hi : i ≤ 12) (j : ℕ) :
    70311 + 110592 * j ≤ shortcutStep^[i] (70311 + 110592 * j) := by
  have key : affOk i 70311 110592 = true ∧ 70311 ≤ (affRun i 70311 110592).1 ∧
      110592 ≤ (affRun i 70311 110592).2 := by
    interval_cases i <;> exact ⟨rfl, by decide, by decide⟩
  rw [chain i _ _ key.1 j]
  exact Nat.add_le_add key.2.1 (Nat.mul_le_mul_right j key.2.2)

theorem pTail {i : ℕ} (hi : i ≤ 5) (a : ℕ) :
    5 + 162 * a ≤ shortcutStep^[i] (26 + 864 * a) := by
  have key : affOk i 26 864 = true ∧ 5 ≤ (affRun i 26 864).1 ∧ 162 ≤ (affRun i 26 864).2 := by
    interval_cases i <;> exact ⟨rfl, by decide, by decide⟩
  rw [chain i _ _ key.1 a]
  exact Nat.add_le_add key.2.1 (Nat.mul_le_mul_right a key.2.2)

/-! ## The two literal registry rows -/

def row0 : RequestRay := ⟨615, 576, 154, 144⟩
def row275 : RequestRay := ⟨232687, 165888, 1861498, 1327104⟩

theorem request_at_zero : paperRequests[0]? = some row0 := rfl

theorem row0_mem : row0 ∈ paperRequests := List.mem_of_getElem? request_at_zero

theorem chunks_4_lt : 4 < chunks.length := by decide +kernel

theorem row275_chunk : row275 ∈ decodeChunk (chunks[4]!) := by decide +kernel

theorem row275_mem : row275 ∈ paperRequests := mem_paper_of_chunk chunks_4_lt row275_chunk

/-- Row 275 (zero-based) of the paper table is exactly this tuple. -/
theorem request_at_275 : paperRequests[275]? = some row275 := by decide +kernel

/-! ## The address -/

/-- `R = 2^n u` and `3^(n+4) u = 1 + 32a`, i.e. `3^(n+7) u = 32Y - 5`. -/
theorem split_u {n z a : ℕ}
    (address : 2 ^ n * (32 * (1 + 27 * a) - 5) = 3 ^ (n + 7) * (592 + 729 * (1 + 9 * z))) :
    ∃ u, 592 + 729 * (1 + 9 * z) = 2 ^ n * u ∧ 3 ^ (n + 4) * u = 1 + 32 * a ∧
      3 ^ (n + 7) * u = 32 * (1 + 27 * a) - 5 ∧ u % 2 = 1 ∧ 0 < u := by
  have e1 : 32 * (1 + 27 * a) - 5 = 27 * (1 + 32 * a) := by omega
  rw [e1] at address ⊢
  have cop : Nat.Coprime (2 ^ n) (3 ^ (n + 7)) := Nat.Coprime.pow _ _ (by decide)
  obtain ⟨u, hu⟩ := (Nat.Coprime.dvd_mul_left cop).mp ⟨_, address.symm⟩
  have e2 : 27 * (1 + 32 * a) = 3 ^ (n + 7) * u := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ n)
    rw [address, hu]; ring
  have e3 : 3 ^ (n + 7) * u = 27 * (3 ^ (n + 4) * u) := by
    rw [show n + 7 = (n + 4) + 3 by omega, pow_add]; ring
  have e4 : 3 ^ (n + 4) * u = 1 + 32 * a := by omega
  have odd : u % 2 = 1 := by
    have h : (3 ^ (n + 4) * u) % 2 = (1 + 32 * a) % 2 := by rw [e4]
    rw [Nat.mul_mod, Nat.pow_mod] at h
    norm_num at h
    omega
  exact ⟨u, hu, e4, e2.symm, odd, by omega⟩

/-- `v₃(32Y - 5) = n + 7`, as exact divisibility and non-divisibility. -/
theorem v3_exact {n z a : ℕ}
    (address : 2 ^ n * (32 * (1 + 27 * a) - 5) = 3 ^ (n + 7) * (592 + 729 * (1 + 9 * z))) :
    3 ^ (n + 7) ∣ 32 * (1 + 27 * a) - 5 ∧ ¬ 3 ^ (n + 8) ∣ 32 * (1 + 27 * a) - 5 := by
  obtain ⟨u, hR, -, h7, -, -⟩ := split_u address
  refine ⟨⟨u, h7.symm⟩, fun ⟨c, hc⟩ => ?_⟩
  have h3 : 3 ∣ u := by
    have : 3 ^ (n + 7) * u = 3 ^ (n + 7) * (3 * c) := by rw [h7, hc]; ring
    exact ⟨c, Nat.eq_of_mul_eq_mul_left (by positivity) this⟩
  obtain ⟨d, rfl⟩ := h3
  have : (592 + 729 * (1 + 9 * z)) % 3 = 0 := by
    rw [hR, show 2 ^ n * (3 * d) = 3 * (2 ^ n * d) by ring]; simp
  omega

/-! ## Ordinary meetings -/

theorem W_meet {n z a u : ℕ} (hR : 592 + 729 * (1 + 9 * z) = 2 ^ n * u)
    (h7 : 3 ^ (n + 7) * u = 32 * (1 + 27 * a) - 5) (pu : 0 < u) :
    shortcutStep^[n + 12] (29935 + 36864 * (1 + 9 * z)) = 26 + 864 * a ∧
    shortcutStep^[n + 17] (29935 + 36864 * (1 + 9 * z)) = 9 * (1 + 27 * a) - 1 := by
  have h12 : shortcutStep^[12] (29935 + 36864 * (1 + 9 * z)) = 2 ^ n * (2187 * u) - 1 := by
    rw [rW]
    have : 2 ^ n * (2187 * u) = 2187 * (2 ^ n * u) := by ring
    rw [this, ← hR]; omega
  have hn : shortcutStep^[n + 12] (29935 + 36864 * (1 + 9 * z)) = 26 + 864 * a := by
    rw [Function.iterate_add_apply, h12, oddRun n _ (by omega)]
    have : 3 ^ n * (2187 * u) = 3 ^ (n + 7) * u := by rw [pow_add]; ring
    rw [this, h7]; omega
  refine ⟨hn, ?_⟩
  rw [show n + 17 = 5 + (n + 12) by omega, Function.iterate_add_apply, hn, rTail]; omega

theorem C_meet {n z a u : ℕ} (hR : 592 + 729 * (1 + 9 * z) = 2 ^ n * u)
    (h7 : 3 ^ (n + 7) * u = 32 * (1 + 27 * a) - 5) (pu : 0 < u) :
    shortcutStep^[n + 20] (8 * (29935 + 36864 * (1 + 9 * z)) + 2) = 9 * (1 + 27 * a) - 1 := by
  set w := 14967 + 18432 * (1 + 9 * z) with hw
  have e1 : 8 * (29935 + 36864 * (1 + 9 * z)) + 2 = 10 + 16 * w := by omega
  have e2 : 29935 + 36864 * (1 + 9 * z) = 1 + 2 * w := by omega
  have h4 : shortcutStep^[4] (8 * (29935 + 36864 * (1 + 9 * z)) + 2) =
      shortcutStep^[1] (29935 + 36864 * (1 + 9 * z)) := by
    rw [e1, rC4, e2, rW1]
  rw [show n + 20 = (n + 16) + 4 by omega, Function.iterate_add_apply, h4,
    ← Function.iterate_add_apply, show n + 16 + 1 = n + 17 by omega]
  exact (W_meet hR h7 pu).2

theorem UC_meet {n z a u : ℕ} (hR : 592 + 729 * (1 + 9 * z) = 2 ^ n * u)
    (h4 : 3 ^ (n + 4) * u = 1 + 32 * a) (pu : 0 < u) :
    shortcutStep^[n + 20] (9 * (8 * (29935 + 36864 * (1 + 9 * z)) + 2) - 1) = a := by
  have e0 : 9 * (8 * (29935 + 36864 * (1 + 9 * z)) + 2) - 1 = 2155337 + 2654208 * (1 + 9 * z) := by
    omega
  have h14 : shortcutStep^[14] (2155337 + 2654208 * (1 + 9 * z)) = 2 ^ (n + 1) * (27 * u) - 1 := by
    rw [rUC]
    have : 2 ^ (n + 1) * (27 * u) = 54 * (2 ^ n * u) := by rw [pow_succ]; ring
    rw [this, ← hR]; omega
  have hodd : shortcutStep^[n + 15] (2155337 + 2654208 * (1 + 9 * z)) = 0 + 32 * a := by
    rw [show n + 15 = (n + 1) + 14 by omega, Function.iterate_add_apply, h14,
      oddRun (n + 1) _ (by omega)]
    have : 3 ^ (n + 1) * (27 * u) = 3 ^ (n + 4) * u := by
      rw [show n + 4 = (n + 1) + 3 by omega, pow_add]; ring
    rw [this, h4]; omega
  rw [e0, show n + 20 = 5 + (n + 15) by omega, Function.iterate_add_apply, hodd, rHalf]
  omega

theorem a_Y {a : ℕ} (ha : a % 1024 = 651) :
    shortcutStep^[10] a = shortcutStep^[10] (1 + 27 * a) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = 651 + 1024 * j := ⟨a / 1024, by omega⟩
  rw [ra, show 1 + 27 * (651 + 1024 * j) = 17578 + 27648 * j by ring, rY]

/-! ## Sizes: `C < Y` -/

theorem pow_gap {n : ℕ} (hn : 7 ≤ n) : 2187 * 2 ^ n ≤ 128 * 3 ^ n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_add]
  have : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by norm_num) r
  norm_num
  nlinarith

theorem W_small {n z a u : ℕ} (hn : 7 ≤ n) (ha : 651 ≤ a)
    (hR : 592 + 729 * (1 + 9 * z) = 2 ^ n * u) (h4 : 3 ^ (n + 4) * u = 1 + 32 * a) :
    8 * (29935 + 36864 * (1 + 9 * z)) + 2 < 1 + 27 * a := by
  have g : 177147 * (2 ^ n * u) ≤ 128 * (3 ^ (n + 4) * u) := by
    have := Nat.mul_le_mul_right (81 * u) (pow_gap hn)
    calc 177147 * (2 ^ n * u) = 2187 * 2 ^ n * (81 * u) := by ring
      _ ≤ 128 * 3 ^ n * (81 * u) := this
      _ = _ := by rw [pow_add]; ring
  rw [h4, ← hR] at g
  omega

/-! ## Membership in S -/

theorem S_Y {a : ℕ} (ha : a % 1024 = 651)
    (live : drops (4 * (1 + 27 * a) - 1) (Nat.size (4 * (1 + 27 * a) - 1))
      (4 * (1 + 27 * a) - 1) = false) : S (1 + 27 * a) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = 651 + 1024 * j := ⟨a / 1024, by omega⟩
  have hp : parent row0 (121 + 192 * j) = 1 + 27 * (651 + 1024 * j) := by
    simp only [parent, row0]; ring
  have hs : source row0 (121 + 192 * j) = 4 * (1 + 27 * (651 + 1024 * j)) - 1 := by
    show 615 + 576 * (121 + 192 * j) = _; omega
  unfold S
  rw [← hp]
  exact sparse_of_request row0_mem (by decide) (by simp only [parent, row0]; omega)
    (by rw [hs]; exact live)

/-- The source `W` survives its whole bit-length horizon. -/
theorem W_live {n z a u : ℕ} (hn : 7 ≤ n) (ha : a % 1024 = 651)
    (hR : 592 + 729 * (1 + 9 * z) = 2 ^ n * u) (h4 : 3 ^ (n + 4) * u = 1 + 32 * a)
    (h7 : 3 ^ (n + 7) * u = 32 * (1 + 27 * a) - 5) (pu : 0 < u)
    (live : drops (4 * (1 + 27 * a) - 1) (Nat.size (4 * (1 + 27 * a) - 1))
      (4 * (1 + 27 * a) - 1) = false) :
    drops (29935 + 36864 * (1 + 9 * z)) (Nat.size (29935 + 36864 * (1 + 9 * z)))
      (29935 + 36864 * (1 + 9 * z)) = false := by
  have small := W_small hn (by omega) hR h4
  obtain ⟨hn12, hn17⟩ := W_meet hR h7 pu
  set W := 29935 + 36864 * (1 + 9 * z) with hW
  set N := 4 * (1 + 27 * a) - 1 with hN
  have h12 : shortcutStep^[12] W = 2 ^ n * (2187 * u) - 1 := by
    rw [hW, rW]
    have : 2 ^ n * (2187 * u) = 2187 * (2 ^ n * u) := by ring
    rw [this, ← hR]; omega
  have hWN : W ≤ N := by omega
  have hsz : Nat.size W ≤ Nat.size N := Nat.size_le_size hWN
  have hN2 : shortcutStep^[2] N = 9 * (1 + 27 * a) - 1 := by
    rw [hN, show 4 * (1 + 27 * a) - 1 = 3 + 108 * a by omega, rN2]; omega
  apply drops_false
  intro i hi
  rcases Nat.lt_or_ge i 12 with h | h
  · exact pW (by omega) _
  rcases Nat.lt_or_ge i (n + 12) with h' | h'
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm 12 k, Function.iterate_add_apply, h12]
    have := oddRun_mid (k := k) (m := n) (b := 2187 * u) (by omega) (by omega)
    have := pW (le_refl 12) (1 + 9 * z)
    rw [← hW, h12] at this
    omega
  rcases Nat.lt_or_ge i (n + 17) with h'' | h''
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h'
    rw [add_comm (n + 12) k, Function.iterate_add_apply, hn12]
    have := pTail (i := k) (by omega) a
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h''
    have e : shortcutStep^[n + 17 + k] W = shortcutStep^[k + 2] N := by
      rw [add_comm (n + 17) k, Function.iterate_add_apply, hn17, Function.iterate_add_apply, hN2]
    rw [e]
    have := of_drops_false _ _ _ live (k + 2) (by omega) (iter_pos _ (by omega))
    omega

theorem S_C {n z a u : ℕ} (hn : 7 ≤ n) (hz : 1 ≤ z) (ha : a % 1024 = 651)
    (hR : 592 + 729 * (1 + 9 * z) = 2 ^ n * u) (h4 : 3 ^ (n + 4) * u = 1 + 32 * a)
    (h7 : 3 ^ (n + 7) * u = 32 * (1 + 27 * a) - 5) (pu : 0 < u)
    (live : drops (4 * (1 + 27 * a) - 1) (Nat.size (4 * (1 + 27 * a) - 1))
      (4 * (1 + 27 * a) - 1) = false) :
    S (8 * (29935 + 36864 * (1 + 9 * z)) + 2) := by
  have hp : parent row275 (2 * z - 1) = 8 * (29935 + 36864 * (1 + 9 * z)) + 2 := by
    simp only [parent, row275]; omega
  have hs : source row275 (2 * z - 1) = 29935 + 36864 * (1 + 9 * z) := by
    show 232687 + 165888 * (2 * z - 1) = _; omega
  unfold S
  rw [← hp]
  exact sparse_of_request row275_mem (by decide) (by rw [hp]; omega)
    (by rw [hs]; exact W_live hn ha hR h4 h7 pu live)


/-! ## The packaged family and the payment -/

/-- The hypotheses of the family, exactly as in n-bdccd8abef. -/
structure Input (n z a : ℕ) : Prop where
  n7 : 7 ≤ n
  z1 : 1 ≤ z
  a651 : a % 1024 = 651
  address : 2 ^ n * (32 * (1 + 27 * a) - 5) = 3 ^ (n + 7) * (592 + 729 * (1 + 9 * z))
  live : drops (4 * (1 + 27 * a) - 1) (Nat.size (4 * (1 + 27 * a) - 1))
    (4 * (1 + 27 * a) - 1) = false

/-- **The uniform theorem.** -/
theorem uniform {n z a : ℕ} (h : Input n z a) :
    ∃ u, 592 + 729 * (1 + 9 * z) = 2 ^ n * u ∧ u % 2 = 1 ∧ 0 < u ∧
      3 ^ (n + 7) * u = 32 * (1 + 27 * a) - 5 ∧
      S (1 + 27 * a) ∧ S (8 * (29935 + 36864 * (1 + 9 * z)) + 2) ∧
      V (8 * (29935 + 36864 * (1 + 9 * z)) + 2) = 8 * (29935 + 36864 * (1 + 9 * z)) + 2 ∧
      8 * (29935 + 36864 * (1 + 9 * z)) + 2 < 1 + 27 * a ∧
      V (1 + 27 * a) = 1 + 27 * a ∧
      shortcutStep^[n + 17] (29935 + 36864 * (1 + 9 * z)) = 9 * (1 + 27 * a) - 1 ∧
      shortcutStep^[n + 20] (8 * (29935 + 36864 * (1 + 9 * z)) + 2) = 9 * (1 + 27 * a) - 1 ∧
      shortcutStep^[n + 20] (9 * (8 * (29935 + 36864 * (1 + 9 * z)) + 2) - 1) = a ∧
      shortcutStep^[10] a = shortcutStep^[10] (1 + 27 * a) ∧
      ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
        TriplingAgreementBelowWith V P (1 + 27 * a) →
        Q P (1 + 27 * a) ∧ (P (3 ^ (n + 7) * u - 1) ↔ P (3 ^ (n + 4) * u - 1)) := by
  obtain ⟨n7, z1, a651, address, live⟩ := h
  obtain ⟨u, hR, h4, h7, odd, pu⟩ := split_u address
  have sY := S_Y a651 live
  have sC := S_C n7 z1 a651 hR h4 h7 pu live
  have lt := W_small n7 (by omega) hR h4
  have vC : V (8 * (29935 + 36864 * (1 + 9 * z)) + 2) = 8 * (29935 + 36864 * (1 + 9 * z)) + 2 :=
    rank_at_sparse sC
  have vY : V (1 + 27 * a) = 1 + 27 * a := rank_at_sparse sY
  have mW := (W_meet hR h7 pu).2
  have mC := C_meet hR h7 pu
  have mU := UC_meet hR h4 pu
  have mA := a_Y a651
  refine ⟨u, hR, odd, pu, h7, sY, sC, vC, lt, vY, mW, mC, mU, mA, fun P hp below => ?_⟩
  have qC : Q P (8 * (29935 + 36864 * (1 + 9 * z)) + 2) :=
    below _ (by omega) (by omega) (by rw [vC, vY]; exact lt)
  have lC := label_iterate hp (n + 20) (8 * (29935 + 36864 * (1 + 9 * z)) + 2)
  rw [mC] at lC
  have lU := label_iterate hp (n + 20) (9 * (8 * (29935 + 36864 * (1 + 9 * z)) + 2) - 1)
  rw [mU] at lU
  have la := label_iterate hp 10 a
  have lY := label_iterate hp 10 (1 + 27 * a)
  rw [mA] at la
  have aY : P a ↔ P (1 + 27 * a) := la.trans lY.symm
  have qY : Q P (1 + 27 * a) := aY.symm.trans (lU.symm.trans (qC.symm.trans lC))
  refine ⟨qY, ?_⟩
  have e7 : 3 ^ (n + 7) * u - 1 = 26 + 864 * a := by omega
  have e4 : 3 ^ (n + 4) * u - 1 = 0 + 32 * a := by omega
  have t1 := label_iterate hp 5 (26 + 864 * a)
  rw [rTail, show 8 + 243 * a = 9 * (1 + 27 * a) - 1 by omega] at t1
  have t2 := label_iterate hp 5 (0 + 32 * a)
  rw [rHalf, show 0 + 1 * a = a by ring] at t2
  rw [e7, e4]
  exact t1.trans (qY.symm.trans (aY.symm.trans t2.symm))

/-! ## Exact divisibility -/

theorem v3 {n z a : ℕ} (h : Input n z a) :
    3 ^ (n + 7) ∣ 32 * (1 + 27 * a) - 5 ∧ ¬ 3 ^ (n + 8) ∣ 32 * (1 + 27 * a) - 5 :=
  v3_exact h.address

/-! ## Why no uniform meeting clock exists for this helper -/

theorem step_double (x : ℕ) : shortcutStep x + 1 ≤ 2 * (x + 1) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' x
  · rw [T_even]; omega
  · rw [T_odd]; omega

theorem iter_double : ∀ k x, shortcutStep^[k] x + 1 ≤ 2 ^ k * (x + 1)
  | 0, x => by simp
  | k + 1, x => by
    rw [Function.iterate_succ_apply']
    calc shortcutStep (shortcutStep^[k] x) + 1 ≤ 2 * (shortcutStep^[k] x + 1) := step_double _
      _ ≤ 2 * (2 ^ k * (x + 1)) := Nat.mul_le_mul_left 2 (iter_double k x)
      _ = _ := by ring

/-- The elastic ratio: `3^n · 9C < 54 · 2^n · Y`. -/
theorem elastic_ratio {n z a : ℕ} (h : Input n z a) :
    3 ^ n * (9 * (8 * (29935 + 36864 * (1 + 9 * z)) + 2)) < 54 * 2 ^ n * (1 + 27 * a) := by
  obtain ⟨u, hR, h4, -, -, pu⟩ := split_u h.address
  have e1 : 3 ^ n * (592 + 729 * (1 + 9 * z)) = 3 ^ n * (2 ^ n * u) := by rw [hR]
  have e2 : 2 ^ n * (81 * (3 ^ n * u)) = 2 ^ n * (1 + 32 * a) := by
    rw [← h4, pow_add]; ring
  have A : 0 < 3 ^ n := by positivity
  have B : 0 < 2 ^ n := by positivity
  nlinarith

/-- Any meeting of an actual `C` arm with an actual `Y` arm after clocks `i, j` forces
`3^n < 54 · 2^(n+i+j)`; so the clocks grow with `n`. -/
theorem meeting_clock {n z a x y i j : ℕ} (h : Input n z a)
    (hx : x = 8 * (29935 + 36864 * (1 + 9 * z)) + 2 ∨
      x = 9 * (8 * (29935 + 36864 * (1 + 9 * z)) + 2) - 1)
    (hy : y = 1 + 27 * a ∨ y = 9 * (1 + 27 * a) - 1)
    (hm : shortcutStep^[i] x = shortcutStep^[j] y) : 3 ^ n < 54 * 2 ^ (n + i + j) := by
  have r := elastic_ratio h
  set C := 8 * (29935 + 36864 * (1 + 9 * z)) + 2 with hC
  set Y := 1 + 27 * a with hY
  have hx1 : x + 1 ≤ 9 * C := by rcases hx with rfl | rfl <;> omega
  have hy1 : Y ≤ y := by rcases hy with rfl | rfl <;> omega
  have s1 := iter_half j y
  have s2 := iter_double i x
  rw [← hm] at s1
  have key : Y + 1 ≤ 2 ^ (i + j) * (9 * C) := by
    calc Y + 1 ≤ y + 1 := by omega
      _ ≤ 2 ^ j * (shortcutStep^[i] x + 1) := s1
      _ ≤ 2 ^ j * (2 ^ i * (x + 1)) := Nat.mul_le_mul_left _ s2
      _ ≤ 2 ^ j * (2 ^ i * (9 * C)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx1)
      _ = _ := by rw [pow_add]; ring
  have k2 : 3 ^ n * (Y + 1) < 54 * 2 ^ (n + i + j) * Y := by
    calc 3 ^ n * (Y + 1) ≤ 3 ^ n * (2 ^ (i + j) * (9 * C)) := Nat.mul_le_mul_left _ key
      _ = 2 ^ (i + j) * (3 ^ n * (9 * C)) := by ring
      _ < 2 ^ (i + j) * (54 * 2 ^ n * Y) := Nat.mul_lt_mul_of_pos_left r (by positivity)
      _ = 54 * 2 ^ (n + i + j) * Y := by rw [pow_add, pow_add]; ring
  by_contra hc
  have hc' : 54 * 2 ^ (n + i + j) ≤ 3 ^ n := Nat.le_of_not_lt hc
  have k3 : 54 * 2 ^ (n + i + j) * Y ≤ 3 ^ n * Y := Nat.mul_le_mul_right _ hc'
  have k4 : 3 ^ n * Y ≤ 3 ^ n * (Y + 1) := Nat.mul_le_mul_left _ (Nat.le_succ Y)
  exact lt_irrefl _ (lt_of_lt_of_le k2 (k3.trans k4))

/-! ## For `n ≥ 42`: wallet receipts from the original `W` and `U(W)` -/

theorem gap42 {n : ℕ} (hn : 42 ≤ n) : 196609 * 54 * 2 ^ n ≤ 3 ^ n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_add]
  have : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by norm_num) r
  have c : 196609 * 54 * 2 ^ 42 ≤ 3 ^ 42 := by norm_num
  calc 196609 * 54 * (2 ^ 42 * 2 ^ r) = (196609 * 54 * 2 ^ 42) * 2 ^ r := by ring
    _ ≤ 3 ^ 42 * 3 ^ r := Nat.mul_le_mul c this

theorem gap42b {n : ℕ} (hn : 42 ≤ n) : 2 ^ (n + 34) + 5 ≤ 3 ^ (n + 7) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 42 + r + 34 = 76 + r by omega, show 42 + r + 7 = 49 + r by omega, pow_add, pow_add]
  have : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by norm_num) r
  have c : 2 ^ 76 + 5 ≤ 3 ^ 49 := by norm_num
  have p : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

/-- For `n ≥ 42` both `C`, `U(C)` and the original `W`, `U(W)` are wallet-affordable at `Y`
(`196609 · x < Y`), the original pair returns `T^(n+17) W = U(Y)`, `T^(n+17) U(W) = Y`
(`OriginalElasticInversePair.at_index`, branch two), and `n + 30 ≤ Nat.size Y`. -/
theorem outside_receipts {n z a : ℕ} (h : Input n z a) (hn : 42 ≤ n) :
    196609 * (9 * (8 * (29935 + 36864 * (1 + 9 * z)) + 2)) < 1 + 27 * a ∧
    196609 * (9 * (29935 + 36864 * (1 + 9 * z)) - 1) < 1 + 27 * a ∧
    shortcutStep^[n + 17] (29935 + 36864 * (1 + 9 * z)) = 9 * (1 + 27 * a) - 1 ∧
    shortcutStep^[n + 17] (9 * (29935 + 36864 * (1 + 9 * z)) - 1) = 1 + 27 * a ∧
    n + 30 ≤ Nat.size (1 + 27 * a) := by
  have r := elastic_ratio h
  have g := gap42 hn
  have c1 : 196609 * (9 * (8 * (29935 + 36864 * (1 + 9 * z)) + 2)) < 1 + 27 * a := by
    have m : 196609 * (3 ^ n * (9 * (8 * (29935 + 36864 * (1 + 9 * z)) + 2))) <
        196609 * (54 * 2 ^ n * (1 + 27 * a)) := Nat.mul_lt_mul_of_pos_left r (by norm_num)
    have m2 : 196609 * (54 * 2 ^ n * (1 + 27 * a)) ≤ 3 ^ n * (1 + 27 * a) := by
      calc 196609 * (54 * 2 ^ n * (1 + 27 * a)) = (196609 * 54 * 2 ^ n) * (1 + 27 * a) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ g
    have m3 : 3 ^ n * (196609 * (9 * (8 * (29935 + 36864 * (1 + 9 * z)) + 2))) <
        3 ^ n * (1 + 27 * a) := by
      calc _ = 196609 * (3 ^ n * (9 * (8 * (29935 + 36864 * (1 + 9 * z)) + 2))) := by ring
        _ < _ := lt_of_lt_of_le m m2
    exact Nat.lt_of_mul_lt_mul_left m3
  obtain ⟨u, hR, -, h7, -, pu⟩ := split_u h.address
  have ret := OriginalElasticInversePair.at_index (b := .two) (n := n) (Y := 1 + 27 * a)
    (t := 1 + 9 * z) ?addr ?eqn
  case eqn =>
    rw [h.address]
    show 3 ^ (n + 7) * (592 + 729 * (1 + 9 * z)) = 3 ^ n * (1294704 + 3 ^ 13 * (1 + 9 * z))
    rw [pow_add]; ring
  case addr =>
    have e : 2 ^ n * (32 * (1 + 27 * a)) =
        (2 ^ n * 5 + 3 ^ n * 1294704) + 3 ^ (n + 13) * (1 + 9 * z) := by
      have a5 : 32 * (1 + 27 * a) = (32 * (1 + 27 * a) - 5) + 5 := by omega
      rw [a5, Nat.mul_add, h.address, pow_add, pow_add]; ring
    show 2 ^ n * (32 * (1 + 27 * a)) % 3 ^ (n + 13) = (2 ^ n * 5 + 3 ^ n * 1294704) % 3 ^ (n + 13)
    rw [e, Nat.add_mul_mod_self_left]
  have lowW : shortcutStep^[n + 17] (29935 + 36864 * (1 + 9 * z)) = 9 * (1 + 27 * a) - 1 :=
    ret.lower
  have upW : shortcutStep^[n + 17] (9 * (29935 + 36864 * (1 + 9 * z)) - 1) = 1 + 27 * a :=
    ret.upper_arm
  refine ⟨c1, by omega, lowW, upW, ?_⟩
  have pu3 : 3 ^ (n + 7) ≤ 3 ^ (n + 7) * u := Nat.le_mul_of_pos_right _ pu
  have gb := gap42b hn
  have e2 : 2 ^ (n + 34) = 32 * 2 ^ (n + 29) := by
    rw [show n + 34 = (n + 29) + 5 by omega, pow_add]; ring
  have big : 2 ^ (n + 29) ≤ 1 + 27 * a := by omega
  have := Nat.lt_size.mpr big
  omega

/-! ## Cofinality with the full horizon, for every `n ≥ 7` -/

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

set_option maxHeartbeats 1000000 in
/-- **Cofinality.** For every `n ≥ 7` and every bound `M` there is a member of the family with
`Y > M`, by the CRT odd-buffer construction of n-bdccd8abef. -/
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

#print axioms uniform
#print axioms cofinal
#print axioms meeting_clock
#print axioms outside_receipts

end CollatzConjecture.ElasticTowerRow275
