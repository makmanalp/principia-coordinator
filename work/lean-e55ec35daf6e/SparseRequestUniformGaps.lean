import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-!
# Uniform progression gaps for a finite union of live request rays

Part lean-e55ec35daf6e (task by @alfredrossi, from the part "Cover the sparse set S itself").
In `TriplingOneFamilySparseRequests`, let `rays` be `R > 0` request rays whose source strides are
positive with 2-adic valuation at most `C`, and let `A + D u` (`D > 0`) be any progression of
proposed parents. With `H = C + v₂(D)`, `M = 2^m`, `E = ∑_{b < i ≤ m} (m choose i)`,
`2·3^(H+b) ≤ 2^(H+m)` and `2 R E < M`, some `u < 2 R M` has
`sparse Nat.size rays (A + D u) = false` (`uniform_gap`); in fact at most `R (M + (2R−1) E)`
positions are live (`live_count_le`). The source witnesses may change from ray to ray; no
independence of rays, positivity of source bases or alignment of parent residues is assumed.

Proof. For one ray with parent stride `p`, the cofactors hit by the progression are
`t0 + (D/gcd(D,p)) v` with `v < 2 R M`, so the sources are `x0 + 2^h w v`, `w` odd, `h ≤ H`
(`ray_count_le`). The first `M` indices are free; on each later block of `M` consecutive `v`
every start is at least `2^(h+m)`, the first `h` shortcut steps are common
(`iterate_shift`), the next `m` parity bits run through distinct residues mod `2^m`
(`block_count_le`), and at most `E` residues have more than `b` odd steps (`count_le_choose`,
`high_count_le`). Every other start has at most `h + b` odd steps among its first `N = h + m`,
so `2^N T^N x + 2^N ≤ 3^k (x + 2^N)` (`iterate_bound`) gives `0 < T^N x < x`, which `drops`
sees within `Nat.size x ≥ N` steps (`drops_size`).

This is a barrier statement for progression transfers inside `S`; it does not prove `Q`.
-/

namespace CollatzConjecture.SparseRequestUniformGaps
open TriplingOneFamilySparseRequests

local notation "T" => CollatzConjecture.shortcutStep

theorem T_def (n : ℕ) : T n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

/-- Number of odd steps among the first `n` shortcut steps. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => (if Even x then 0 else 1) + oddCount n (T x)

theorem oddCount_le : ∀ n x, oddCount n x ≤ n
  | 0, _ => le_refl _
  | n+1, x => by
      have := oddCount_le n (T x)
      simp only [oddCount]; split <;> omega

theorem T_even {x : ℕ} (h : Even x) : 2 * T x = x := by
  rw [T_def, if_pos h]; obtain ⟨k, rfl⟩ := h; omega

theorem T_odd {x : ℕ} (h : ¬Even x) : 2 * T x = 3 * x + 1 := by
  rw [T_def, if_neg h]; rw [Nat.not_even_iff_odd] at h; obtain ⟨k, rfl⟩ := h; omega

theorem T_shift (x j : ℕ) :
    T (x + 2 * j) = T x + (if Even x then j else 3 * j) := by
  by_cases h : Even x
  · have h' : Even (x + 2 * j) := h.add (even_two_mul j)
    have e1 := T_even h; have e2 := T_even h'
    rw [if_pos h]; omega
  · have h' : ¬Even (x + 2 * j) := by
      intro h''; exact h ((Nat.even_add.mp h'').mpr (even_two_mul j))
    have e1 := T_odd h; have e2 := T_odd h'
    rw [if_neg h]; omega

theorem even_shift (x j : ℕ) : (Even (x + 2 * j) ↔ Even x) := by
  rw [Nat.even_add]; simp [even_two_mul]

/-- Affine shift of shortcut iterates along a full parity period. -/
theorem iterate_shift : ∀ n x k,
    T^[n] (x + 2^n * k) = T^[n] x + 3^(oddCount n x) * k ∧
      oddCount n (x + 2^n * k) = oddCount n x
  | 0, x, k => by simp [oddCount]
  | n+1, x, k => by
      have e : x + 2^(n+1) * k = x + 2 * (2^n * k) := by ring
      rw [e, Function.iterate_succ_apply, Function.iterate_succ_apply]
      simp only [oddCount, even_shift, T_shift]
      by_cases h : Even x
      · simp only [h, ↓reduceIte]
        obtain ⟨a, b⟩ := iterate_shift n (T x) k
        exact ⟨by rw [a]; simp, by rw [b]⟩
      · simp only [h, ↓reduceIte]
        have e2 : 3 * (2^n * k) = 2^n * (3 * k) := by ring
        rw [e2]
        obtain ⟨a, b⟩ := iterate_shift n (T x) (3 * k)
        refine ⟨by rw [a, pow_add]; ring, by rw [b]⟩

theorem oddCount_mod (n x : ℕ) : oddCount n x = oddCount n (x % 2^n) := by
  conv_lhs => rw [← Nat.mod_add_div x (2^n)]
  exact (iterate_shift n _ _).2

theorem oddCount_add : ∀ h m x, oddCount (h + m) x = oddCount h x + oddCount m (T^[h] x)
  | 0, m, x => by simp [oddCount]
  | h+1, m, x => by
      rw [show h + 1 + m = (h + m) + 1 by omega]
      simp only [oddCount, Function.iterate_succ_apply]
      rw [oddCount_add h m (T x)]; omega

/-- The basic size bound: `2^n T^n y + 2^n ≤ 3^(odd count) (y + 2^n)`. -/
theorem iterate_bound : ∀ n y, 2^n * T^[n] y + 2^n ≤ 3^(oddCount n y) * (y + 2^n)
  | 0, y => by simp [oddCount]
  | n+1, y => by
      have ih := iterate_bound n (T y)
      rw [Function.iterate_succ_apply]
      simp only [oddCount]
      by_cases h : Even y
      · rw [if_pos h]; have e := T_even h
        calc 2^(n+1) * T^[n] (T y) + 2^(n+1) = 2 * (2^n * T^[n] (T y) + 2^n) := by ring
          _ ≤ 2 * (3^(oddCount n (T y)) * (T y + 2^n)) := by omega
          _ = 3^(0 + oddCount n (T y)) * (y + 2^(n+1)) := by
              rw [show y + 2^(n+1) = 2 * (T y + 2^n) by rw [pow_succ]; omega]; ring
      · rw [if_neg h]; have e := T_odd h
        have p : 1 ≤ 2^(n+1) := Nat.one_le_two_pow
        calc 2^(n+1) * T^[n] (T y) + 2^(n+1) = 2 * (2^n * T^[n] (T y) + 2^n) := by ring
          _ ≤ 2 * (3^(oddCount n (T y)) * (T y + 2^n)) := by omega
          _ = 3^(oddCount n (T y)) * (3 * y + 1 + 2^(n+1)) := by
              rw [show 3 * y + 1 + 2^(n+1) = 2 * (T y + 2^n) by rw [pow_succ]; omega]; ring
          _ ≤ 3^(oddCount n (T y)) * (3 * (y + 2^(n+1))) := by
              apply Nat.mul_le_mul_left; omega
          _ = 3^(1 + oddCount n (T y)) * (y + 2^(n+1)) := by ring

theorem T_pos {x : ℕ} (h : 0 < x) : 0 < T x := by
  by_cases e : Even x
  · have := T_even e; obtain ⟨k, rfl⟩ := e; omega
  · have := T_odd e; omega

theorem iterate_pos : ∀ n {x : ℕ}, 0 < x → 0 < T^[n] x
  | 0, _, h => h
  | n+1, _, h => by rw [Function.iterate_succ_apply]; exact iterate_pos n (T_pos h)

theorem iterate_descends {n y : ℕ} (hy : 2^n ≤ y) (hk : 2 * 3^(oddCount n y) ≤ 2^n) :
    T^[n] y < y := by
  have b := iterate_bound n y
  have h1 : 3^(oddCount n y) * (y + 2^n) ≤ 3^(oddCount n y) * (2 * y) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : 3^(oddCount n y) * (2 * y) ≤ 2^n * y := by
    calc 3^(oddCount n y) * (2 * y) = (2 * 3^(oddCount n y)) * y := by ring
      _ ≤ 2^n * y := Nat.mul_le_mul_right _ hk
  have hp : 0 < 2^n := Nat.two_pow_pos n
  have : 2^n * T^[n] y < 2^n * y := by omega
  exact Nat.lt_of_mul_lt_mul_left this

theorem drops_of_iterate (n : ℕ) : ∀ j f x, j ≤ f → 0 < T^[j] x → T^[j] x < n →
    drops n f x = true
  | 0, f, x, _, h1, h2 => by
      cases f with
      | zero =>
          show decide (0 < x ∧ x < n) = true
          exact decide_eq_true ⟨h1, h2⟩
      | succ f =>
          show (decide (0 < x ∧ x < n) || drops n f (T x)) = true
          rw [Bool.or_eq_true]; exact Or.inl (decide_eq_true ⟨h1, h2⟩)
  | j+1, f, x, hj, h1, h2 => by
      obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      rw [Function.iterate_succ_apply] at h1 h2
      show (decide (0 < x ∧ x < n) || drops n f (T x)) = true
      rw [Bool.or_eq_true]
      exact Or.inr (drops_of_iterate n j f (T x) (by omega) h1 h2)

/-- A start at least `2^N` whose first `N` steps have few odd steps drops within its size fuel. -/
theorem drops_size {N x : ℕ} (hx : 2^N ≤ x) (hk : 2 * 3^(oddCount N x) ≤ 2^N) :
    drops x (Nat.size x) x = true := by
  have hs : N ≤ Nat.size x := by
    by_contra h
    have := (Nat.size_le).mp (show Nat.size x ≤ N by omega)
    omega
  exact drops_of_iterate x N _ x hs (iterate_pos N (lt_of_lt_of_le (Nat.two_pow_pos N) hx))
    (iterate_descends hx hk)

theorem sum_range_two_mul (f : ℕ → ℕ) : ∀ n,
    ∑ r ∈ Finset.range (2*n), f r = ∑ s ∈ Finset.range n, (f (2*s) + f (2*s+1))
  | 0 => by simp
  | n+1 => by
      rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, sum_range_two_mul f n]; ring

theorem coprime_two_pow_of_odd (m : ℕ) {a : ℕ} (ha : Odd a) : Nat.Coprime (2^m) a :=
  Nat.Coprime.pow_left m ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
    (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]))

/-- An odd-slope affine map is injective modulo `2^m` on `2^m` consecutive indices. -/
theorem block_count_le (m a c : ℕ) (ha : Odd a) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ y, P y ↔ P (y % 2^m)) :
    ((Finset.range (2^m)).filter (fun s => P (c + a*s))).card ≤
      ((Finset.range (2^m)).filter P).card := by
  apply Finset.card_le_card_of_injOn (fun s => (c + a*s) % 2^m)
  · intro s hs
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq,
      Finset.mem_coe] at hs ⊢
    exact ⟨Nat.mod_lt _ (Nat.two_pow_pos m), (hP _).mp hs.2⟩
  · intro s hs s' hs' e
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq,
      Finset.mem_coe] at hs hs'
    have e1 : c + a*s ≡ c + a*s' [MOD 2^m] := e
    have e2 : s ≡ s' [MOD 2^m] :=
      Nat.ModEq.cancel_left_of_coprime (coprime_two_pow_of_odd m ha) (Nat.ModEq.add_left_cancel' c e1)
    unfold Nat.ModEq at e2
    rwa [Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt hs'.1] at e2

theorem oddCount_double (m s : ℕ) : oddCount (m+1) (2*s) = oddCount m s := by
  have he : Even (2*s) := even_two_mul s
  have := T_even he
  simp only [oddCount, he, ↓reduceIte]
  rw [show T (2*s) = s by omega]; simp

theorem oddCount_double_succ (m s : ℕ) : oddCount (m+1) (2*s+1) = 1 + oddCount m (2 + 3*s) := by
  have he : ¬Even (2*s+1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one s
  have := T_odd he
  simp only [oddCount, he, ↓reduceIte]
  rw [show T (2*s+1) = 2 + 3*s by omega]

/-- At most `choose m i` residues mod `2^m` have exactly `i` odd steps among their first `m`. -/
theorem count_le_choose : ∀ m i,
    ((Finset.range (2^m)).filter (fun r => oddCount m r = i)).card ≤ m.choose i
  | 0, i => by rcases i with _ | i <;> simp [oddCount]
  | m+1, i => by
      rw [Finset.card_filter, show 2^(m+1) = 2 * 2^m by ring, sum_range_two_mul]
      simp only [oddCount_double, oddCount_double_succ]
      rw [Finset.sum_add_distrib, ← Finset.card_filter, ← Finset.card_filter]
      rcases i with _ | j
      · have e : (Finset.range (2^m)).filter (fun s => 1 + oddCount m (2 + 3*s) = 0) = ∅ := by
          apply Finset.filter_false_of_mem; intro s _; omega
        rw [e]; simpa using count_le_choose m 0
      · have h1 : ((Finset.range (2^m)).filter (fun s => 1 + oddCount m (2 + 3*s) = j + 1)).card
            ≤ m.choose j := by
          have e : (Finset.range (2^m)).filter (fun s => 1 + oddCount m (2 + 3*s) = j + 1) =
              (Finset.range (2^m)).filter (fun s => oddCount m (2 + 3*s) = j) := by
            apply Finset.filter_congr; intro s _; omega
          rw [e]
          exact le_trans (block_count_le m 3 2 (by decide) (fun r => oddCount m r = j)
            (fun y => by rw [← oddCount_mod])) (count_le_choose m j)
        have h0 := count_le_choose m (j+1)
        rw [Nat.choose_succ_succ']; omega

/-- Residues mod `2^m` with more than `b` odd steps among their first `m`. -/
theorem high_count_le (m b : ℕ) :
    ((Finset.range (2^m)).filter (fun r => b < oddCount m r)).card ≤
      ∑ i ∈ Finset.range (m+1) with b < i, m.choose i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := oddCount m)
    (t := (Finset.range (m+1)).filter (fun i => b < i))]
  · apply Finset.sum_le_sum; intro i _
    calc _ ≤ ((Finset.range (2^m)).filter (fun r => oddCount m r = i)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      _ ≤ _ := count_le_choose m i
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq,
      Finset.mem_coe] at hr ⊢
    exact ⟨by have := oddCount_le m r; omega, hr.2⟩

theorem pow_shift {h H b m : ℕ} (hh : h ≤ H) (hp : 2*3^(H+b) ≤ 2^(H+m)) :
    2*3^(h+b) ≤ 2^(h+m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hh
  have h1 : 2^d ≤ 3^d := Nat.pow_le_pow_left (by norm_num) d
  have : (2*3^(h+b)) * 2^d ≤ 2^(h+m) * 2^d := by
    calc (2*3^(h+b))*2^d ≤ (2*3^(h+b))*3^d := Nat.mul_le_mul_left _ h1
      _ = 2*3^(h+d+b) := by ring
      _ ≤ 2^(h+d+m) := hp
      _ = 2^(h+m)*2^d := by ring
  exact Nat.le_of_mul_le_mul_right this (Nat.two_pow_pos d)

/-- One block of `2^m` consecutive starts `x0 + 2^h w i` (w odd, all at least `2^(h+m)`):
at most `E` of them fail to drop within their size fuel. -/
theorem block_nondrop_le {h m b H w x0 : ℕ} (hw : Odd w) (hh : h ≤ H)
    (hpow : 2 * 3^(H+b) ≤ 2^(H+m)) (hx0 : 2^(h+m) ≤ x0) :
    ((Finset.range (2^m)).filter (fun i =>
        drops (x0 + 2^h*w*i) (Nat.size (x0 + 2^h*w*i)) (x0 + 2^h*w*i) = false)).card ≤
      ∑ i ∈ Finset.range (m+1) with b < i, m.choose i := by
  have hp : 2 * 3^(h+b) ≤ 2^(h+m) := pow_shift hh hpow
  have hq : Odd (3^(oddCount h x0) * w) := (Odd.pow (by decide)).mul hw
  calc _ ≤ ((Finset.range (2^m)).filter (fun i =>
          b < oddCount m (T^[h] x0 + 3^(oddCount h x0) * w * i))).card := by
        apply Finset.card_le_card
        intro i
        simp only [Finset.mem_filter, Finset.mem_range]
        rintro ⟨hi, hd⟩
        refine ⟨hi, ?_⟩
        by_contra hle
        rw [not_lt] at hle
        have sh := iterate_shift h x0 (w*i)
        have ex : x0 + 2^h*w*i = x0 + 2^h*(w*i) := by ring
        rw [ex] at hd
        have hk : oddCount (h+m) (x0 + 2^h*(w*i)) ≤ h + b := by
          rw [oddCount_add, sh.1, sh.2, show 3^(oddCount h x0) * (w*i) =
            3^(oddCount h x0) * w * i by ring]
          have := oddCount_le h x0; omega
        have hx : 2^(h+m) ≤ x0 + 2^h*(w*i) := le_trans hx0 (Nat.le_add_right _ _)
        have hd' := drops_size hx (le_trans (Nat.mul_le_mul_left 2
          (Nat.pow_le_pow_right (by norm_num) hk)) hp)
        rw [hd'] at hd; exact absurd hd (by decide)
    _ ≤ ((Finset.range (2^m)).filter (fun r => b < oddCount m r)).card :=
        block_count_le m _ _ hq (fun r => b < oddCount m r) (fun y => by rw [← oddCount_mod])
    _ ≤ _ := high_count_le m b

/-- A progression of starts `x0 + 2^h w v`, `v < 2^m + n 2^m`: the first block is free, each later
block of `2^m` has at most `E` survivors. -/
theorem progression_nondrop_le {h m b H w x0 : ℕ} (hw : Odd w) (hh : h ≤ H)
    (hpow : 2 * 3^(H+b) ≤ 2^(H+m)) : ∀ n,
    ((Finset.range (2^m + n * 2^m)).filter (fun v =>
        drops (x0 + 2^h*w*v) (Nat.size (x0 + 2^h*w*v)) (x0 + 2^h*w*v) = false)).card ≤
      2^m + n * ∑ i ∈ Finset.range (m+1) with b < i, m.choose i
  | 0 => by
      simp only [zero_mul, add_zero]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
  | n+1 => by
      have ih := progression_nondrop_le hw hh hpow (x0 := x0) n
      set N0 := 2^m + n * 2^m with hN0
      rw [show 2^m + (n+1) * 2^m = N0 + 2^m by rw [hN0]; ring, Finset.card_filter,
        Finset.sum_range_add, ← Finset.card_filter]
      have hw1 : 1 ≤ w := hw.pos
      have hx1 : 2^(h+m) ≤ x0 + 2^h*w*N0 := by
        have : 2^(h+m) ≤ 2^h*w*N0 := by
          calc 2^(h+m) = 2^h * 1 * 2^m := by ring
            _ ≤ 2^h * w * N0 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hw1) (by omega)
        omega
      have key : (∑ i ∈ Finset.range (2^m), if drops (x0 + 2^h*w*(N0+i))
            (Nat.size (x0 + 2^h*w*(N0+i))) (x0 + 2^h*w*(N0+i)) = false then 1 else 0) =
          ((Finset.range (2^m)).filter (fun i => drops ((x0 + 2^h*w*N0) + 2^h*w*i)
            (Nat.size ((x0 + 2^h*w*N0) + 2^h*w*i)) ((x0 + 2^h*w*N0) + 2^h*w*i) = false)).card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro i _
        rw [show x0 + 2^h*w*(N0+i) = (x0 + 2^h*w*N0) + 2^h*w*i by ring]
      rw [key]
      have hb := block_nondrop_le (b := b) hw hh hpow hx1
      rw [add_mul, one_mul]; omega

theorem live_of_liveRay {r : RequestRay} {c : ℕ} (h : liveRay Nat.size r c = true) :
    ∃ t, 0 < r.parentStride ∧ parent r t = c ∧
      drops (source r t) (Nat.size (source r t)) (source r t) = false := by
  have hs : sparse Nat.size [r] c = true := List.any_eq_true.mpr ⟨r, List.mem_singleton_self r, h⟩
  obtain ⟨r', mem, t, p, e, _, d⟩ := sparse_iff.mp hs
  rw [List.mem_singleton] at mem
  subst mem
  exact ⟨t, p, e, d⟩

/-- One request ray: at most `2^m + (2R-1) E` of the parents `A + D u`, `u < 2R 2^m`, are live. -/
theorem ray_count_le (r : RequestRay) {A D m b C R : ℕ} (hD : 0 < D) (hR : 0 < R)
    (hs : 0 < r.sourceStride) (hC : r.sourceStride.factorization 2 ≤ C)
    (hpow : 2 * 3^(C + D.factorization 2 + b) ≤ 2^(C + D.factorization 2 + m)) :
    ((Finset.range (2*R*2^m)).filter (fun u => liveRay Nat.size r (A + D*u) = true)).card ≤
      2^m + (2*R-1) * ∑ i ∈ Finset.range (m+1) with b < i, m.choose i := by
  set G := (Finset.range (2*R*2^m)).filter (fun u => liveRay Nat.size r (A + D*u) = true)
  by_cases hne : G.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hu0 := Finset.min'_mem G hne
  set u0 := G.min' hne
  obtain ⟨t0, hp, e0, _⟩ := live_of_liveRay (Finset.mem_filter.mp hu0).2
  set p := r.parentStride
  set g := Nat.gcd D p
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hD
  set D' := D / g
  set p' := p / g
  have hDg : D = g * D' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left D p)).symm
  have hpg : p = g * p' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right D p)).symm
  have hcop : Nat.Coprime D' p' := Nat.coprime_div_gcd_div_gcd hg
  have hD'0 : 0 < D' := Nat.div_pos (Nat.gcd_le_left _ hD) hg
  have hp'0 : 0 < p' := Nat.div_pos (Nat.gcd_le_right _ hp) hg
  set S := r.sourceStride * D'
  have hS0 : S ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  set x0 := source r t0
  set L := 2*R*2^m
  have sub : G ⊆ ((Finset.range L).filter (fun v =>
      drops (x0 + S*v) (Nat.size (x0 + S*v)) (x0 + S*v) = false)).image (fun v => u0 + p'*v) := by
    intro u hu
    have hle : u0 ≤ u := Finset.min'_le G u hu
    obtain ⟨huL, hlive⟩ := Finset.mem_filter.mp hu
    rw [Finset.mem_range] at huL
    obtain ⟨t, _, e, hd⟩ := live_of_liveRay hlive
    obtain ⟨du, rfl⟩ := Nat.exists_eq_add_of_le hle
    unfold parent at e e0
    change r.parentBase + p * t = _ at e
    change r.parentBase + p * t0 = _ at e0
    have ht : t0 ≤ t := by
      by_contra hlt
      rw [not_le] at hlt
      have : p * t < p * t0 := Nat.mul_lt_mul_of_pos_left hlt hp
      have : D * (u0 + du) = D * u0 + D * du := by ring
      omega
    obtain ⟨dt, rfl⟩ := Nat.exists_eq_add_of_le ht
    have e1 : p * dt = D * du := by
      have : p * (t0 + dt) = p * t0 + p * dt := by ring
      have : D * (u0 + du) = D * u0 + D * du := by ring
      omega
    have e2 : p' * dt = D' * du := by
      rw [hpg, hDg, mul_assoc, mul_assoc] at e1
      exact Nat.eq_of_mul_eq_mul_left hg e1
    have hdv : D' ∣ dt := hcop.dvd_of_dvd_mul_left ⟨du, e2⟩
    obtain ⟨v, rfl⟩ := hdv
    have e3 : du = p' * v := by
      have : D' * (p' * v) = D' * du := by rw [← e2]; ring
      exact (Nat.eq_of_mul_eq_mul_left hD'0 this).symm
    rw [Finset.mem_image]
    refine ⟨v, ?_, by rw [e3]⟩
    rw [Finset.mem_filter, Finset.mem_range]
    have hv : v ≤ p' * v := Nat.le_mul_of_pos_left v hp'0
    have hsrc : x0 + S * v = source r (t0 + D' * v) := by
      show source r t0 + S * v = _
      unfold source; ring
    have hvL : v < L := by
      have : u0 + du < L := huL
      omega
    refine ⟨hvL, ?_⟩
    rw [hsrc]; exact hd
  obtain ⟨h, w, hw, hSw⟩ := Nat.exists_eq_two_pow_mul_odd hS0
  have hh : h ≤ C + D.factorization 2 := by
    have h1 : h ≤ S.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hS0).mp ⟨w, hSw⟩
    have h2 : S.factorization 2 = r.sourceStride.factorization 2 + D'.factorization 2 := by
      show (r.sourceStride * D').factorization 2 = _
      rw [Nat.factorization_mul (by omega) (by omega)]; rfl
    have h3 : D'.factorization 2 ≤ D.factorization 2 :=
      (Nat.factorization_le_iff_dvd (Nat.pos_iff_ne_zero.mp hD'0) (Nat.pos_iff_ne_zero.mp hD)).mpr
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left D p)) 2
    omega
  have hL : L = 2^m + (2*R-1) * 2^m := by
    show 2*R*2^m = _
    obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    rw [show 2 * (R'+1) - 1 = 2*R' + 1 by omega]; ring
  have hcount := progression_nondrop_le (b := b) (x0 := x0) hw hh hpow (2*R-1)
  rw [← hL] at hcount
  calc G.card ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_image_le
    _ ≤ _ := by
        rw [hSw] at *
        exact hcount

/-- **Stronger count.** Under the part's hypotheses, at most `R * (M + (2R-1) E)` of the
positions `u < 2 R M` give a live sparse parent `A + D u`. -/
theorem live_count_le (rays : List RequestRay) {R C A D m b H M E : ℕ}
    (hR : rays.length = R) (hR0 : 0 < R)
    (hstride : ∀ r ∈ rays, 0 < r.sourceStride ∧ r.sourceStride.factorization 2 ≤ C)
    (hD : 0 < D) (hH : H = C + D.factorization 2) (hM : M = 2^m)
    (hE : E = ∑ i ∈ Finset.range (m+1) with b < i, m.choose i)
    (hpow : 2 * 3^(H+b) ≤ 2^(H+m)) :
    ((Finset.range (2*R*M)).filter (fun u => sparse Nat.size rays (A + D*u) = true)).card ≤
      R * (M + (2*R-1) * E) := by
  subst hH hM hE
  have sub : (Finset.range (2*R*2^m)).filter (fun u => sparse Nat.size rays (A + D*u) = true) ⊆
      rays.toFinset.biUnion (fun r =>
        (Finset.range (2*R*2^m)).filter (fun u => liveRay Nat.size r (A + D*u) = true)) := by
    intro u hu
    obtain ⟨hu, hs⟩ := Finset.mem_filter.mp hu
    obtain ⟨r, mem, hr⟩ := List.any_eq_true.mp hs
    exact Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr mem, Finset.mem_filter.mpr ⟨hu, hr⟩⟩
  calc _ ≤ _ := Finset.card_le_card sub
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ rays.toFinset.card • (2^m + (2*R-1) * ∑ i ∈ Finset.range (m+1) with b < i, m.choose i) := by
        apply Finset.sum_le_card_nsmul
        intro r hr
        obtain ⟨hs, hC⟩ := hstride r (List.mem_toFinset.mp hr)
        exact ray_count_le r hD hR0 hs hC hpow
    _ ≤ _ := by
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (hR ▸ List.toFinset_card_le rays)

/-- **Uniform progression gaps** (part lean-e55ec35daf6e). For a finite list of `R > 0` request
rays with positive source strides of 2-adic valuation at most `C`, every progression `A + D u`
(`D > 0`) contains a non-live parent among its first `2 R M` terms, when `H = C + v₂(D)`,
`M = 2^m`, `E = ∑_{b < i ≤ m} (m choose i)`, `2·3^(H+b) ≤ 2^(H+m)` and `2 R E < M`. -/
theorem uniform_gap (rays : List RequestRay) {R C A D m b H M E : ℕ}
    (hR : rays.length = R) (hR0 : 0 < R)
    (hstride : ∀ r ∈ rays, 0 < r.sourceStride ∧ r.sourceStride.factorization 2 ≤ C)
    (hD : 0 < D) (hH : H = C + D.factorization 2) (hM : M = 2^m)
    (hE : E = ∑ i ∈ Finset.range (m+1) with b < i, m.choose i)
    (hpow : 2 * 3^(H+b) ≤ 2^(H+m)) (hRE : 2 * R * E < M) :
    ∃ u < 2*R*M, sparse Nat.size rays (A + D*u) = false := by
  have hc := live_count_le rays hR hR0 hstride hD hH hM hE hpow (A := A)
  by_contra hno
  push_neg at hno
  have hall : (Finset.range (2*R*M)).filter (fun u => sparse Nat.size rays (A + D*u) = true) =
      Finset.range (2*R*M) := by
    apply Finset.filter_true_of_mem
    intro u hu
    have := hno u (Finset.mem_range.mp hu)
    cases h : sparse Nat.size rays (A + D*u)
    · exact absurd h this
    · rfl
  rw [hall, Finset.card_range] at hc
  have h1 : (2*R-1) * E < M := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hRE
  have h2 : R * (M + (2*R-1) * E) < R * (M + M) := Nat.mul_lt_mul_of_pos_left (by omega) hR0
  have h3 : R * (M + M) = 2*R*M := by ring
  omega

end CollatzConjecture.SparseRequestUniformGaps
