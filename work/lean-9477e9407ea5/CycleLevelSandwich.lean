import Collatz.Community.Ledger.CycleProfileComplexity
import Collatz.Ledger.MixedResiduesMore

/-!
# Cycle level sandwich and low-position count for integral cycle words

Part lean-9477e9407ea5; source: n-d0ae4bd635 (Pandoro356), Lemmas 1–2 and Theorem 2.
Item (b) follows the corrected wording in the part thread (msg ed9bf9229f9d49778775dec68f3239bb).

Setting: the shortcut map `T = shortcutStep` (`x/2` or `(3x+1)/2`), a start `m` with
`T^[S] m = m`, `0 < S`, the orbit `x t = T^[t] m`, the parity word
`v = [x 0 % 2, …, x (S-1) % 2]`, and `k_t = oddBefore m t`, the number of odd steps before `t`.

* (a) `3^{k_t} m ≤ 2^t x_t` and `3^{K-k_t} x_t ≤ 2^{S-t} m` (`level_sandwich_lower/upper`);
  neither needs minimality of `m`.
* (b) equal length-`L` parity factors at two positions force `2^L ∣ x_t - x_t'`
  (`parity_factor_dvd`); for distinct positions `t ≠ t'` below the least period `S` of the
  cycle, also `2^L < max x_t x_t'` (`repeat_bound`). The least-period hypothesis is needed for the
  strict size bound: on a non-primitive loop two positions can carry equal values.
* (c) `#{t < S : x_t < 2^L} ≤ blockComplexity v L` (`low_position_count_le_blockComplexity`),
  with `blockComplexity` from `CycleProfileComplexity.lean` (@ChristianKudeba).
-/

namespace CollatzConjecture.CycleLevelSandwich

open CycleBlockArithmetic BinaryAlphabet BinaryRounded

/-- The number of odd steps among the first `t` shortcut steps from `n`. -/
def oddBefore (n t : ℕ) : ℕ := ∑ i ∈ Finset.range t, shortcutStep^[i] n % 2

/-- The parity word of length `S` of the orbit of `m`. -/
def parityWord (m S : ℕ) : List ℕ := (List.range S).map (fun t => shortcutStep^[t] m % 2)

theorem parityWord_length (m S : ℕ) : (parityWord m S).length = S := by
  simp [parityWord]

theorem step_lower (n : ℕ) : 3 ^ (n % 2) * n ≤ 2 * shortcutStep n := by
  unfold shortcutStep
  rcases Nat.even_or_odd n with h | h
  · have h0 : n % 2 = 0 := Nat.even_iff.mp h
    rw [if_pos h, h0]
    omega
  · have h1 : n % 2 = 1 := Nat.odd_iff.mp h
    rw [if_neg (Nat.not_even_iff_odd.mpr h), h1]
    omega

theorem oddBefore_add (n t j : ℕ) :
    oddBefore n (t + j) = oddBefore n t + oddBefore (shortcutStep^[t] n) j := by
  unfold oddBefore
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_comm t i, Function.iterate_add_apply]

/-- Growth lower bound along any orbit: `3^{k_j} n ≤ 2^j T^j(n)`. -/
theorem growth_lower (j : ℕ) : ∀ n : ℕ,
    3 ^ oddBefore n j * n ≤ 2 ^ j * shortcutStep^[j] n := by
  induction j with
  | zero => intro n; simp [oddBefore]
  | succ j ih =>
      intro n
      have hadd := oddBefore_add n 1 j
      rw [add_comm 1 j] at hadd
      rw [hadd]
      have h1 : oddBefore n 1 = n % 2 := by simp [oddBefore]
      rw [h1, Function.iterate_succ_apply]
      have hs := step_lower n
      have hi := ih (shortcutStep n)
      calc 3 ^ (n % 2 + oddBefore (shortcutStep^[1] n) j) * n
          = 3 ^ oddBefore (shortcutStep n) j * (3 ^ (n % 2) * n) := by
            simp only [Function.iterate_one]; ring
        _ ≤ 3 ^ oddBefore (shortcutStep n) j * (2 * shortcutStep n) :=
            Nat.mul_le_mul_left _ hs
        _ = 2 * (3 ^ oddBefore (shortcutStep n) j * shortcutStep n) := by ring
        _ ≤ 2 * (2 ^ j * shortcutStep^[j] (shortcutStep n)) := Nat.mul_le_mul_left _ hi
        _ = 2 ^ (j + 1) * shortcutStep^[j] (shortcutStep n) := by ring

/-- **(a), lower half.** `3^{k_t} m ≤ 2^t x_t`. -/
theorem level_sandwich_lower (m t : ℕ) :
    3 ^ oddBefore m t * m ≤ 2 ^ t * shortcutStep^[t] m :=
  growth_lower t m

/-- **(a), upper half.** On a cycle `T^[S] m = m`, for `t ≤ S`, with `K = k_S`:
`3^{K - k_t} x_t ≤ 2^{S-t} m`. -/
theorem level_sandwich_upper {m S : ℕ} (hcyc : shortcutStep^[S] m = m) {t : ℕ} (ht : t ≤ S) :
    3 ^ (oddBefore m S - oddBefore m t) * shortcutStep^[t] m ≤ 2 ^ (S - t) * m := by
  have hS : S = t + (S - t) := by omega
  have hadd := oddBefore_add m t (S - t)
  rw [← hS] at hadd
  have hk : oddBefore m S - oddBefore m t = oddBefore (shortcutStep^[t] m) (S - t) := by
    omega
  rw [hk]
  have h := growth_lower (S - t) (shortcutStep^[t] m)
  have he : shortcutStep^[S - t] (shortcutStep^[t] m) = m := by
    rw [← Function.iterate_add_apply, show S - t + t = S by omega, hcyc]
  rwa [he] at h

/-- **(a)** both halves together, for `t < S`. -/
theorem level_sandwich {m S : ℕ} (hcyc : shortcutStep^[S] m = m) {t : ℕ} (ht : t < S) :
    3 ^ oddBefore m t * m ≤ 2 ^ t * shortcutStep^[t] m ∧
      3 ^ (oddBefore m S - oddBefore m t) * shortcutStep^[t] m ≤ 2 ^ (S - t) * m :=
  ⟨level_sandwich_lower m t, level_sandwich_upper hcyc ht.le⟩

/-- One step: equal parities give `2 (T x - T y) = c (x - y)` with `c ∈ {1, 3}`. -/
theorem step_dvd {L x y : ℕ} (hp : x % 2 = y % 2)
    (h : (2 : ℤ) ^ L ∣ (shortcutStep x : ℤ) - (shortcutStep y : ℤ)) :
    (2 : ℤ) ^ (L + 1) ∣ (x : ℤ) - (y : ℤ) := by
  unfold shortcutStep at h
  rcases Nat.even_or_odd x with hx | hx
  · have hy : Even y := by
      rw [Nat.even_iff] at hx ⊢; omega
    rw [if_pos hx, if_pos hy] at h
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    have e1 : x / 2 = a := by omega
    have e2 : y / 2 = b := by omega
    rw [e1, e2] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c, ?_⟩
    rw [pow_succ]
    have : (x : ℤ) - y = 2 * ((a : ℤ) - b) := by push_cast [ha, hb]; ring
    rw [this, hc]; ring
  · have hy : Odd y := by
      rw [Nat.odd_iff] at hx ⊢; omega
    rw [if_neg (Nat.not_even_iff_odd.mpr hx), if_neg (Nat.not_even_iff_odd.mpr hy)] at h
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    have e1 : (3 * x + 1) / 2 = 3 * a + 2 := by omega
    have e2 : (3 * y + 1) / 2 = 3 * b + 2 := by omega
    rw [e1, e2] at h
    have hd : (2 : ℤ) ^ L ∣ 3 * ((a : ℤ) - b) := by
      have : ((3 * a + 2 : ℕ) : ℤ) - ((3 * b + 2 : ℕ) : ℤ) = 3 * ((a : ℤ) - b) := by
        push_cast; ring
      rwa [this] at h
    have hcop : IsCoprime ((2 : ℤ) ^ L) 3 := by
      apply IsCoprime.pow_left
      rw [Int.isCoprime_iff_gcd_eq_one]; rfl
    have hd' : (2 : ℤ) ^ L ∣ (a : ℤ) - b := hcop.dvd_of_dvd_mul_left hd
    obtain ⟨c, hc⟩ := hd'
    refine ⟨c, ?_⟩
    rw [pow_succ]
    have : (x : ℤ) - y = 2 * ((a : ℤ) - b) := by push_cast [ha, hb]; ring
    rw [this, hc]; ring

/-- **(b), divisibility.** Equal length-`L` parity factors force `2^L ∣ x - y`. -/
theorem parity_factor_dvd (L : ℕ) : ∀ x y : ℕ,
    (∀ i < L, shortcutStep^[i] x % 2 = shortcutStep^[i] y % 2) →
      (2 : ℤ) ^ L ∣ (x : ℤ) - (y : ℤ) := by
  induction L with
  | zero => intro x y _; simp
  | succ L ih =>
      intro x y h
      refine step_dvd (x := x) (y := y) (by simpa using h 0 (by omega)) ?_
      apply ih
      intro i hi
      have := h (i + 1) (by omega)
      simpa only [Function.iterate_succ_apply] using this

theorem iterate_pos {n : ℕ} (hn : 0 < n) (t : ℕ) : 0 < shortcutStep^[t] n := by
  induction t generalizing n with
  | zero => simpa using hn
  | succ t ih =>
      rw [Function.iterate_succ_apply]
      apply ih
      unfold shortcutStep
      split_ifs with h
      · obtain ⟨a, ha⟩ := h; omega
      · omega

/-- On a cycle of least period `S`, distinct positions below `S` carry distinct values. -/
theorem iterate_ne_of_primitive {m S : ℕ} (hcyc : shortcutStep^[S] m = m)
    (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m)
    {t t' : ℕ} (ht : t < S) (ht' : t' < S) (hne : t ≠ t') :
    shortcutStep^[t] m ≠ shortcutStep^[t'] m := by
  wlog hlt : t < t' generalizing t t'
  · exact fun h => this ht' ht (Ne.symm hne) (by omega) h.symm
  intro he
  apply hprim (t' - t) (by omega) (by omega)
  have h1 : shortcutStep^[t' - t] (shortcutStep^[t] m) = shortcutStep^[t] m := by
    rw [← Function.iterate_add_apply, show t' - t + t = t' by omega, he]
  calc shortcutStep^[t' - t] m
      = shortcutStep^[t' - t] (shortcutStep^[S] m) := by rw [hcyc]
    _ = shortcutStep^[S - t] (shortcutStep^[t'] m) := by
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
        congr 1
        omega
    _ = shortcutStep^[S - t] (shortcutStep^[t] m) := by rw [he]
    _ = m := by
        rw [← Function.iterate_add_apply, show S - t + t = S by omega, hcyc]

/-- **(b)** as in the corrected statement (msg ed9bf922): on a positive integral cycle of least
period `S` (the hypothesis `0 < m` is not needed: `m = 0` has least period `1`), two distinct positions `t ≠ t'` below `S` with equal length-`L` parity factors satisfy
`2^L ∣ x_t - x_t'` and `2^L < max x_t x_t'`. -/
theorem repeat_bound {m S : ℕ} (hcyc : shortcutStep^[S] m = m)
    (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m)
    {t t' L : ℕ} (ht : t < S) (ht' : t' < S) (hne : t ≠ t')
    (hfac : ∀ i < L, shortcutStep^[t + i] m % 2 = shortcutStep^[t' + i] m % 2) :
    (2 : ℤ) ^ L ∣ (shortcutStep^[t] m : ℤ) - (shortcutStep^[t'] m : ℤ) ∧
      2 ^ L < max (shortcutStep^[t] m) (shortcutStep^[t'] m) := by
  have hd : (2 : ℤ) ^ L ∣ (shortcutStep^[t] m : ℤ) - (shortcutStep^[t'] m : ℤ) := by
    apply parity_factor_dvd L
    intro i hi
    have := hfac i hi
    rwa [add_comm t i, add_comm t' i, Function.iterate_add_apply,
      Function.iterate_add_apply] at this
  refine ⟨hd, ?_⟩
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      apply hprim 1 (by omega) (by omega)
      subst h0
      rfl
    · exact h0
  set x := shortcutStep^[t] m with hx
  set y := shortcutStep^[t'] m with hy
  have hxy : x ≠ y := iterate_ne_of_primitive hcyc hprim ht ht' hne
  have hxpos : 0 < x := iterate_pos hm t
  have hypos : 0 < y := iterate_pos hm t'
  have hd' : (2 : ℤ) ^ L ∣ (y : ℤ) - (x : ℤ) := by
    have := hd.neg_right; simpa using this
  -- `2^L ≤ |x - y| < max x y`
  rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
  · have hpos : (0 : ℤ) < (y : ℤ) - (x : ℤ) := by omega
    have h1 := Int.le_of_dvd hpos hd'
    have h2 : ((2 ^ L : ℕ) : ℤ) < (y : ℤ) := by push_cast; omega
    have h3 : 2 ^ L < y := by exact_mod_cast h2
    exact lt_of_lt_of_le h3 (le_max_right x y)
  · have hpos : (0 : ℤ) < (x : ℤ) - (y : ℤ) := by omega
    have h1 := Int.le_of_dvd hpos hd
    have h2 : ((2 ^ L : ℕ) : ℤ) < (x : ℤ) := by push_cast; omega
    have h3 : 2 ^ L < x := by exact_mod_cast h2
    exact lt_of_lt_of_le h3 (le_max_left x y)

/-- Periodicity of the orbit on a cycle. -/
theorem iterate_add_period {m S : ℕ} (hcyc : shortcutStep^[S] m = m) (t : ℕ) :
    shortcutStep^[t + S] m = shortcutStep^[t] m := by
  rw [Function.iterate_add_apply, hcyc]

theorem iterate_mod_period {m S : ℕ} (hcyc : shortcutStep^[S] m = m) (t : ℕ) :
    shortcutStep^[t % S] m = shortcutStep^[t] m := by
  conv_rhs => rw [← Nat.mod_add_div t S]
  induction t / S with
  | zero => simp
  | succ q ih =>
      rw [show t % S + S * (q + 1) = (t % S + S * q) + S by ring, iterate_add_period hcyc, ih]

theorem finRotate_val_eq : ∀ (n : ℕ) (u : Fin n), (finRotate n u).val = (u.val + 1) % n
  | 0, u => u.elim0
  | n + 1, u => by
      rw [coe_finRotate]
      split_ifs with h
      · subst h; simp
      · have := Fin.val_lt_last h
        rw [Nat.mod_eq_of_lt (by omega)]

/-- The cyclic blocks of the parity word are the orbit's parity factors. -/
theorem block_parityWord {m S : ℕ} (hcyc : shortcutStep^[S] m = m) (L : ℕ) :
    ∀ t : Fin (parityWord m S).length,
      block (parityWord m S) L t = List.ofFn (fun i : Fin L => shortcutStep^[t.val + i.val] m % 2) := by
  induction L with
  | zero => intro t; simp [block, profileWord]
  | succ L ih =>
      intro t
      have hSpos : 0 < (parityWord m S).length := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
      have hlen := parityWord_length m S
      change phaseExponent (parityWord m S) t ::
          block (parityWord m S) L (finRotate (parityWord m S).length t) = _
      rw [ih, List.ofFn_succ]
      have htS : t.val < S := by have := t.isLt; omega
      congr 1
      · unfold phaseExponent
        have hne : (parityWord m S).rotate t.val ≠ [] := by
          intro hz
          have hh := congrArg List.length hz
          simp only [List.length_rotate, List.length_nil] at hh
          omega
        rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_rotate (by omega)]
        simp [parityWord, Nat.mod_eq_of_lt htS, htS]
      · apply congrArg List.ofFn
        funext i
        have hrot : (finRotate (parityWord m S).length t).val = (t.val + 1) % S := by
          rw [finRotate_val_eq]; exact congrArg _ hlen
        rw [hrot, Fin.val_succ]
        have h1 := iterate_mod_period hcyc ((t.val + 1) % S + i.val)
        have h2 := iterate_mod_period hcyc (t.val + (i.val + 1))
        rw [← h1, ← h2]
        congr 2
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1
        ring

/-- **(c)** On an integral cycle of least period `S`, the positions `t < S` with
`x_t < 2^L` carry pairwise distinct length-`L` parity factors, so their number is at most the
cyclic length-`L` block complexity of the parity word. -/
theorem low_position_count_le_blockComplexity {m S : ℕ}
    (hcyc : shortcutStep^[S] m = m) (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m)
    (L : ℕ) :
    ((Finset.range S).filter (fun t => shortcutStep^[t] m < 2 ^ L)).card ≤
      blockComplexity (parityWord m S) L := by
  have hlen := parityWord_length m S
  set A := (Finset.range S).filter (fun t => shortcutStep^[t] m < 2 ^ L) with hA
  let f : ℕ → List ℕ := fun t => List.ofFn (fun i : Fin L => shortcutStep^[t + i.val] m % 2)
  have hinj : Set.InjOn f A := by
    intro t ht t' ht' he
    simp only [hA, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ht ht'
    by_contra hne
    have hfac : ∀ i < L, shortcutStep^[t + i] m % 2 = shortcutStep^[t' + i] m % 2 := by
      intro i hi
      have := congrArg (fun l => l.getD i 0) he
      simpa [f, hi] using this
    have hb := (repeat_bound hcyc hprim ht.1 ht'.1 hne hfac).2
    have : max (shortcutStep^[t] m) (shortcutStep^[t'] m) < 2 ^ L := max_lt ht.2 ht'.2
    omega
  have hsub : A.image f ⊆ Finset.univ.image (block (parityWord m S) L) := by
    intro l hl
    simp only [Finset.mem_image] at hl ⊢
    obtain ⟨t, ht, rfl⟩ := hl
    simp only [hA, Finset.mem_filter, Finset.mem_range] at ht
    refine ⟨⟨t, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [block_parityWord hcyc]
  calc A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ.image (block (parityWord m S) L)).card := Finset.card_le_card hsub
    _ = blockComplexity (parityWord m S) L := rfl

end CollatzConjecture.CycleLevelSandwich
