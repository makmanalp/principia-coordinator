import Mathlib

/-!
# F1 implies adjacent tower comparisons at every grade ≥ 30

Conditional link (no axiom; F1 is a hypothesis). Let `Tm` be the shortcut Collatz map on `ℕ`,
`P` a predicate invariant under `Tm` on positive integers, and assume
F1: `P b ↔ P (2b+1)` for every `b ≡ 897 (mod 1458)`. Then
`P (3^g M - 1) ↔ P (3^(g+1) M - 1)` for all `g ≥ 30`, `M ≥ 1`.

Mathematics: @mali's worker Lummox3 (n-c452479599, n-290b774970): two tower jumps through the
negative wall points `u = -186169216` (grade +4) and `u = -392081827` (grade -3), replayed by the
shadowing identity `T^n (2^n K + a) = 3^(odd steps) K + T^n a` and `T^j (2^j c - 1) = 3^j c - 1`.
-/

namespace F1TowerAdjacent

/-- The shortcut Collatz map. -/
def Tm (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd iterates among the first `k` iterates of `a` under `Tm`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, a => (if a % 2 = 1 then 1 else 0) + oddCount k (Tm a)

theorem Tm_even {n : ℕ} (h : n % 2 = 0) : Tm n = n / 2 := by
  unfold Tm; rw [if_pos h]

theorem Tm_odd {n : ℕ} (h : n % 2 = 1) : Tm n = (3 * n + 1) / 2 := by
  unfold Tm; rw [if_neg (by omega)]

theorem Tm_pos {n : ℕ} (h : 0 < n) : 0 < Tm n := by
  unfold Tm; split_ifs <;> omega

theorem iter_pos (k : ℕ) : ∀ n : ℕ, 0 < n → 0 < Tm^[k] n := by
  induction k with
  | zero => intro n hn; exact hn
  | succ k ih => intro n hn; rw [Function.iterate_succ_apply]; exact ih _ (Tm_pos hn)

theorem Tm_step (n K a : ℕ) :
    Tm (2 ^ (n + 1) * K + a) = 2 ^ n * ((if a % 2 = 1 then 3 else 1) * K) + Tm a := by
  have h2 : 2 ^ (n + 1) * K = 2 * (2 ^ n * K) := by ring
  rw [h2]
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ n * K := ⟨_, rfl⟩
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha
  · rw [if_neg (by omega), one_mul, ← hB, Tm_even ha, Tm_even (n := 2 * B + a) (by omega)]
    omega
  · rw [if_pos ha, ← hB, Tm_odd ha, Tm_odd (n := 2 * B + a) (by omega)]
    have : 2 ^ n * (3 * K) = 3 * B := by rw [hB]; ring
    rw [this]; omega

/-- Shadowing: along the parity word of `a`, adding `2^n K` adds `3^(odd steps) K`. -/
theorem shadow (n : ℕ) : ∀ a K : ℕ,
    Tm^[n] (2 ^ n * K + a) = 3 ^ (oddCount n a) * K + Tm^[n] a := by
  induction n with
  | zero => intro a K; simp [oddCount]
  | succ n ih =>
    intro a K
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Tm_step, ih]
    congr 1
    simp only [oddCount]
    split_ifs <;> ring

/-- Tower descent: `T^j (2^j c - 1) = 3^j c - 1` (stated without subtraction). -/
theorem tower (j : ℕ) : ∀ c y : ℕ, 1 ≤ c → y + 1 = 2 ^ j * c → Tm^[j] y + 1 = 3 ^ j * c := by
  induction j with
  | zero => intro c y _ h; simpa using h
  | succ j ih =>
    intro c y hc h
    rw [Function.iterate_succ_apply]
    obtain ⟨D, hD⟩ : ∃ D, D = 2 ^ j * c := ⟨_, rfl⟩
    have h' : y + 1 = 2 * D := by rw [h, hD]; ring
    have hy : y % 2 = 1 := by omega
    have hT : Tm y + 1 = 2 ^ j * (3 * c) := by
      rw [Tm_odd hy]
      have : 2 ^ j * (3 * c) = 3 * D := by rw [hD]; ring
      rw [this]; omega
    rw [ih (3 * c) (Tm y) (by omega) hT]
    ring

theorem one_le_pow_mul (b k M : ℕ) (hb : 0 < b) (hM : 1 ≤ M) : 1 ≤ b ^ k * M :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp (pow_pos hb k))
    (by omega))

theorem mod1458 (y : ℕ) : (1458 * y + 897) % 1458 = 897 := by omega

section
variable (P : ℕ → Prop)

theorem pc {x y : ℕ} (h : x = y) : P x ↔ P y := h ▸ Iff.rfl

theorem iterP (hP : ∀ n, 0 < n → (P n ↔ P (Tm n))) (k : ℕ) :
    ∀ n, 0 < n → (P n ↔ P (Tm^[k] n)) := by
  induction k with
  | zero => intro n _; exact Iff.rfl
  | succ k ih =>
    intro n hn
    rw [Function.iterate_succ_apply]
    exact (hP n hn).trans (ih _ (Tm_pos hn))

/-- Shadow along a fixed parity word, then descend a tower. -/
theorem reach (hP : ∀ n, 0 < n → (P n ↔ P (Tm n))) (n e a K j c : ℕ) (ha0 : 0 < a)
    (ha : Tm^[n] a + 1 = 3 ^ e) (he : oddCount n a = e) (hc : 1 ≤ c)
    (hK : 3 ^ e * (K + 1) = 2 ^ j * c) :
    P (2 ^ n * K + a) ↔ P (3 ^ j * c - 1) := by
  have h1 := iterP P hP n (2 ^ n * K + a) (lt_of_lt_of_le ha0 (Nat.le_add_left _ _))
  rw [shadow, he] at h1
  have hy : 3 ^ e * K + Tm^[n] a + 1 = 2 ^ j * c := by
    rw [add_assoc, ha, ← hK]; ring
  have hpos : 0 < 3 ^ e * K + Tm^[n] a :=
    lt_of_lt_of_le (iter_pos n a ha0) (Nat.le_add_left _ _)
  have h2 := iterP P hP j _ hpos
  have ht := tower j c _ hc hy
  rw [Nat.eq_sub_of_add_eq ht] at h2
  exact h1.trans h2

/-- One F1 wall edge: `x ~ 3x+2` when `2x = 3b+1`, `b ≡ 897 (mod 1458)`. -/
theorem wall (hP : ∀ n, 0 < n → (P n ↔ P (Tm n)))
    (hF1 : ∀ b, b % 1458 = 897 → (P b ↔ P (2 * b + 1))) (x b : ℕ)
    (hb : b % 1458 = 897) (hx : 2 * x = 3 * b + 1) : P x ↔ P (3 * x + 2) := by
  have hbo : b % 2 = 1 := by omega
  have e1 : Tm b = x := by rw [Tm_odd hbo]; omega
  have e2 : Tm (2 * b + 1) = 2 * x + 1 := by rw [Tm_odd (n := 2 * b + 1) (by omega)]; omega
  have e3 : Tm (2 * x + 1) = 3 * x + 2 := by rw [Tm_odd (n := 2 * x + 1) (by omega)]; omega
  have h1 := hP b (by omega); rw [e1] at h1
  have h2 := hP (2 * b + 1) (by omega); rw [e2] at h2
  have h3 := hP (2 * x + 1) (by omega); rw [e3] at h3
  exact h1.symm.trans ((hF1 b hb).trans (h2.trans h3))

theorem exists_pred (j M : ℕ) (hM : 1 ≤ M) : ∃ L, 2 ^ j * M = L + 1 :=
  ⟨2 ^ j * M - 1, (Nat.sub_add_cancel (one_le_pow_mul 2 j M (by norm_num) hM)).symm⟩

/-- Tower jump +4 (wall point u = -186169216): grade `32+j` ~ grade `36+j`. -/
theorem jumpPlus (hP : ∀ n, 0 < n → (P n ↔ P (Tm n)))
    (hF1 : ∀ b, b % 1458 = 897 → (P b ↔ P (2 * b + 1))) (j M : ℕ) (hM : 1 ≤ M) :
    P (3 ^ (32 + j) * M - 1) ↔ P (3 ^ (36 + j) * M - 1) := by
  obtain ⟨L, hL⟩ := exists_pred j M hM
  have hK1 : 3 ^ 25 * (2187 * L + 2186 + 1) = 2 ^ j * (3 ^ 32 * M) := by
    calc 3 ^ 25 * (2187 * L + 2186 + 1) = 3 ^ 32 * (L + 1) := by ring
      _ = 3 ^ 32 * (2 ^ j * M) := by rw [hL]
      _ = 2 ^ j * (3 ^ 32 * M) := by ring
  have hK2 : 3 ^ 17 * (13436928 * L + 13436927 + 1) = 2 ^ (11 + j) * (3 ^ 25 * M) := by
    calc 3 ^ 17 * (13436928 * L + 13436927 + 1) = 2 ^ 11 * 3 ^ 25 * (L + 1) := by ring
      _ = 2 ^ 11 * 3 ^ 25 * (2 ^ j * M) := by rw [hL]
      _ = 2 ^ (11 + j) * (3 ^ 25 * M) := by ring
  have hA := reach P hP 67 25 147573952589490243712 (2187 * L + 2186) j (3 ^ 32 * M)
    (by norm_num) (by decide +kernel) (by decide +kernel)
    (one_le_pow_mul 3 32 M (by norm_num) hM) hK1
  have hB := reach P hP 56 17 72057593479420290 (13436928 * L + 13436927) (11 + j) (3 ^ 25 * M)
    (by norm_num) (by decide +kernel) (by decide +kernel)
    (one_le_pow_mul 3 25 M (by norm_num) hM) hK2
  have hW := wall P hP hF1 (2 ^ 67 * (2187 * L + 2186) + 147573952589490243712)
    (1458 * (147573952589676412928 * L + 147573952589676327802) + 897)
    (mod1458 _) (by ring)
  have e3 : 3 * (2 ^ 67 * (2187 * L + 2186) + 147573952589490243712) + 2
      = 2 ^ 56 * (13436928 * L + 13436927) + 72057593479420290 := by ring
  have g1 : 3 ^ (32 + j) * M = 3 ^ j * (3 ^ 32 * M) := by ring
  have g2 : 3 ^ (36 + j) * M = 3 ^ (11 + j) * (3 ^ 25 * M) := by ring
  rw [g1, g2]
  exact hA.symm.trans (hW.trans ((pc P e3).trans hB))

/-- Tower jump -3 (wall point u = -392081827): grade `33+j` ~ grade `30+j`. -/
theorem jumpMinus (hP : ∀ n, 0 < n → (P n ↔ P (Tm n)))
    (hF1 : ∀ b, b % 1458 = 897 → (P b ↔ P (2 * b + 1))) (j M : ℕ) (hM : 1 ≤ M) :
    P (3 ^ (33 + j) * M - 1) ↔ P (3 ^ (30 + j) * M - 1) := by
  obtain ⟨L, hL⟩ := exists_pred j M hM
  have hK1 : 3 ^ 18 * (559872 * L + 559871 + 1) = 2 ^ (8 + j) * (3 ^ 25 * M) := by
    calc 3 ^ 18 * (559872 * L + 559871 + 1) = 2 ^ 8 * 3 ^ 25 * (L + 1) := by ring
      _ = 2 ^ 8 * 3 ^ 25 * (2 ^ j * M) := by rw [hL]
      _ = 2 ^ (8 + j) * (3 ^ 25 * M) := by ring
  have hK2 : 3 ^ 22 * (6561 * L + 6560 + 1) = 2 ^ j * (3 ^ 30 * M) := by
    calc 3 ^ 22 * (6561 * L + 6560 + 1) = 3 ^ 30 * (L + 1) := by ring
      _ = 3 ^ 30 * (2 ^ j * M) := by rw [hL]
      _ = 2 ^ j * (3 ^ 30 * M) := by ring
  have hA := reach P hP 57 18 144115187683774045 (559872 * L + 559871) (8 + j) (3 ^ 25 * M)
    (by norm_num) (by decide +kernel) (by decide +kernel)
    (one_le_pow_mul 3 25 M (by norm_num) hM) hK1
  have hB := reach P hP 65 22 36893488146242857753 (6561 * L + 6560) j (3 ^ 30 * M)
    (by norm_num) (by decide +kernel) (by decide +kernel)
    (one_le_pow_mul 3 30 M (by norm_num) hM) hK2
  have hW := wall P hP hF1 (2 ^ 57 * (559872 * L + 559871) + 144115187683774045)
    (1458 * (36893488147419103232 * L + 36893488147418923953) + 897)
    (mod1458 _) (by ring)
  have e3 : 3 * (2 ^ 57 * (559872 * L + 559871) + 144115187683774045) + 2
      = 2 ^ 65 * (6561 * L + 6560) + 36893488146242857753 := by ring
  have g1 : 3 ^ (33 + j) * M = 3 ^ (8 + j) * (3 ^ 25 * M) := by ring
  have g2 : 3 ^ (30 + j) * M = 3 ^ j * (3 ^ 30 * M) := by ring
  rw [g1, g2]
  exact hA.symm.trans (hW.trans ((pc P e3).trans hB))

theorem jumpPlus' (hP : ∀ n, 0 < n → (P n ↔ P (Tm n)))
    (hF1 : ∀ b, b % 1458 = 897 → (P b ↔ P (2 * b + 1))) (M : ℕ) (hM : 1 ≤ M)
    (g g' : ℕ) (hg : 32 ≤ g) (e : g' = g + 4) :
    P (3 ^ g * M - 1) ↔ P (3 ^ g' * M - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hg
  have : g' = 36 + j := by omega
  subst this
  exact jumpPlus P hP hF1 j M hM

theorem jumpMinus' (hP : ∀ n, 0 < n → (P n ↔ P (Tm n)))
    (hF1 : ∀ b, b % 1458 = 897 → (P b ↔ P (2 * b + 1))) (M : ℕ) (hM : 1 ≤ M)
    (g h : ℕ) (hh : 30 ≤ h) (e : g = h + 3) :
    P (3 ^ g * M - 1) ↔ P (3 ^ h * M - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hh
  have : g = 33 + j := by omega
  subst this
  exact jumpMinus P hP hF1 j M hM

/-- **Main theorem.** Under F1, adjacent tower values `3^g M - 1`, `3^(g+1) M - 1` are
comparable for every grade `g ≥ 30` and every `M ≥ 1`. -/
theorem f1_adjacent_tower (hP : ∀ n, 0 < n → (P n ↔ P (Tm n)))
    (hF1 : ∀ b, b % 1458 = 897 → (P b ↔ P (2 * b + 1)))
    (g M : ℕ) (hg : 30 ≤ g) (hM : 1 ≤ M) :
    P (3 ^ g * M - 1) ↔ P (3 ^ (g + 1) * M - 1) := by
  have JP := jumpPlus' P hP hF1 M hM
  have JM := jumpMinus' P hP hF1 M hM
  by_cases h32 : 32 ≤ g
  · exact (JP g (g + 4) h32 rfl).trans (JM (g + 4) (g + 1) (by omega) (by omega))
  · rcases (by omega : g = 30 ∨ g = 31) with rfl | rfl
    · -- 30 ~ 33 ~ 37 ~ 34 ~ 31
      exact (JM 33 30 (by norm_num) rfl).symm.trans ((JP 33 37 (by norm_num) rfl).trans
        ((JM 37 34 (by norm_num) rfl).trans (JM 34 (30 + 1) (by norm_num) rfl)))
    · -- 31 ~ 34 ~ 37 ~ 33 ~ 36 ~ 32
      exact (JM 34 31 (by norm_num) rfl).symm.trans ((JM 37 34 (by norm_num) rfl).symm.trans
        ((JP 33 37 (by norm_num) rfl).symm.trans ((JM 36 33 (by norm_num) rfl).symm.trans
        (JP (31 + 1) 36 (by norm_num) rfl).symm)))

end

end F1TowerAdjacent
