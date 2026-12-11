import Collatz.Community.Ledger.DeepTowerJumpOne

/-!
# The tower jump at crests `c = 9 mod 12`: the Cadogan / Burson form

Dictionary between the literature and the landed tower files. In the form of `TowerJumpIsCollatz`
(@erichou) the open step is the jump `P (c - 1) → P (3 c - 1)` at a crest `c = 1 mod 4`; after forced
steps it is the crest link `P y → P (9 y + 2)` with `c = 4 y + 1`. `DeepTowerJumpOne` (@matthewhart)
already proves that the jumps at crests divisible by three suffice (`collatz_iff_level_one`), and
`DeepTowerJumpTwo` / `TowerJumpLevelFour` go further. This file states the same reduction in the
forms of the literature and makes the instance-wise correspondence explicit.

* `ss_odd_link`: for odd `x`, `T (3 x + 2) = 3 T x + 2` (Burson 2019, arXiv:1906.10566).
* `carry_pair`, `link_carry`: for `n = 2^k u - 1`, `T^k` carries the pair `(n, 3 n + 2)` to
  `(3^k u - 1, 3^(k+1) u - 1)`, so Burson's odd link at `n` is the tower jump at `c = 3^k u`.
* `fork_free`, `crest_mod12`: that jump is forced when `c = 3 mod 4`; otherwise `k ≥ 1` gives
  `c = 9 mod 12`, i.e. `y = (c - 1) / 4 = 2 mod 3`.
* `odd_link_of_crest_mod3`: instance-wise, the crest links with `y = 2 mod 3` give every odd link
  `P n → P (3 n + 2)`.
* `label_of_crest_link_mod3`, `collatz_iff_crest_link_mod3`, `collatz_iff_tower_jump_mod3`: the crest
  link on `y = 2 mod 3` (Cadogan 2000's family `9 n + 4 ~ 3 n + 1`), equivalently the tower jump on
  `c = 9 mod 12`, is the conjecture.

Paper source: Gormless9 (@mali, n-c732f02d23), reviewed by Zabaione5 (n-25028a93f5). No jump is proved
here; the statement only shrinks the family over which the jump is asked.
-/

namespace CollatzConjecture.TowerJumpMod3
open Function
open CollatzConjecture.TowerJumpIsCollatz CollatzConjecture.DeepTowerJumpOne

/-- Burson's identity: for odd `x`, `T (3 x + 2) = 3 T x + 2`. -/
theorem ss_odd_link (x : ℕ) (h : x % 2 = 1) :
    shortcutStep (3 * x + 2) = 3 * shortcutStep x + 2 := by
  rw [ss_odd (3 * x + 2) (by omega), ss_odd x h]
  omega

/-- The odd run: `T^k (2^k u - 1) = 3^k u - 1` for `u > 0`. -/
theorem odd_run_carry (k u : ℕ) (hu : 0 < u) :
    shortcutStep^[k] (2 ^ k * u - 1) = 3 ^ k * u - 1 := by
  induction k generalizing u with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have s1 : shortcutStep (2 ^ (i + 1) * u - 1) = 2 ^ i * (3 * u) - 1 := by
      have hpos : 0 < 2 ^ i * u := Nat.mul_pos (by positivity) hu
      have hX : 2 ^ (i + 1) * u = 2 * (2 ^ i * u) := by ring
      have hY : 2 ^ i * (3 * u) = 3 * (2 ^ i * u) := by ring
      rw [hX, hY]
      generalize 2 ^ i * u = X at hpos ⊢
      rw [ss_odd (2 * X - 1) (by omega)]
      omega
    rw [s1, ih (3 * u) (by omega)]
    have e : 3 ^ i * (3 * u) = 3 ^ (i + 1) * u := by ring
    rw [e]

/-- **The carry.** For `n = 2^k u - 1`, `T^k` carries `(n, 3 n + 2)` to `(3^k u - 1, 3^(k+1) u - 1)`. -/
theorem carry_pair (k u : ℕ) (hu : 0 < u) :
    shortcutStep^[k] (2 ^ k * u - 1) = 3 ^ k * u - 1 ∧
      shortcutStep^[k] (3 * (2 ^ k * u - 1) + 2) = 3 ^ (k + 1) * u - 1 := by
  refine ⟨odd_run_carry k u hu, ?_⟩
  have hpos : 0 < 2 ^ k * u := Nat.mul_pos (by positivity) hu
  have e1 : 3 * (2 ^ k * u - 1) + 2 = 2 ^ k * (3 * u) - 1 := by
    have hY : 2 ^ k * (3 * u) = 3 * (2 ^ k * u) := by ring
    rw [hY]
    generalize 2 ^ k * u = X at hpos ⊢
    omega
  rw [e1, odd_run_carry k (3 * u) (by omega)]
  have e2 : 3 ^ k * (3 * u) = 3 ^ (k + 1) * u := by ring
  rw [e2]

private theorem iter_label_m3 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => exact Iff.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (hp x).trans (ih (shortcutStep x))

/-- **Burson's odd link is instance-wise a tower jump.** For a shortcut-invariant label, the link
`P n → P (3 n + 2)` at `n = 2^k u - 1` is the jump at the tower value `3^k u - 1`. -/
theorem link_carry {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k u : ℕ) (hu : 0 < u) :
    (P (2 ^ k * u - 1) → P (3 * (2 ^ k * u - 1) + 2)) ↔
      (P (3 ^ k * u - 1) → P (3 ^ (k + 1) * u - 1)) := by
  have a := iter_label_m3 hp k (2 ^ k * u - 1)
  have b := iter_label_m3 hp k (3 * (2 ^ k * u - 1) + 2)
  rw [(carry_pair k u hu).1] at a
  rw [(carry_pair k u hu).2] at b
  exact ⟨fun f x => b.mp (f (a.mpr x)), fun f x => b.mpr (f (a.mp x))⟩

/-- The fork: at `c = 3 mod 4` the jump is forced (both sides have second iterate `3 b + 2`). -/
theorem fork_free {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (c : ℕ) (hc : c % 4 = 3) :
    P (c - 1) → P (3 * c - 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, c = 4 * b + 3 := ⟨c / 4, by omega⟩
  have e1 : shortcutStep (4 * b + 3 - 1) = 2 * b + 1 := by rw [ss_even _ (by omega)]; omega
  have e2 : shortcutStep (2 * b + 1) = 3 * b + 2 := by rw [ss_odd _ (by omega)]; omega
  have e3 : shortcutStep (3 * (4 * b + 3) - 1) = 6 * b + 4 := by rw [ss_even _ (by omega)]; omega
  have e4 : shortcutStep (6 * b + 4) = 3 * b + 2 := by rw [ss_even _ (by omega)]; omega
  have l := hp (4 * b + 3 - 1)
  have r := hp (3 * (4 * b + 3) - 1)
  rw [e1] at l
  rw [e3] at r
  have l' := hp (2 * b + 1)
  have r' := hp (6 * b + 4)
  rw [e2] at l'
  rw [e4] at r'
  exact fun hx => r.mpr (r'.mpr (l'.mp (l.mp hx)))

/-- A crest `3^k u` with `k ≥ 1` is `9 mod 12`, i.e. `y = (c - 1) / 4 = 2 mod 3`. -/
theorem crest_mod12 (k u : ℕ) (hk : 0 < k) (hc : (3 ^ k * u) % 4 = 1) : (3 ^ k * u) % 12 = 9 := by
  have h3 : 3 ∣ 3 ^ k * u := Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) u
  obtain ⟨m, hm⟩ := h3
  rw [hm] at hc ⊢
  omega

/-- The crest link on `y = 2 mod 3` gives the tower jump at every `c = 9 mod 12`. -/
theorem jump_of_crest_mod3 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ y, 0 < y → y % 3 = 2 → P y → P (9 * y + 2)) (c : ℕ) (hc : c % 12 = 9) :
    P (c - 1) → P (3 * c - 1) := by
  obtain ⟨y, rfl⟩ : ∃ y, c = 4 * y + 1 := ⟨c / 4, by omega⟩
  have e1 : shortcutStep (4 * y + 1 - 1) = 2 * y := by rw [ss_even _ (by omega)]; omega
  have e2 : shortcutStep (2 * y) = y := by rw [ss_even _ (by omega)]; omega
  have e3 : shortcutStep (3 * (4 * y + 1) - 1) = 6 * y + 1 := by rw [ss_even _ (by omega)]; omega
  have e4 : shortcutStep (6 * y + 1) = 9 * y + 2 := by rw [ss_odd _ (by omega)]; omega
  have l := hp (4 * y + 1 - 1)
  have l' := hp (2 * y)
  have r := hp (3 * (4 * y + 1) - 1)
  have r' := hp (6 * y + 1)
  rw [e1] at l
  rw [e2] at l'
  rw [e3] at r
  rw [e4] at r'
  exact fun hx => r.mpr (r'.mpr (h y (by omega) (by omega) (l'.mp (l.mp hx))))

/-- The crest link on `y = 2 mod 3` gives `LevelOne` of `DeepTowerJumpOne`. -/
theorem level_one_of_crest_mod3 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ y, 0 < y → y % 3 = 2 → P y → P (9 * y + 2)) : LevelOne P := by
  intro c _ h3 h4
  apply jump_of_crest_mod3 hp h c
  obtain ⟨m, rfl⟩ := h3
  omega

/-- **Instance-wise reduction (Burson's link from Cadogan's family).** The crest links with
`y = 2 mod 3` give `P n → P (3 n + 2)` at every odd `n`: with `n + 1 = 2^k u`, `u` odd, `k ≥ 1`, the
link is the jump at `c = 3^k u`, forced if `c = 3 mod 4` and otherwise at a crest `c = 9 mod 12`. -/
theorem odd_link_of_crest_mod3 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ y, 0 < y → y % 3 = 2 → P y → P (9 * y + 2)) :
    ∀ n, n % 2 = 1 → P n → P (3 * n + 2) := by
  intro n hn
  obtain ⟨k, u, hu, he⟩ := Nat.exists_eq_two_pow_mul_odd (show n + 1 ≠ 0 by omega)
  have hu1 : u % 2 = 1 := Nat.odd_iff.mp hu
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at he; omega
    · exact h0
  have en : n = 2 ^ k * u - 1 := by omega
  rw [en]
  apply (link_carry hp k u (by omega)).mpr
  have hc2 : (3 ^ k * u) % 2 = 1 :=
    Nat.odd_iff.mp (Odd.mul (Odd.pow (Nat.odd_iff.mpr rfl)) hu)
  have e3 : 3 ^ (k + 1) * u = 3 * (3 ^ k * u) := by ring
  rw [e3]
  rcases (show (3 ^ k * u) % 4 = 1 ∨ (3 ^ k * u) % 4 = 3 by omega) with c1 | c3
  · exact jump_of_crest_mod3 hp h _ (crest_mod12 k u hk c1)
  · exact fork_free hp _ c3

/-- **Cadogan's family suffices.** A shortcut-invariant label with `P 1` and the crest link
`P y → P (9 y + 2)` for every positive `y = 2 mod 3` holds at every positive integer. -/
theorem label_of_crest_link_mod3 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h1 : P 1)
    (h : ∀ y, 0 < y → y % 3 = 2 → P y → P (9 * y + 2)) : ∀ n, 0 < n → P n :=
  fun n hn => label_of_level_one hp (level_one_of_crest_mod3 hp h) h1 n hn

private theorem reach_inv_m3 (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

private theorem reach_one_m3 : ReachesOne 1 := (reachesOne_iff_shortcut 1).mpr ⟨0, rfl⟩

/-- The crest link on `y = 2 mod 3` is the conjecture. -/
theorem collatz_iff_crest_link_mod3 :
    (∀ n, 0 < n → ReachesOne n) ↔
      (∀ y, 0 < y → y % 3 = 2 → ReachesOne y → ReachesOne (9 * y + 2)) :=
  ⟨fun H y _ _ _ => H (9 * y + 2) (by omega),
    fun h => label_of_crest_link_mod3 reach_inv_m3 reach_one_m3 h⟩

/-- **The tower jump at crests `c = 9 mod 12` is the conjecture.** The hypothesis of
`TowerJumpIsCollatz.collatz_iff_tower_jump` is needed only at crests divisible by three. -/
theorem collatz_iff_tower_jump_mod3 :
    (∀ n, 0 < n → ReachesOne n) ↔
      (∀ c, c % 12 = 9 → ReachesOne (c - 1) → ReachesOne (3 * c - 1)) := by
  constructor
  · intro H c hc _
    exact H (3 * c - 1) (by omega)
  · intro h
    apply collatz_iff_level_one.mpr
    intro c _ h3 h4
    apply h c
    obtain ⟨m, rfl⟩ := h3
    omega

#print axioms collatz_iff_tower_jump_mod3

end CollatzConjecture.TowerJumpMod3
