import Mathlib
import Collatz.Community.Ledger.ItineraryBijection

/-!
# Catalan parity words, first piece (n-891f4f406b, uimspeedrun)

With `n = m + 1`, a ballot word `w` of length `2n - 2 = 2m` is a Mathlib `DyckWord` of semilength `m`
(up step = digit 0, down step = digit 1, so every prefix has at least as many zeros as ones).
The word `1 w 1` has length `2n = 2m + 2`; its ones sit at positions `t_0 < ... < t_n`.
`xw m w` is the least positive residue (here: the `val` in `ZMod (4^n)`) of
`-(sum_i 2^(t_i) * 3^(-i-1))`, written as a sum over ones `j` with `i = rank j` = number of ones before `j`.

Landed here: the parity word of `x_w` over `2n` shortcut steps is `1 w 1`; `x_w` is odd and `< 4^n`;
`w ↦ x_w` is injective; the number of starts is `catalan m = Cat_(n-1)`.
Not here: the converse (these are all odd starts whose excess first reaches 2 at step `2n`), criterion (1).
-/

namespace CatalanParityWords

open ItineraryBijection

/-- Number of ones of `P` at positions `< j`. -/
def rank (P : ℕ → Bool) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, if P i = true then 1 else 0

/-- Integer `c` of the affine identity `2^L * T^L x = 3^(ones) * x + c`. -/
def cc : (ℕ → Bool) → ℕ → ℕ
  | _, 0 => 0
  | P, L + 1 =>
    if P 0 = true then 3 ^ rank (fun j => P (j + 1)) L + 2 * cc (fun j => P (j + 1)) L
    else 2 * cc (fun j => P (j + 1)) L

theorem rank_succ (P : ℕ → Bool) (L : ℕ) :
    rank P (L + 1) = (if P 0 = true then 1 else 0) + rank (fun j => P (j + 1)) L := by
  unfold rank
  rw [Finset.sum_range_succ', add_comm]

theorem two_T_odd (x : ℕ) (h : x % 2 = 1) : 2 * T x = 3 * x + 1 := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem two_T_even (x : ℕ) (h : x % 2 = 0) : 2 * T x = x := by
  unfold T
  rw [if_pos h]
  omega

theorem not_dvd_of_odd (a q c L : ℕ) (ha : a % 2 = 1) : ¬ 2 ^ (L + 1) ∣ 2 * q + a + 2 * c := by
  intro h
  have h2 : 2 ∣ 2 * q + a + 2 * c := (dvd_pow_self 2 (Nat.succ_ne_zero L)).trans h
  omega

theorem pow3_odd (r : ℕ) : 3 ^ r % 2 = 1 := by
  have : Odd (3 ^ r) := Odd.pow (by decide)
  exact Nat.odd_iff.mp this

theorem itinerary_succ_iff (L : ℕ) (P : ℕ → Bool) (x : ℕ) :
    itinerary (L + 1) x = (fun i : Fin (L + 1) => P i) ↔
      (decide (x % 2 = 1) = P 0) ∧ itinerary L (T x) = (fun i : Fin L => P (i + 1)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrFun h 0
      simpa [itinerary] using this
    · funext i
      have := congrFun h i.succ
      simpa [itinerary] using this
  · rintro ⟨h0, h1⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [itinerary] using h0
    · have := congrFun h1 j
      simpa [itinerary] using this

theorem itinerary_iff : ∀ (L : ℕ) (P : ℕ → Bool) (x : ℕ),
    itinerary L x = (fun i : Fin L => P i) ↔ 2 ^ L ∣ 3 ^ rank P L * x + cc P L
  | 0, P, x => by
    have h : itinerary 0 x = (fun i : Fin 0 => P i) := funext fun i => i.elim0
    simp [h, rank, cc]
  | L + 1, P, x => by
    rw [itinerary_succ_iff, itinerary_iff L (fun j => P (j + 1)) (T x), rank_succ]
    have h3 := pow3_odd (rank (fun j => P (j + 1)) L)
    have hcT : P 0 = true → cc P (L + 1) =
        3 ^ rank (fun j => P (j + 1)) L + 2 * cc (fun j => P (j + 1)) L := fun h => by simp [cc, h]
    have hcF : P 0 = false → cc P (L + 1) = 2 * cc (fun j => P (j + 1)) L :=
      fun h => by simp [cc, h]
    generalize rank (fun j => P (j + 1)) L = r at *
    generalize cc (fun j => P (j + 1)) L = c at *
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have hT := two_T_even x hx
      obtain ⟨k, hk⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
      cases hP : P 0
      · have hcc : cc P (L + 1) = 2 * c := hcF hP
        rw [hcc, if_neg Bool.false_ne_true]
        have e : 3 ^ (0 + r) * x + 2 * c = 2 * (3 ^ r * T x + c) := by
          have : T x = k := by omega
          rw [this, hk]; ring
        rw [e, pow_succ', Nat.mul_dvd_mul_iff_left (by norm_num)]
        simp [hx]
      · have hcc : cc P (L + 1) = 3 ^ r + 2 * c := hcT hP
        rw [hcc, if_pos rfl]
        have e : 3 ^ (1 + r) * x + (3 ^ r + 2 * c) = 2 * (3 ^ r * k) * 3 + 3 ^ r + 2 * c := by
          rw [hk]; ring
        have hn : ¬ 2 ^ (L + 1) ∣ 2 * (3 ^ r * k * 3) + 3 ^ r + 2 * c :=
          not_dvd_of_odd _ _ _ _ h3
        have e2 : 2 * (3 ^ r * k) * 3 = 2 * (3 ^ r * k * 3) := by ring
        rw [e, e2]
        simp [hx, hn]
    · have hT := two_T_odd x hx
      obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
      cases hP : P 0
      · have hcc : cc P (L + 1) = 2 * c := hcF hP
        rw [hcc, if_neg Bool.false_ne_true]
        have e : 3 ^ (0 + r) * x + 2 * c = 2 * (3 ^ r * k) + 3 ^ r + 2 * c := by
          rw [hk]; ring
        have hn : ¬ 2 ^ (L + 1) ∣ 2 * (3 ^ r * k) + 3 ^ r + 2 * c :=
          not_dvd_of_odd _ _ _ _ h3
        rw [e]
        simp [hx, hn]
      · have hcc : cc P (L + 1) = 3 ^ r + 2 * c := hcT hP
        rw [hcc, if_pos rfl]
        have e : 3 ^ (1 + r) * x + (3 ^ r + 2 * c) = 2 * (3 ^ r * T x + c) := by
          have hT' : T x = 3 * k + 2 := by omega
          rw [hT', hk]; ring
        rw [e, pow_succ', Nat.mul_dvd_mul_iff_left (by norm_num)]
        simp [hx]

/-- The paper's sum `∑ 2^(t_i) u^(i+1)` over the ones of `P` below `L`, `i` = rank. -/
def S {R : Type*} [CommRing R] (u : R) (P : ℕ → Bool) (L : ℕ) : R :=
  ∑ j ∈ Finset.range L, if P j = true then (2 : R) ^ j * u ^ (rank P j + 1) else 0

theorem S_succ {R : Type*} [CommRing R] (u : R) (P : ℕ → Bool) (L : ℕ) :
    S u P (L + 1) = (if P 0 = true then u else 0) +
      2 * (if P 0 = true then u else 1) * S u (fun j => P (j + 1)) L := by
  unfold S
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · cases hP : P 0 <;> simp [rank]
  · apply Finset.sum_congr rfl
    intro j _
    by_cases h : P (j + 1) = true
    · cases hP : P 0 <;> simp [h, rank_succ, hP, pow_succ] <;> ring
    · simp [h]

theorem S_eq {R : Type*} [CommRing R] (u : R) (hu : 3 * u = 1) :
    ∀ (L : ℕ) (P : ℕ → Bool), (3 : R) ^ rank P L * S u P L = (cc P L : R)
  | 0, P => by simp [S, rank, cc]
  | L + 1, P => by
    have ih := S_eq u hu L (fun j => P (j + 1))
    rw [S_succ, rank_succ]
    cases hP : P 0
    · simp only [cc, hP]
      try simp
      linear_combination 2 * ih
    · simp only [cc, hP]
      push_cast
      try simp
      linear_combination (3 ^ rank (fun j => P (j + 1)) L +
        2 * 3 ^ rank (fun j => P (j + 1)) L * S u (fun j => P (j + 1)) L) * hu + 2 * ih

/-- The word `1 w 1` as a list of bits (up = 0, down = 1). -/
def wordList (w : DyckWord) : List Bool :=
  (true :: w.toList.map (fun s => decide (s = DyckStep.D))) ++ [true]

/-- The bits of `1 w 1`. -/
def bits (w : DyckWord) : ℕ → Bool := fun j => (wordList w).getD j false

/-- The paper's odd start `x_w`: the residue of `-∑ 2^(t_i) 3^(-i-1)` modulo `4^(m+1)`,
with `i` the rank of the one at position `t_i`. -/
def xw (m : ℕ) (w : DyckWord) : ℕ :=
  (-(S ((3 : ZMod (4 ^ (m + 1)))⁻¹) (bits w) (2 * m + 2))).val

theorem unit3 (m : ℕ) : IsUnit (3 : ZMod (4 ^ (m + 1))) := by
  have h3u : IsUnit ((3 : ℕ) : ZMod (4 ^ (m + 1))) :=
    (ZMod.isUnit_iff_coprime 3 (4 ^ (m + 1))).mpr (Nat.Coprime.pow_right _ (by decide))
  exact_mod_cast h3u

theorem xw_dvd (m : ℕ) (w : DyckWord) :
    2 ^ (2 * m + 2) ∣ 3 ^ rank (bits w) (2 * m + 2) * xw m w + cc (bits w) (2 * m + 2) := by
  haveI : NeZero (4 ^ (m + 1)) := ⟨by positivity⟩
  have e : 2 ^ (2 * m + 2) = 4 ^ (m + 1) := by
    rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]; norm_num
  rw [e, ← ZMod.natCast_eq_zero_iff]
  push_cast
  unfold xw
  rw [ZMod.natCast_zmod_val]
  have hu : 3 * ((3 : ZMod (4 ^ (m + 1)))⁻¹) = 1 := ZMod.mul_inv_of_unit _ (unit3 m)
  have := S_eq _ hu (2 * m + 2) (bits w)
  linear_combination (-1 : ZMod (4 ^ (m + 1))) * this

/-- The parity word of `x_w` over `2n = 2m + 2` shortcut steps is `1 w 1`. -/
theorem itinerary_xw (m : ℕ) (w : DyckWord) :
    itinerary (2 * m + 2) (xw m w) = fun i : Fin (2 * m + 2) => (wordList w).getD i false :=
  (itinerary_iff _ _ _).mpr (xw_dvd m w)

theorem xw_odd (m : ℕ) (w : DyckWord) : xw m w % 2 = 1 := by
  have h : itinerary (2 * m + 1 + 1) (xw m w) =
      fun i : Fin (2 * m + 1 + 1) => (wordList w).getD i false := itinerary_xw m w
  have := congrFun h 0
  simp [itinerary, wordList] at this
  omega

theorem xw_lt (m : ℕ) (w : DyckWord) : xw m w < 4 ^ (m + 1) := by
  haveI : NeZero (4 ^ (m + 1)) := ⟨by positivity⟩
  exact ZMod.val_lt _

theorem length_wordList (m : ℕ) (w : DyckWord) (hw : w.semilength = m) :
    (wordList w).length = 2 * m + 2 := by
  have := DyckWord.two_mul_semilength_eq_length (p := w)
  simp [wordList]
  omega

theorem xw_injective (m : ℕ) (w₁ w₂ : DyckWord) (h₁ : w₁.semilength = m)
    (h₂ : w₂.semilength = m) (h : xw m w₁ = xw m w₂) : w₁ = w₂ := by
  have hi := itinerary_xw m w₁
  rw [h, itinerary_xw m w₂] at hi
  have l1 := length_wordList m w₁ h₁
  have l2 := length_wordList m w₂ h₂
  have hl : wordList w₁ = wordList w₂ := by
    apply List.ext_getElem (by rw [l1, l2])
    intro i hi1 hi2
    have this : (wordList w₁).getD i false = (wordList w₂).getD i false :=
      congrFun hi ⟨i, by omega⟩
    rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at this
    exact this
  have hf : Function.Injective (fun s : DyckStep => decide (s = DyckStep.D)) := by
    intro a b hab
    cases a <;> cases b <;> simp_all
  have hm : w₁.toList.map (fun s => decide (s = DyckStep.D)) =
      w₂.toList.map (fun s => decide (s = DyckStep.D)) := by
    simpa [wordList] using hl
  exact DyckWord.ext (List.map_injective_iff.mpr hf hm)

/-- Number of ballot-word starts: `catalan m = Cat_(n-1)` with `n = m + 1`. -/
theorem card_xw (m : ℕ) :
    (Finset.univ.image (fun w : { w : DyckWord // w.semilength = m } => xw m w.1)).card =
      catalan m := by
  rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext
    (xw_injective m a.1 b.1 a.2 b.2 h))]
  simp [DyckWord.card_dyckWord_semilength_eq_catalan]

#print axioms itinerary_xw
#print axioms xw_injective
#print axioms card_xw

end CatalanParityWords
