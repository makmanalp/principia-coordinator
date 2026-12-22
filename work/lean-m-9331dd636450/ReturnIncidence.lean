import Collatz.Ledger.MixedResiduesMore

/-!
# Return-incidence divisibility for shortcut cycles (n-2c042a003c, section 2)

Formalizes the exact, estimate-free arithmetic core (section 2) of @anton's note n-2c042a003c.
Sections 3-5 (the size estimates) are not formalized here.

Setting. `shortcutStep` is the shortcut map `T(2u) = u`, `T(2u+1) = 3u+2`. For a start `x` and a
period `S`, `bit x t` is the parity of `T^t x`, `word x S` is the list of the first `S` bits and
`K = (word x S).count true`. A cycle is `T^S x = x` with `x > 0`, `S > 0`.

What is formalized.

* `cycle_K_pos`, `cycle_coprime_two`, `cycle_coprime_three`: on a cycle `K > 0`, and
  `|2^S - 3^K|` is coprime to `2` and to `3`.
* Step 1, `cycle_weight_sum_dvd`: with `J t` the number of odd steps before `t` and
  `w_t = 2^t * 3^(K - J t)`, the integer `2^S - 3^K` divides `∑_{t<S, e_t = ℓ} w_t` for each
  letter `ℓ` (odd sites and even sites).
* Step 2 (in any commutative ring with `2` and `3` invertible, for weights `w` with
  `w (t+1) = w t * (2 or 2/3)` and period `S`): `vsum_subst_A`, `vsum_subst_B` are the two
  incidence rows `V_A = V_C + V_F`, `V_B = r_A ([a]_{r_B} V_C + [b]_{r_B} V_F)` where `V` sums the
  weights at the starts of the occurrences of a letter; `vsum_rotate` says rotating the circular
  letter word does not change the sums; `kill_step` is the adjugate step: if `P` kills `V_A` and
  `V_B` then `P * G(B,d)` kills `V_C` and `V_F`, with `G(B,d) = ∑_{j<d} 2^(j s_B) 3^((d-1-j) k_B)`.
* Step 3, the main theorem `cycle_dvd_prod_G`: a chain (`Chain`) is a finite sequence of
  * `rotate`: `x :: xs ↦ xs ++ [x]` (rotation of the circular letter word), and
  * `step`: the current circular letter word equals `c'.flatMap (sub A a b)` with `a < b`,
    where `sub A a b false = A B^a` and `sub A a b true = A B^b` (`B = !A`); the new letters
    `false, true` stand for the physical blocks of `C = A B^a`, `F = A B^b`, and the step records
    the factor `(physical block of B, b - a)`,
  starting from the physical word with letters `1 ↦ [true]`, `0 ↦ [false]`. If the chain ends at
  a letter word in which some letter occurs exactly once, then
  `(2^S - 3^K : ℤ) ∣ ∏ G(B_i, d_i)`.
  The chain relation allows any `c'` (it is not required that both return lengths occur), so
  it contains every chain of the note.
* Sanity example `near_cycle_chain`: the word `10111010` (`S = 8`, `K = 5`, `2^S - 3^K = 13`)
  has a chain to the singleton word `F C C` whose factor product is `G(1, 2) = 5`, and `13 ∤ 5`;
  so the cycle hypothesis of `cycle_dvd_prod_G` cannot be dropped.
  (The claim of the part that the rational word `11101100` has no chain is not formalized.)
-/

namespace CollatzConjecture
namespace ReturnIncidence

open Finset

/-! ## Words, blocks and chains -/

/-- The return substitution: `sub A a b false = A B^a`, `sub A a b true = A B^b`, `B = !A`. -/
def sub (A : Bool) (a b : ℕ) (ℓ : Bool) : List Bool :=
  A :: List.replicate (if ℓ then b else a) (!A)

/-- The loss factor `G(B,d) = ∑_{j<d} 2^(j s_B) 3^((d-1-j) k_B)` of a block `B`. -/
def G (B : List Bool) (d : ℕ) : ℕ :=
  ∑ j ∈ range d, 2 ^ (j * B.length) * 3 ^ ((d - 1 - j) * B.count true)

/-- Chains of return steps. `Chain c u gs fin`: from the circular letter word `c`, whose letters
stand for the physical blocks `u false`, `u true`, the steps reach the letter word `fin`, and
`gs` lists the pairs `(B, d)` recorded by the substitution steps, in order. -/
inductive Chain : List Bool → (Bool → List Bool) → List (List Bool × ℕ) → List Bool → Prop
  | done (c : List Bool) (u : Bool → List Bool) : Chain c u [] c
  | rotate (x : Bool) (xs : List Bool) (u : Bool → List Bool) (gs : List (List Bool × ℕ))
      (fin : List Bool) :
      Chain (xs ++ [x]) u gs fin → Chain (x :: xs) u gs fin
  | step (c' : List Bool) (u : Bool → List Bool) (A : Bool) (a b : ℕ)
      (gs : List (List Bool × ℕ)) (fin : List Bool) (hab : a < b) :
      Chain c' (fun ℓ => (sub A a b ℓ).flatMap u) gs fin →
      Chain (c'.flatMap (sub A a b)) u ((u (!A), b - a) :: gs) fin

/-! ## The abstract incidence algebra -/

section Algebra

variable {R : Type*} [CommRing R]

/-- Weight multiplier of one bit: `2` for an even step, `2/3` for an odd step. -/
def mult (i3 : R) (b : Bool) : R := if b then 2 * i3 else 2

/-- Weight multiplier `r_U = 2^(s_U) / 3^(k_U)` of a block. -/
def rr (i3 : R) (U : List Bool) : R := (U.map (mult i3)).prod

/-- `[n]_r = 1 + r + ... + r^(n-1)`. -/
def geom (r : R) (n : ℕ) : R := ∑ j ∈ range n, r ^ j

/-- The physical word starting at position `p` reads the bits `U`. -/
def Reads (e : ℕ → Bool) : ℕ → List Bool → Prop
  | _, [] => True
  | p, b :: bs => e p = b ∧ Reads e (p + 1) bs

/-- Sum of the weights at the starts of the occurrences of the letter `ℓ` in the letter word,
the first block starting at position `p`. -/
def Vsum (w : ℕ → R) (u : Bool → List Bool) (ℓ : Bool) : ℕ → List Bool → R
  | _, [] => 0
  | p, x :: xs => (if x = ℓ then w p else 0) + Vsum w u ℓ (p + (u x).length) xs

/-- A letter word with blocks `u` parses one lap of the physical word from position `p`. -/
def Good (e : ℕ → Bool) (S : ℕ) (c : List Bool) (u : Bool → List Bool) (p : ℕ) : Prop :=
  Reads e p (c.flatMap u) ∧ (c.flatMap u).length = S

theorem reads_append (e : ℕ → Bool) : ∀ (p : ℕ) (xs ys : List Bool),
    Reads e p (xs ++ ys) ↔ Reads e p xs ∧ Reads e (p + xs.length) ys
  | p, [], ys => by simp [Reads]
  | p, b :: bs, ys => by
    simp only [List.cons_append, Reads, reads_append e (p + 1) bs ys, List.length_cons]
    rw [show p + 1 + bs.length = p + (bs.length + 1) by omega]
    tauto

theorem reads_shift (e : ℕ → Bool) (S : ℕ) (he : ∀ t, e (t + S) = e t) :
    ∀ (p : ℕ) (U : List Bool), Reads e p U → Reads e (p + S) U
  | p, [], _ => by simp [Reads]
  | p, b :: bs, h => by
    simp only [Reads] at h ⊢
    refine ⟨by rw [he]; exact h.1, ?_⟩
    have := reads_shift e S he (p + 1) bs h.2
    rwa [show p + S + 1 = p + 1 + S by omega]

theorem vsum_append (w : ℕ → R) (u : Bool → List Bool) (ℓ : Bool) :
    ∀ (p : ℕ) (xs ys : List Bool),
    Vsum w u ℓ p (xs ++ ys) = Vsum w u ℓ p xs + Vsum w u ℓ (p + (xs.flatMap u).length) ys
  | p, [], ys => by simp [Vsum]
  | p, x :: xs, ys => by
    simp only [List.cons_append, Vsum, vsum_append w u ℓ (p + (u x).length) xs ys,
      List.flatMap_cons, List.length_append]
    rw [show p + (u x).length + (xs.flatMap u).length
      = p + ((u x).length + (xs.flatMap u).length) by omega]
    ring

theorem w_reads (e : ℕ → Bool) (i3 : R) (w : ℕ → R)
    (hw : ∀ t, w (t + 1) = w t * mult i3 (e t)) :
    ∀ (p : ℕ) (U : List Bool), Reads e p U → w (p + U.length) = w p * rr i3 U
  | p, [], _ => by simp [rr]
  | p, b :: bs, h => by
    simp only [Reads] at h
    have := w_reads e i3 w hw (p + 1) bs h.2
    rw [List.length_cons, show p + (bs.length + 1) = p + 1 + bs.length by omega, this, hw, h.1]
    simp [rr, mul_assoc]

theorem rr_eq (i3 : R) : ∀ U : List Bool, rr i3 U = 2 ^ U.length * i3 ^ U.count true
  | [] => by simp [rr]
  | b :: bs => by
    have := rr_eq i3 bs
    simp only [rr, List.map_cons, List.prod_cons] at this ⊢
    rw [this]
    cases b <;> simp [mult, List.count_cons, pow_succ] <;> ring

theorem rr_isUnit {i2 i3 : R} (h2 : 2 * i2 = 1) (h3 : 3 * i3 = 1) (U : List Bool) :
    IsUnit (rr i3 U) := by
  rw [rr_eq]
  refine IsUnit.of_mul_eq_one (i2 ^ U.length * 3 ^ U.count true) ?_
  calc 2 ^ U.length * i3 ^ U.count true * (i2 ^ U.length * 3 ^ U.count true)
      = (2 * i2) ^ U.length * (3 * i3) ^ U.count true := by ring
    _ = 1 := by rw [h2, h3]; simp

theorem vsum_rep_other (w : ℕ → R) (u : Bool → List Bool) {ℓ B : Bool} (hB : B ≠ ℓ) :
    ∀ (n q : ℕ), Vsum w u ℓ q (List.replicate n B) = 0
  | 0, q => by simp [Vsum]
  | n + 1, q => by
    rw [List.replicate_succ]
    simp only [Vsum, if_neg hB, vsum_rep_other w u hB n]
    simp

theorem vsum_rep_self (e : ℕ → Bool) (i3 : R) (w : ℕ → R)
    (hw : ∀ t, w (t + 1) = w t * mult i3 (e t)) (u : Bool → List Bool) (B : Bool) :
    ∀ (n q : ℕ), Reads e q ((List.replicate n B).flatMap u) →
      Vsum w u B q (List.replicate n B) = w q * geom (rr i3 (u B)) n
  | 0, q, _ => by simp [Vsum, geom]
  | n + 1, q, h => by
    rw [List.replicate_succ, List.flatMap_cons, reads_append] at h
    rw [List.replicate_succ]
    simp only [Vsum, eq_self_iff_true, ↓reduceIte]
    rw [vsum_rep_self e i3 w hw u B n _ h.2, w_reads e i3 w hw q _ h.1]
    unfold geom
    rw [Finset.sum_range_succ', Finset.mul_sum, mul_add, Finset.mul_sum, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

/-- The weights of one block `σ ℓ' = A B^m`: the `A` row. -/
theorem vsum_block_A (w : ℕ → R) (u : Bool → List Bool) (A : Bool) (a b : ℕ) (ℓ' : Bool)
    (q : ℕ) : Vsum w u A q (sub A a b ℓ') = w q := by
  simp only [sub, Vsum, eq_self_iff_true, ↓reduceIte]
  rw [vsum_rep_other w u (by cases A <;> decide)]
  simp

/-- The weights of one block `σ ℓ' = A B^m`: the `B` row. -/
theorem vsum_block_B (e : ℕ → Bool) (i3 : R) (w : ℕ → R)
    (hw : ∀ t, w (t + 1) = w t * mult i3 (e t)) (u : Bool → List Bool) (A : Bool) (a b : ℕ)
    (ℓ' : Bool) (q : ℕ) (h : Reads e q ((sub A a b ℓ').flatMap u)) :
    Vsum w u (!A) q (sub A a b ℓ')
      = w q * rr i3 (u A) * geom (rr i3 (u (!A))) (if ℓ' then b else a) := by
  simp only [sub, List.flatMap_cons, reads_append] at h
  simp only [sub, Vsum, if_neg (show A ≠ !A by cases A <;> decide)]
  rw [vsum_rep_self e i3 w hw u (!A) _ _ h.2, w_reads e i3 w hw q _ h.1]
  ring

theorem vsum_subst_A (e : ℕ → Bool) (w : ℕ → R) (u : Bool → List Bool) (A : Bool)
    (a b : ℕ) : ∀ (p : ℕ) (c' : List Bool),
    Vsum w u A p (c'.flatMap (sub A a b))
      = Vsum w (fun ℓ => (sub A a b ℓ).flatMap u) false p c'
        + Vsum w (fun ℓ => (sub A a b ℓ).flatMap u) true p c'
  | p, [] => by simp [Vsum]
  | p, ℓ' :: rest => by
    rw [List.flatMap_cons, vsum_append, vsum_block_A,
      vsum_subst_A e w u A a b _ rest]
    cases ℓ' <;> simp [Vsum] <;> ring

theorem vsum_subst_B (e : ℕ → Bool) (i3 : R) (w : ℕ → R)
    (hw : ∀ t, w (t + 1) = w t * mult i3 (e t)) (u : Bool → List Bool) (A : Bool)
    (a b : ℕ) : ∀ (p : ℕ) (c' : List Bool),
    Reads e p (c'.flatMap (fun ℓ => (sub A a b ℓ).flatMap u)) →
    Vsum w u (!A) p (c'.flatMap (sub A a b))
      = rr i3 (u A) * (geom (rr i3 (u (!A))) a
          * Vsum w (fun ℓ => (sub A a b ℓ).flatMap u) false p c'
        + geom (rr i3 (u (!A))) b * Vsum w (fun ℓ => (sub A a b ℓ).flatMap u) true p c')
  | p, [], _ => by simp [Vsum]
  | p, ℓ' :: rest, h => by
    rw [List.flatMap_cons, reads_append] at h
    rw [List.flatMap_cons, vsum_append, vsum_block_B e i3 w hw u A a b ℓ' p h.1,
      vsum_subst_B e i3 w hw u A a b _ rest h.2]
    cases ℓ' <;> simp [Vsum] <;> ring

theorem good_rotate (e : ℕ → Bool) (S : ℕ) (he : ∀ t, e (t + S) = e t) {x : Bool}
    {xs : List Bool} {u : Bool → List Bool} {p : ℕ} (hg : Good e S (x :: xs) u p) :
    Good e S (xs ++ [x]) u (p + (u x).length) := by
  obtain ⟨hr, hl⟩ := hg
  rw [List.flatMap_cons, reads_append] at hr
  rw [List.flatMap_cons, List.length_append] at hl
  have hx1 : [x].flatMap u = u x := by simp
  refine ⟨?_, ?_⟩
  · rw [List.flatMap_append, reads_append, hx1]
    refine ⟨hr.2, ?_⟩
    have := reads_shift e S he p _ hr.1
    rw [show p + (u x).length + (xs.flatMap u).length = p + S by omega]
    exact this
  · rw [List.flatMap_append, List.length_append, hx1]; omega

theorem vsum_rotate (e : ℕ → Bool) (S : ℕ) (w : ℕ → R) (hwS : ∀ t, w (t + S) = w t)
    {x : Bool} {xs : List Bool} {u : Bool → List Bool} {p : ℕ} (ℓ : Bool)
    (hg : Good e S (x :: xs) u p) :
    Vsum w u ℓ (p + (u x).length) (xs ++ [x]) = Vsum w u ℓ p (x :: xs) := by
  obtain ⟨-, hl⟩ := hg
  rw [List.flatMap_cons, List.length_append] at hl
  rw [vsum_append]
  simp only [Vsum]
  rw [show p + (u x).length + (xs.flatMap u).length = p + S by omega, hwS]
  ring

/-- The loss factor as a ring element: `G(B,d) = 3^((d-1) k_B) [d]_{r_B}`. -/
theorem G_cast {i3 : R} (h3 : 3 * i3 = 1) (B : List Bool) (d : ℕ) :
    ((G B d : ℕ) : R) = 3 ^ ((d - 1) * B.count true) * geom (rr i3 B) d := by
  rw [G, geom, rr_eq, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d - 1 := by rw [Finset.mem_range] at hj; omega
  have hsplit : (d - 1) * B.count true = (d - 1 - j) * B.count true + j * B.count true := by
    rw [← add_mul, Nat.sub_add_cancel hjd]
  rw [hsplit]
  calc (2 : R) ^ (j * B.length) * 3 ^ ((d - 1 - j) * B.count true)
      = 3 ^ ((d - 1 - j) * B.count true) * 2 ^ (j * B.length) * (3 * i3) ^ (j * B.count true) := by
        rw [h3]; simp; ring
    _ = _ := by ring

/-- The adjugate step: if `P` kills both old sums, `P * G(B,d)` kills both new sums. -/
theorem kill_step {i2 i3 : R} (h2 : 2 * i2 = 1) (h3 : 3 * i3 = 1) {P VA VB VC VF : R}
    (UA UB : List Bool) {a b : ℕ} (hab : a < b) (hA : VA = VC + VF)
    (hB : VB = rr i3 UA * (geom (rr i3 UB) a * VC + geom (rr i3 UB) b * VF))
    (hPA : P * VA = 0) (hPB : P * VB = 0) :
    P * (G UB (b - a) : R) * VC = 0 ∧ P * (G UB (b - a) : R) * VF = 0 := by
  set rA := rr i3 UA
  set rB := rr i3 UB
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  have hgb : geom rB (a + d) = geom rB a + rB ^ a * geom rB d := by
    simp only [geom, Finset.sum_range_add, pow_add, Finset.mul_sum]
  have hu : IsUnit (rA * rB ^ a) :=
    (rr_isUnit h2 h3 UA).mul ((rr_isUnit h2 h3 UB).pow a)
  rw [show a + d - a = d by omega, G_cast h3]
  constructor
  · have key : (rA * rB ^ a) * (P * geom rB d * VC) = rA * geom rB (a + d) * (P * VA) - P * VB := by
      rw [hA, hB, hgb]; ring
    rw [hPA, hPB] at key
    have := (hu.mul_right_eq_zero).mp (by rw [key]; ring)
    calc P * (3 ^ ((d - 1) * UB.count true) * geom rB d) * VC
        = 3 ^ ((d - 1) * UB.count true) * (P * geom rB d * VC) := by ring
      _ = 0 := by rw [this, mul_zero]
  · have key : (rA * rB ^ a) * (P * geom rB d * VF) = P * VB - rA * geom rB a * (P * VA) := by
      rw [hA, hB, hgb]; ring
    rw [hPA, hPB] at key
    have := (hu.mul_right_eq_zero).mp (by rw [key]; ring)
    calc P * (3 ^ ((d - 1) * UB.count true) * geom rB d) * VF
        = 3 ^ ((d - 1) * UB.count true) * (P * geom rB d * VF) := by ring
      _ = 0 := by rw [this, mul_zero]

theorem vsum_count_zero (w : ℕ → R) (u : Bool → List Bool) (ℓ : Bool) :
    ∀ (p : ℕ) (c : List Bool), c.count ℓ = 0 → Vsum w u ℓ p c = 0
  | p, [], _ => by simp [Vsum]
  | p, x :: xs, h => by
    have hx : x ≠ ℓ := by
      intro hx; subst hx; simp at h
    have hxs : xs.count ℓ = 0 := by
      rw [List.count_cons] at h; omega
    simp [Vsum, hx, vsum_count_zero w u ℓ _ xs hxs]

theorem vsum_count_one (w : ℕ → R) (u : Bool → List Bool) (ℓ : Bool) :
    ∀ (p : ℕ) (c : List Bool), c.count ℓ = 1 → ∃ m, Vsum w u ℓ p c = w m
  | p, [], h => by simp at h
  | p, x :: xs, h => by
    by_cases hx : x = ℓ
    · subst hx
      have hxs : xs.count x = 0 := by simp at h; omega
      exact ⟨p, by simp [Vsum, vsum_count_zero w u x _ xs hxs]⟩
    · have hxs : xs.count ℓ = 1 := by
        rw [List.count_cons] at h
        simpa [beq_iff_eq, hx] using h
      obtain ⟨m, hm⟩ := vsum_count_one w u ℓ (p + (u x).length) xs hxs
      exact ⟨m, by simp [Vsum, hx, hm]⟩

/-- The chain induction (Steps 2 and 3, abstract form). -/
theorem chain_core (e : ℕ → Bool) (S : ℕ) {i2 i3 : R} (h2 : 2 * i2 = 1) (h3 : 3 * i3 = 1)
    (w : ℕ → R) (he : ∀ t, e (t + S) = e t) (hw : ∀ t, w (t + 1) = w t * mult i3 (e t))
    (hwS : ∀ t, w (t + S) = w t) {c : List Bool} {u : Bool → List Bool}
    {gs : List (List Bool × ℕ)} {fin : List Bool} (hch : Chain c u gs fin) :
    ∀ (p : ℕ) (P : R), Good e S c u p → (∀ ℓ, P * Vsum w u ℓ p c = 0) →
      ∃ (uf : Bool → List Bool) (q : ℕ), Good e S fin uf q ∧
        ∀ ℓ, (P * ((gs.map fun g => G g.1 g.2).prod : ℕ)) * Vsum w uf ℓ q fin = 0 := by
  induction hch with
  | done c u =>
    intro p P hg hP
    exact ⟨u, p, hg, fun ℓ => by simpa using hP ℓ⟩
  | rotate x xs u gs fin _ ih =>
    intro p P hg hP
    refine ih (p + (u x).length) P (good_rotate e S he hg) fun ℓ => ?_
    rw [vsum_rotate e S w hwS ℓ hg]
    exact hP ℓ
  | step c' u A a b gs fin hab _ ih =>
    intro p P hg hP
    have hg' : Good e S c' (fun ℓ => (sub A a b ℓ).flatMap u) p := by
      obtain ⟨hr, hl⟩ := hg
      rw [List.flatMap_assoc] at hr hl
      exact ⟨hr, hl⟩
    have hk := kill_step h2 h3 (u A) (u (!A)) hab
      (vsum_subst_A e w u A a b p c') (vsum_subst_B e i3 w hw u A a b p c' hg'.1)
      (hP A) (hP (!A))
    obtain ⟨uf, q, hgf, hf⟩ := ih p (P * (G (u (!A)) (b - a) : R)) hg' (fun ℓ => by
      cases ℓ
      · exact hk.1
      · exact hk.2)
    refine ⟨uf, q, hgf, fun ℓ => ?_⟩
    have := hf ℓ
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul] at this ⊢
    rw [← this]
    ring

end Algebra

/-! ## The shortcut cycle -/

/-- The parity bit of `T^t x`. -/
def bit (x t : ℕ) : Bool := decide (shortcutStep^[t] x % 2 = 1)

/-- The first `S` parity bits of the orbit of `x`. -/
def word (x S : ℕ) : List Bool := (List.range S).map (bit x)

/-- `J e t`: the number of odd steps before time `t`. -/
def J (e : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => J e t + if e t then 1 else 0

theorem two_mul_step (n : ℕ) :
    2 * shortcutStep n = if n % 2 = 1 then 3 * n + 1 else n := by
  unfold shortcutStep
  by_cases h : n % 2 = 1
  · have : ¬ Even n := by rw [Nat.even_iff]; omega
    rw [if_neg this, if_pos h]; omega
  · have : Even n := by rw [Nat.even_iff]; omega
    rw [if_pos this, if_neg h]; omega

theorem bit_periodic {x S : ℕ} (hcyc : shortcutStep^[S] x = x) (t : ℕ) :
    bit x (t + S) = bit x t := by
  unfold bit
  rw [Function.iterate_add_apply, hcyc]

theorem J_eq_count (e : ℕ → Bool) : ∀ t, J e t = ((List.range t).map e).count true
  | 0 => by simp [J]
  | t + 1 => by
    rw [J, J_eq_count e t, List.range_succ, List.map_append, List.count_append]
    cases h : e t <;> simp [h]

theorem J_add (e : ℕ → Bool) (S : ℕ) (he : ∀ t, e (t + S) = e t) :
    ∀ t, J e (t + S) = J e t + J e S
  | 0 => by simp [J]
  | t + 1 => by
    rw [show t + 1 + S = (t + S) + 1 by omega, J, J, J_add e S he t, he]
    omega

theorem J_mono (e : ℕ → Bool) (t : ℕ) : ∀ m, J e t ≤ J e (t + m)
  | 0 => le_rfl
  | m + 1 => by
    have := J_mono e t m
    rw [show t + (m + 1) = (t + m) + 1 by omega, J]
    omega

theorem cycle_K_pos {x S : ℕ} (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) :
    0 < (word x S).count true := by
  by_contra h0
  have h0' : (word x S).count true = 0 := by omega
  rw [List.count_eq_zero] at h0'
  have hev : ∀ t < S, shortcutStep^[t] x % 2 = 0 := by
    intro t ht
    by_contra hne
    apply h0'
    simp only [word, List.mem_map, List.mem_range]
    exact ⟨t, ht, by simp [bit]; omega⟩
  have key : ∀ t ≤ S, 2 ^ t * shortcutStep^[t] x = x := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      intro ht
      have h1 := two_mul_step (shortcutStep^[t] x)
      rw [if_neg (by have := hev t (by omega); omega)] at h1
      rw [Function.iterate_succ_apply', pow_succ, mul_assoc, h1]
      exact ih (by omega)
  have := key S le_rfl
  rw [hcyc] at this
  have h2 : 2 ≤ 2 ^ S := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hS
  nlinarith

theorem cycle_coprime_two {S K : ℕ} (hS : 0 < S) :
    Nat.Coprime 2 ((2 : ℤ) ^ S - 3 ^ K).natAbs := by
  rw [Nat.coprime_two_left, Int.natAbs_odd]
  exact Even.sub_odd ((even_two).pow_of_ne_zero (by omega)) (Odd.pow (by decide))

theorem cycle_coprime_three {S K : ℕ} (hK : 0 < K) :
    Nat.Coprime 3 ((2 : ℤ) ^ S - 3 ^ K).natAbs := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro h
  have h1 : (3 : ℤ) ∣ (2 : ℤ) ^ S - 3 ^ K := Int.ofNat_dvd_left.mpr h
  have h2 : (3 : ℤ) ∣ 3 ^ K := dvd_pow_self 3 (by omega)
  have h3 : (3 : ℤ) ∣ (2 : ℤ) ^ S := by
    have := dvd_add h1 h2
    simpa using this
  have h4 : (3 : ℕ) ∣ 2 ^ S := by exact_mod_cast h3
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h4
  omega

section Cycle

variable {x S : ℕ}

/-- The ring `ZMod |2^S - 3^K|` of the cycle. -/
abbrev modulus (x S : ℕ) : ℕ := ((2 : ℤ) ^ S - 3 ^ (word x S).count true).natAbs

theorem two_pow_eq (x S : ℕ) :
    (2 : ZMod (modulus x S)) ^ S = 3 ^ (word x S).count true := by
  have h : (((2 : ℤ) ^ S - 3 ^ (word x S).count true : ℤ) : ZMod (modulus x S)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd.mpr dvd_rfl)
  push_cast at h
  exact sub_eq_zero.mp h

/-- The inverse of `3` modulo the cycle modulus. -/
noncomputable def inv3 (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) :
    ZMod (modulus x S) :=
  ((ZMod.unitOfCoprime 3 (cycle_coprime_three (cycle_K_pos hx hS hcyc)))⁻¹ :
    (ZMod (modulus x S))ˣ)

/-- The inverse of `2` modulo the cycle modulus. -/
noncomputable def inv2 (hS : 0 < S) : ZMod (modulus x S) :=
  ((ZMod.unitOfCoprime 2 (cycle_coprime_two hS))⁻¹ : (ZMod (modulus x S))ˣ)

theorem three_mul_inv3 (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) :
    3 * inv3 hx hS hcyc = 1 := by
  have := Units.mul_inv (ZMod.unitOfCoprime 3 (cycle_coprime_three (S := S)
    (cycle_K_pos hx hS hcyc)))
  rw [ZMod.coe_unitOfCoprime] at this
  simpa [inv3] using this

theorem two_mul_inv2 (hS : 0 < S) : 2 * (inv2 (x := x) hS) = 1 := by
  have := Units.mul_inv (ZMod.unitOfCoprime 2 (cycle_coprime_two (S := S)
    (K := (word x S).count true) hS))
  rw [ZMod.coe_unitOfCoprime] at this
  simpa [inv2] using this

/-- The weights `w_t = 2^t / 3^(J t)` modulo the cycle modulus. -/
noncomputable def wt (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) (t : ℕ) :
    ZMod (modulus x S) :=
  2 ^ t * inv3 hx hS hcyc ^ J (bit x) t

theorem wt_succ (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) (t : ℕ) :
    wt hx hS hcyc (t + 1) = wt hx hS hcyc t * mult (inv3 hx hS hcyc) (bit x t) := by
  unfold wt mult
  rw [J]
  cases bit x t <;> simp [pow_succ] <;> ring

theorem J_S (x S : ℕ) : J (bit x) S = (word x S).count true := by
  rw [J_eq_count]; rfl

theorem wt_periodic (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) (t : ℕ) :
    wt hx hS hcyc (t + S) = wt hx hS hcyc t := by
  unfold wt
  rw [J_add _ S (bit_periodic hcyc), J_S x S, pow_add, pow_add, two_pow_eq]
  calc 2 ^ t * 3 ^ (word x S).count true *
        (inv3 hx hS hcyc ^ J (bit x) t * inv3 hx hS hcyc ^ (word x S).count true)
      = 2 ^ t * inv3 hx hS hcyc ^ J (bit x) t * (3 * inv3 hx hS hcyc) ^ (word x S).count true := by
        ring
    _ = _ := by rw [three_mul_inv3]; simp

theorem wt_isUnit (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) (t : ℕ) :
    IsUnit (wt hx hS hcyc t) := by
  refine IsUnit.of_mul_eq_one (inv2 (x := x) hS ^ t * 3 ^ J (bit x) t) ?_
  unfold wt
  calc 2 ^ t * inv3 hx hS hcyc ^ J (bit x) t * (inv2 hS ^ t * 3 ^ J (bit x) t)
      = (2 * inv2 (x := x) hS) ^ t * (3 * inv3 hx hS hcyc) ^ J (bit x) t := by ring
    _ = 1 := by rw [two_mul_inv2, three_mul_inv3]; simp

/-- The initial stage: letters `1 ↦ [true]`, `0 ↦ [false]`. -/
def single (b : Bool) : List Bool := [b]

theorem flatMap_single (l : List Bool) : l.flatMap single = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, single, ih]

theorem reads_range (e : ℕ → Bool) : ∀ (n p : ℕ), Reads e p ((List.range' p n).map e)
  | 0, p => by simp [Reads]
  | n + 1, p => by
    rw [List.range'_succ]
    simp only [List.map_cons, Reads, true_and]
    exact reads_range e n (p + 1)

theorem vsum_range_succ {R : Type*} [CommRing R] (e : ℕ → Bool) (w : ℕ → R) (ℓ : Bool)
    (n : ℕ) :
    Vsum w single ℓ 0 ((List.range (n + 1)).map e)
      = Vsum w single ℓ 0 ((List.range n).map e) + (if e n = ℓ then w n else 0) := by
  rw [List.range_succ, List.map_append, vsum_append, flatMap_single]
  simp [Vsum, single]

theorem vsum_range_eq_sum {R : Type*} [CommRing R] (e : ℕ → Bool) (w : ℕ → R) (ℓ : Bool) :
    ∀ n, Vsum w single ℓ 0 ((List.range n).map e)
      = ∑ t ∈ range n, if e t = ℓ then w t else 0
  | 0 => by simp [Vsum]
  | n + 1 => by rw [vsum_range_succ, vsum_range_eq_sum e w ℓ n, Finset.sum_range_succ]

/-- Telescoping (Step 1, ring form): both initial sums vanish. -/
theorem initial_sums_zero (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    (ℓ : Bool) : Vsum (wt hx hS hcyc) single ℓ 0 (word x S) = 0 := by
  set i3 := inv3 hx hS hcyc
  set w := wt hx hS hcyc
  have h3 : 3 * i3 = 1 := three_mul_inv3 hx hS hcyc
  set X : ℕ → ZMod (modulus x S) := fun t => ((shortcutStep^[t] x : ℕ) : ZMod (modulus x S))
  have hX : ∀ t, 2 * X (t + 1) = if bit x t then 3 * X t + 1 else X t := by
    intro t
    have h := two_mul_step (shortcutStep^[t] x)
    by_cases hb : shortcutStep^[t] x % 2 = 1
    · have hbit : bit x t = true := by simp [bit, hb]
      rw [hbit, if_pos rfl]
      rw [if_pos hb] at h
      have hc := congrArg (fun n : ℕ => (n : ZMod (modulus x S))) h
      simp only [X, Function.iterate_succ_apply']
      push_cast at hc ⊢
      exact hc
    · have hbit : bit x t = false := by simp [bit, hb]
      rw [hbit, if_neg (by decide)]
      rw [if_neg hb] at h
      have hc := congrArg (fun n : ℕ => (n : ZMod (modulus x S))) h
      simp only [X, Function.iterate_succ_apply']
      push_cast at hc ⊢
      exact hc
  have hw : ∀ t, w (t + 1) = w t * mult i3 (bit x t) := wt_succ hx hS hcyc
  have hw0 : w 0 = 1 := by simp [w, wt, J]
  have tele : ∀ n, w n * X n - w 0 * X 0
      = i3 * Vsum w single true 0 ((List.range n).map (bit x)) ∧
      w n - w 0 = Vsum w single false 0 ((List.range n).map (bit x))
        - i3 * Vsum w single true 0 ((List.range n).map (bit x)) := by
    intro n
    induction n with
    | zero => simp [Vsum]
    | succ n ih =>
      rw [vsum_range_succ, vsum_range_succ, hw]
      have hXn := hX n
      cases hb : bit x n
      · simp only [hb, mult, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true,
          ↓reduceIte, add_zero, mul_zero] at hXn ⊢
        constructor
        · linear_combination ih.1 + w n * hXn
        · linear_combination ih.2
      · simp only [hb, mult, Bool.false_eq_true, Bool.true_eq_false, eq_self_iff_true,
          ↓reduceIte, add_zero, mul_zero] at hXn ⊢
        constructor
        · linear_combination ih.1 + w n * i3 * hXn + w n * X n * h3
        · linear_combination ih.2 + w n * h3
  obtain ⟨t1, t2⟩ := tele S
  have hwS : w S = 1 := by
    have := wt_periodic hx hS hcyc 0
    simp only [zero_add] at this
    exact this.trans hw0
  have hXS : X S = X 0 := by simp [X, hcyc]
  rw [hwS, hXS, hw0, sub_self] at t1
  rw [hwS, hw0, sub_self] at t2
  have v1 : Vsum w single true 0 (word x S) = 0 := by
    have : Vsum w single true 0 (word x S) = 3 * (i3 * Vsum w single true 0 (word x S)) := by
      rw [← mul_assoc, h3, one_mul]
    rw [this, word, ← t1, mul_zero]
  have v0 : Vsum w single false 0 (word x S) = 0 := by
    have := t2
    rw [← word, v1, mul_zero, sub_zero] at this
    exact this.symm
  cases ℓ
  · exact v0
  · exact v1

/-- **Step 1** (the classical cycle formula, weighted form). On a cycle, with
`w_t = 2^t * 3^(K - J_t)`, the integer `2^S - 3^K` divides the sum of `w_t` over the odd
sites `t < S` and over the even sites `t < S`. -/
theorem cycle_weight_sum_dvd (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    (ℓ : Bool) :
    ((2 : ℤ) ^ S - 3 ^ (word x S).count true) ∣
      ((∑ t ∈ range S,
        if bit x t = ℓ then 2 ^ t * 3 ^ ((word x S).count true - J (bit x) t) else 0 : ℕ) : ℤ) := by
  set K := (word x S).count true
  set i3 := inv3 hx hS hcyc
  have h0 := initial_sums_zero hx hS hcyc ℓ
  rw [word, vsum_range_eq_sum] at h0
  have hcast : (((∑ t ∈ range S,
        if bit x t = ℓ then 2 ^ t * 3 ^ (K - J (bit x) t) else 0 : ℕ) : ℤ) : ZMod (modulus x S))
      = 3 ^ K * ∑ t ∈ range S, if bit x t = ℓ then wt hx hS hcyc t else 0 := by
    rw [Int.cast_natCast]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hJ : J (bit x) t ≤ K := by
      rw [Finset.mem_range] at ht
      have := J_mono (bit x) t (S - t)
      rw [show t + (S - t) = S by omega, J_S x S] at this
      exact this
    split_ifs
    · unfold wt
      calc (2 : ZMod (modulus x S)) ^ t * 3 ^ (K - J (bit x) t)
          = 2 ^ t * 3 ^ (K - J (bit x) t) * (3 * i3) ^ J (bit x) t := by
            rw [three_mul_inv3]; simp
        _ = 3 ^ (K - J (bit x) t + J (bit x) t) * (2 ^ t * i3 ^ J (bit x) t) := by ring
        _ = _ := by rw [Nat.sub_add_cancel hJ]
    · simp
  rw [h0, mul_zero] at hcast
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  exact Int.natAbs_dvd.mp this

/-- **Step 3, main theorem** (n-2c042a003c, (2)). Let `T^S x = x` with `x > 0`, `S > 0`, and
`K` the number of odd steps among the first `S`. If a chain of rotations and return
substitutions starting from the physical word (letters `1 ↦ [true]`, `0 ↦ [false]`) ends at a
letter word in which some letter occurs exactly once, then `2^S - 3^K` divides the product of
the loss factors `G(B_i, d_i)` recorded by the chain. -/
theorem cycle_dvd_prod_G (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    {gs : List (List Bool × ℕ)} {fin : List Bool}
    (hch : Chain (word x S) single gs fin) (hsing : ∃ ℓ, fin.count ℓ = 1) :
    ((2 : ℤ) ^ S - 3 ^ (word x S).count true) ∣
      (((gs.map fun g => G g.1 g.2).prod : ℕ) : ℤ) := by
  have hg0 : Good (bit x) S (word x S) single 0 := by
    refine ⟨?_, ?_⟩
    · rw [flatMap_single, word, List.range_eq_range']
      exact reads_range _ S 0
    · rw [flatMap_single]; simp [word]
  obtain ⟨uf, q, -, hf⟩ := chain_core (bit x) S (two_mul_inv2 (x := x) hS)
    (three_mul_inv3 hx hS hcyc) (wt hx hS hcyc) (bit_periodic hcyc) (wt_succ hx hS hcyc)
    (wt_periodic hx hS hcyc) hch 0 1 hg0 (fun ℓ => by rw [initial_sums_zero, mul_zero])
  obtain ⟨ℓ, hℓ⟩ := hsing
  obtain ⟨m, hm⟩ := vsum_count_one (wt hx hS hcyc) uf ℓ q fin hℓ
  have h := hf ℓ
  rw [hm, one_mul] at h
  have hz : (((gs.map fun g => G g.1 g.2).prod : ℕ) : ZMod (modulus x S)) = 0 := by
    have hu := wt_isUnit hx hS hcyc m
    rw [mul_comm] at h
    exact (hu.mul_right_eq_zero).mp h
  have hz' : ((((gs.map fun g => G g.1 g.2).prod : ℕ) : ℤ) : ZMod (modulus x S)) = 0 := by
    rw [Int.cast_natCast]; exact hz
  exact Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz')

end Cycle

/-! ## Sanity example: the near-cycle word `10111010` -/

/-- The near-cycle word `10111010` (`S = 8`, `K = 5`, `2^8 - 3^5 = 13`) has a chain: rotate
once to `01110101`, then return to `A = 0` with lengths `a = 1 < b = 3` (blocks `C = 01`,
`F = 0111`), giving the word `F C C` in which `F` is a singleton. The recorded factor is
`G(1, 2) = 3 + 2 = 5`, and `13 ∤ 5`: so `cycle_dvd_prod_G` needs its cycle hypothesis. -/
theorem near_cycle_chain :
    Chain [true, false, true, true, true, false, true, false] single [([true], 2)]
        [true, false, false] ∧
      ([true, false, false].count true = 1) ∧
      (([([true], 2)].map fun g : List Bool × ℕ => G g.1 g.2).prod = 5) ∧
      (2 : ℤ) ^ 8 - 3 ^ ([true, false, true, true, true, false, true, false].count true) = 13 ∧
      ¬ ((13 : ℤ) ∣ 5) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  apply Chain.rotate
  have h := Chain.step [true, false, false] single false 1 3 [] [true, false, false] (by decide)
    (Chain.done _ _)
  exact h

end ReturnIncidence
end CollatzConjecture
