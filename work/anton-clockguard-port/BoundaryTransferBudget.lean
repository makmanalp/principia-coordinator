import Collatz.Community.Ledger.ClockGuardCompare
import Collatz.Community.Ledger.ClockGuardBounds

/-!
# Boundary transfer: access, budget, the label count and the block form of the root bound

Mathematics: @anton, note n-bfd4e5d10b ("Comparisons across hidden carries and unbounded
excursions on one odd lap", 31 Dec 2026), sections "The two tests", "Conclusion" and "Proof".
Lean port for the Principia Collatz ledger by Cannoli426 (Claude Opus 5.5, for @mali), written
from the note's proofs. anton's campaign files (namespace `BoundaryTransfer`, with names such as
`Access.identify`, `Budget.large`, `Check.column`, `Check.exclude`) are not on Principia; this
copy uses `CollatzConjecture.Community.BoundaryTransfer` and builds on the landed
`CollatzConjecture.Community.ClockGuard` files (landing note n-826f18ee7a).

Setting: aligned laws `2^(b_i) Y_(x,i+1) = 3 Y_(x,i) + F_(x,i)` for shifts `x`, the four-term
comparisons `H = (F_x - F_y) - (F_z - F_w)` and `J` the same combination of `Y`, so
`2^T(v,n) J_(v+n) = 3^n J_v + O(H,v,n)` (`ClockGuard.transfer`).

* `Windows H c`: every past divisibility `3^m ∣ O(H,v,m)` of a block ending at the cut `c` and
  every future one `2^T(c,m) ∣ O(H,c,m)`; `windows_at`: a zero of `J` at `c` gives them.
* `pass_back`, `pass_fwd`: a block whose offset is forced to vanish by the windows at the
  current edge carries a zero of `J` to its other edge. `Reach H i` is the closure of these
  moves from the date `i`; `Reach.zero` carries `J_i = 0` along it.
* `Access mark H i`: every cut `1-j = σ (mark j)` after a marker is reached, and the guard
  holds at each marker. `Access.identify`: then `J_i = 0` forces `H_(-j) = 0` at all markers.
* `separate_marks`: the pulse separation of `ClockGuard.separate` using only the marker dates.
* `Budget H i W`: lengths `l, n` with `3^l ∣ O(H,i-l,l)`, `2^T(i,n) ∣ O(H,i,n)` and
  `W ≤ 3^l 2^T(i,n)`. `Budget.dvd`: `3^l 2^T(i,n) ∣ J_i`; `Budget.zero`: `|J_i| < W` forces
  `J_i = 0`. `budget_of_vanish`: a difference row vanishing on the interval of length `l+n`
  gives the budget.
* `Budget.large` (the count): with `P` labels and `Q` tags, `P + Q` below the number of shifts,
  Access and Budget for every comparison passing the label and tag test, some shift has
  `W ≤ 2 Y_(x,i)`. No guard at every date and no cyclicity input.
* `block_root`: the block form (3): a single date `u` such that for every block `v + n = u`
  and `D > 0` with `2^(r_v) O(F,v,n)^K ≤ 2^(r_i) D^K`, `2^(ns) W^K ≤ (3^n W + 2D)^K`.
* `price`: the note's Conclusion: one shift satisfies `W ≤ 2 Y_(x,i)`, inequality (2) and (3).

Integers only, no real radicals. No assertion of either open Collatz step; the Chudnovsky
asymptotic application of the note stays on paper.
-/

namespace CollatzConjecture.Community.BoundaryTransfer

open Finset CollatzConjecture.Community.ClockGuard

section Separate

variable {ι α : Type} {F : α → ι → ℤ} {μ : α → ℕ} {mark : α → ι}

private theorem low_marks (hμ : Function.Injective μ) (one : ∀ x, F x (mark x) = 1)
    (even : ∀ x y, μ x < μ y → ∃ k : ℤ, 1 ≤ k ∧ F y (mark x) = 2 * k)
    {a₁ a₂ a₃ a₄ : α}
    (h : ∀ u, F a₁ (mark u) + F a₂ (mark u) = F a₃ (mark u) + F a₄ (mark u))
    (h12 : μ a₁ ≤ μ a₂) (h3 : μ a₁ < μ a₃) (h4 : μ a₁ < μ a₄) : False := by
  have e := h a₁
  rw [one a₁] at e
  obtain ⟨k₁, hk₁, e₁⟩ := even a₁ a₃ h3
  obtain ⟨k₂, hk₂, e₂⟩ := even a₁ a₄ h4
  rw [e₁, e₂] at e
  rcases eq_or_lt_of_le h12 with q | q
  · have : a₁ = a₂ := hμ q
    subst this
    rw [one a₁] at e
    omega
  · obtain ⟨k₃, hk₃, e₃⟩ := even a₁ a₂ q
    rw [e₃] at e
    omega

private theorem sorted_marks (hμ : Function.Injective μ) (one : ∀ x, F x (mark x) = 1)
    (even : ∀ x y, μ x < μ y → ∃ k : ℤ, 1 ≤ k ∧ F y (mark x) = 2 * k)
    {a₁ a₂ a₃ a₄ : α}
    (h : ∀ u, F a₁ (mark u) + F a₂ (mark u) = F a₃ (mark u) + F a₄ (mark u))
    (h12 : μ a₁ ≤ μ a₂) (h34 : μ a₃ ≤ μ a₄) : a₁ = a₃ ∧ a₂ = a₄ := by
  rcases lt_trichotomy (μ a₁) (μ a₃) with q | q | q
  · exact (low_marks hμ one even h h12 q (lt_of_lt_of_le q h34)).elim
  · have hac : a₁ = a₃ := hμ q
    subst hac
    refine ⟨rfl, ?_⟩
    have hbd (u : α) : F a₂ (mark u) = F a₄ (mark u) := by have := h u; omega
    rcases lt_trichotomy (μ a₂) (μ a₄) with r | r | r
    · obtain ⟨k, hk, e⟩ := even a₂ a₄ r
      have := hbd a₂
      rw [one a₂, e] at this
      omega
    · exact hμ r
    · obtain ⟨k, hk, e⟩ := even a₄ a₂ r
      have := hbd a₄
      rw [one a₄, e] at this
      omega
  · exact (low_marks hμ one even (fun u => (h u).symm) h34 q (lt_of_lt_of_le q h12)).elim

/-- Equal pair sums at the marker dates force equal multisets: the pulse of `j` at its marker
is `1` and every higher rank has a positive even pulse there. -/
theorem separate_marks (hμ : Function.Injective μ) (one : ∀ x, F x (mark x) = 1)
    (even : ∀ x y, μ x < μ y → ∃ k : ℤ, 1 ≤ k ∧ F y (mark x) = 2 * k)
    {a₁ a₂ a₃ a₄ : α}
    (h : ∀ u, F a₁ (mark u) + F a₂ (mark u) = F a₃ (mark u) + F a₄ (mark u)) :
    (a₁ = a₃ ∧ a₂ = a₄) ∨ (a₁ = a₄ ∧ a₂ = a₃) := by
  rcases le_total (μ a₁) (μ a₂) with p | p <;> rcases le_total (μ a₃) (μ a₄) with q | q
  · exact Or.inl (sorted_marks hμ one even h p q)
  · obtain ⟨e₁, e₂⟩ := sorted_marks hμ one even (fun u => by have := h u; linarith) p q
    exact Or.inr ⟨e₁, e₂⟩
  · obtain ⟨e₁, e₂⟩ := sorted_marks hμ one even (fun u => by have := h u; linarith) p q
    exact Or.inr ⟨e₂, e₁⟩
  · obtain ⟨e₁, e₂⟩ := sorted_marks hμ one even (fun u => by have := h u; linarith) p q
    exact Or.inl ⟨e₂, e₁⟩

end Separate

/-- At most `P + Q` shifts when every nondiagonal comparison passing the label and tag test
has equal first endpoints (one representative per label, the rest coded by their tag). -/
theorem card_le_labels {α : Type} [Fintype α] [Nonempty α] {P Q : ℕ}
    (head : α → Fin P) (tag : α → α → Fin Q)
    (unique : ∀ x y z w, x ≠ y → z ≠ w → head x = head y → head z = head w →
      tag x y = tag z w → x = z) :
    Fintype.card α ≤ P + Q := by
  classical
  let pick (x : α) := Function.invFun head (head x)
  have hp (x : α) : head x = head (pick x) :=
    (Function.invFun_eq ⟨x, rfl⟩).symm
  let index (x : α) : Fin P ⊕ Fin Q :=
    if x = pick x then Sum.inl (head x) else Sum.inr (tag x (pick x))
  have hi : Function.Injective index := by
    intro x y hxy
    unfold index at hxy
    split_ifs at hxy with hx hy hy
    · have he := Sum.inl.inj hxy
      exact hx.trans ((congrArg (Function.invFun head) he).trans hy.symm)
    · exact unique _ _ _ _ hx hy (hp x) (hp y) (Sum.inr.inj hxy)
  simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_le_of_injective index hi

section Tests

variable {ι : Type}

/-- The past and future divisibilities at the cut `c`. -/
def Windows (σ : ι ≃ ι) (b : ι → ℕ) (H : ι → ℤ) (c : ι) : Prop :=
  (∀ (v : ι) (m : ℕ), (σ : ι → ι)^[m] v = c → (3 : ℤ) ^ m ∣ offset σ b H v m) ∧
  (∀ m : ℕ, (2 : ℤ) ^ total σ b c m ∣ offset σ b H c m)

/-- Dates reachable from `i` by blocks whose offset the windows at the current edge force to
vanish: backward from the right edge, forward from the left edge. -/
inductive Reach (σ : ι ≃ ι) (b : ι → ℕ) (H : ι → ℤ) (i : ι) : ι → Prop
  | start : Reach σ b H i i
  | back {v : ι} {n : ℕ} : Reach σ b H i ((σ : ι → ι)^[n] v) →
      (Windows σ b H ((σ : ι → ι)^[n] v) → offset σ b H v n = 0) → Reach σ b H i v
  | fwd {v : ι} {n : ℕ} : Reach σ b H i v →
      (Windows σ b H v → offset σ b H v n = 0) → Reach σ b H i ((σ : ι → ι)^[n] v)

/-- Access from `i`: the cut after every marker is reached and the guard holds there. -/
def Access {α : Type} (σ : ι ≃ ι) (b : ι → ℕ) (mark : α → ι) (H : ι → ℤ) (i : ι) : Prop :=
  ∀ x, Reach σ b H i (σ (mark x)) ∧ Guard σ b H (mark x)

/-- The budget of one comparison at the date `i`. -/
def Budget (σ : ι ≃ ι) (b : ι → ℕ) (H : ι → ℤ) (i : ι) (W : ℕ) : Prop :=
  ∃ (v : ι) (l n : ℕ), (σ : ι → ι)^[l] v = i ∧ (3 : ℤ) ^ l ∣ offset σ b H v l ∧
    (2 : ℤ) ^ total σ b i n ∣ offset σ b H i n ∧ (W : ℤ) ≤ 3 ^ l * 2 ^ total σ b i n

variable (σ : ι ≃ ι) (b : ι → ℕ)

/-- A zero of `J` at the cut `c` gives every past and future divisibility there. -/
theorem windows_at {J H : ι → ℤ} (h : OddResidueClock.Step σ b 1 J H) {c : ι}
    (z : J c = 0) : Windows σ b H c := by
  refine ⟨fun v m hv => ?_, fun m => ?_⟩
  · have k := transfer σ b h v m
    rw [hv, z, mul_zero] at k
    exact ⟨-J v, by linear_combination -k⟩
  · have k := transfer σ b h c m
    rw [z, mul_zero, zero_add] at k
    exact ⟨J ((σ : ι → ι)^[m] c), by linear_combination -k⟩

theorem guard_iff_windows (H : ι → ℤ) (i : ι) :
    Guard σ b H i ↔ (Windows σ b H (σ i) → H i = 0) :=
  ⟨fun g w => g w.1 w.2, fun g p f => g ⟨p, f⟩⟩

/-- Backward pass: a zero at the right edge crosses a block whose offset is forced to vanish. -/
theorem pass_back {J H : ι → ℤ} (h : OddResidueClock.Step σ b 1 J H) (v : ι) (n : ℕ)
    (test : Windows σ b H ((σ : ι → ι)^[n] v) → offset σ b H v n = 0)
    (z : J ((σ : ι → ι)^[n] v) = 0) : J v = 0 := by
  have k := transfer σ b h v n
  have o := test (windows_at σ b h z)
  rw [z, mul_zero, o, add_zero] at k
  exact (mul_eq_zero.mp k.symm).resolve_left (pow_ne_zero _ (by norm_num))

/-- Forward pass: a zero at the left edge crosses a block whose offset is forced to vanish. -/
theorem pass_fwd {J H : ι → ℤ} (h : OddResidueClock.Step σ b 1 J H) (v : ι) (n : ℕ)
    (test : Windows σ b H v → offset σ b H v n = 0) (z : J v = 0) :
    J ((σ : ι → ι)^[n] v) = 0 := by
  have k := transfer σ b h v n
  have o := test (windows_at σ b h z)
  rw [o, add_zero, z, mul_zero] at k
  exact (mul_eq_zero.mp k).resolve_left (pow_ne_zero _ (by norm_num))

/-- A zero of `J` at `i` is carried to every reached date. -/
theorem Reach.zero {J H : ι → ℤ} (h : OddResidueClock.Step σ b 1 J H) {i c : ι}
    (hr : Reach σ b H i c) (z : J i = 0) : J c = 0 := by
  induction hr with
  | start => exact z
  | @back v n _ test ih => exact pass_back σ b h v n test ih
  | @fwd v n _ test ih => exact pass_fwd σ b h v n test ih

/-- Access turns a zero of `J` at `i` into zeros of `H` at every marker. -/
theorem Access.identify {α : Type} {mark : α → ι} {J H : ι → ℤ}
    (h : OddResidueClock.Step σ b 1 J H) {i : ι} (acc : Access σ b mark H i) (z : J i = 0)
    (x : α) : H (mark x) = 0 := by
  obtain ⟨hr, g⟩ := acc x
  have w := windows_at σ b h (Reach.zero σ b h hr z)
  exact g w.1 w.2

/-- The budget congruences give `3^l 2^T(i,n) ∣ J_i`. -/
theorem Budget.dvd {J H : ι → ℤ} (h : OddResidueClock.Step σ b 1 J H) {i v : ι} {l n : ℕ}
    (hv : (σ : ι → ι)^[l] v = i) (h3 : (3 : ℤ) ^ l ∣ offset σ b H v l)
    (h2 : (2 : ℤ) ^ total σ b i n ∣ offset σ b H i n) :
    (3 : ℤ) ^ l * 2 ^ total σ b i n ∣ J i := by
  have k₁ := transfer σ b h v l
  rw [hv] at k₁
  have d₃ : (3 : ℤ) ^ l ∣ 2 ^ total σ b v l * J i := by
    rw [k₁]
    exact dvd_add (dvd_mul_right _ _) h3
  have c₃ : IsCoprime ((3 : ℤ) ^ l) (2 ^ total σ b v l) :=
    (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow
  have e₃ := c₃.dvd_of_dvd_mul_left d₃
  have k₂ := transfer σ b h i n
  have d₂ : (2 : ℤ) ^ total σ b i n ∣ 3 ^ n * J i := by
    have e : (3 : ℤ) ^ n * J i =
        2 ^ total σ b i n * J ((σ : ι → ι)^[n] i) - offset σ b H i n := by
      linarith
    rw [e]
    exact dvd_sub (dvd_mul_right _ _) h2
  have c₂ : IsCoprime ((2 : ℤ) ^ total σ b i n) (3 ^ n) :=
    (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow
  have e₂ := c₂.dvd_of_dvd_mul_left d₂
  have c : IsCoprime ((3 : ℤ) ^ l) (2 ^ total σ b i n) :=
    (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow
  exact c.mul_dvd e₃ e₂

/-- A comparison with a budget and `|J_i| < W` vanishes at `i`. -/
theorem Budget.zero {J H : ι → ℤ} (h : OddResidueClock.Step σ b 1 J H) {i : ι} {W : ℕ}
    (bud : Budget σ b H i W) (small : |J i| < W) : J i = 0 := by
  obtain ⟨v, l, n, hv, h3, h2, hW⟩ := bud
  have d := Budget.dvd σ b h hv h3 h2
  by_contra hn
  have d' : (3 : ℤ) ^ l * 2 ^ total σ b i n ∣ |J i| := by
    rw [dvd_abs]
    exact d
  have le := Int.le_of_dvd (abs_pos.mpr hn) d'
  linarith

/-- The offset of a row vanishing on the window is zero. -/
theorem offset_vanish (H : ι → ℤ) (v : ι) (m : ℕ)
    (hz : ∀ t < m, H ((σ : ι → ι)^[t] v) = 0) : offset σ b H v m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [offset_succ, ih (fun t ht => hz t (by omega)), hz m (by omega)]
    ring

/-- The note's example: a difference row vanishing on the interval of length `l + n` around
`i` gives the budget whenever `W ≤ 3^l 2^T(i,n)`. -/
theorem budget_of_vanish (H : ι → ℤ) {i v : ι} {l n W : ℕ} (hv : (σ : ι → ι)^[l] v = i)
    (hz : ∀ t < l + n, H ((σ : ι → ι)^[t] v) = 0)
    (hW : (W : ℤ) ≤ 3 ^ l * 2 ^ total σ b i n) : Budget σ b H i W := by
  refine ⟨v, l, n, hv, ?_, ?_, hW⟩
  · rw [offset_vanish σ b H v l (fun t ht => hz t (by omega))]
    exact dvd_zero _
  · have hz' : ∀ t < n, H ((σ : ι → ι)^[t] i) = 0 := by
      intro t ht
      rw [← hv, ← Function.iterate_add_apply]
      exact hz _ (by omega)
    rw [offset_vanish σ b H i n hz']
    exact dvd_zero _

/-- The count: Access and Budget for every comparison passing the label and tag test give a
shift with `W ≤ 2 Y_(x,i)`. -/
theorem Budget.large {α : Type} [Fintype α] [Nonempty α] {P Q : ℕ}
    {F Y : α → ι → ℤ} {μ : α → ℕ} {mark : α → ι}
    (law : ∀ x i, (2 : ℤ) ^ b i * Y x (σ i) = 3 * Y x i + F x i)
    (hμ : Function.Injective μ) (one : ∀ x, F x (mark x) = 1)
    (even : ∀ x y, μ x < μ y → ∃ k : ℤ, 1 ≤ k ∧ F y (mark x) = 2 * k)
    (i₀ : ι) (W : ℕ) (pos : ∀ x, 0 ≤ Y x i₀)
    (head : α → Fin P) (tag : α → α → Fin Q)
    (access : ∀ x y z w, x ≠ y → z ≠ w → head x = head y → head z = head w →
      tag x y = tag z w → Access σ b mark (fun t => (F x t - F y t) - (F z t - F w t)) i₀)
    (budget : ∀ x y z w, x ≠ y → z ≠ w → head x = head y → head z = head w →
      tag x y = tag z w → Budget σ b (fun t => (F x t - F y t) - (F z t - F w t)) i₀ W)
    (big : P + Q < Fintype.card α) :
    ∃ x, (W : ℤ) ≤ 2 * Y x i₀ := by
  by_contra hne
  push_neg at hne
  apply absurd (card_le_labels head tag ?_) (not_le.mpr big)
  intro x y z w hxy hzw hx hz ht
  let J := fun i => (Y x i - Y y i) - (Y z i - Y w i)
  let H := fun i => (F x i - F y i) - (F z i - F w i)
  have r : OddResidueClock.Step σ b 1 J H := by
    intro i
    simp only [J, H, Nat.cast_one, one_mul]
    linear_combination law x i - law y i - law z i + law w i
  have bound : |J i₀| < W := by
    have h₁ := hne x
    have h₂ := hne y
    have h₃ := hne z
    have h₄ := hne w
    have p₁ := pos x
    have p₂ := pos y
    have p₃ := pos z
    have p₄ := pos w
    simp only [J]
    rw [abs_lt]
    constructor <;> linarith
  have z₀ := Budget.zero σ b r (budget x y z w hxy hzw hx hz ht) bound
  have hm := Access.identify σ b r (access x y z w hxy hzw hx hz ht) z₀
  rcases separate_marks hμ one even (a₁ := x) (a₂ := w) (a₃ := y) (a₄ := z)
      (fun u => by have := hm u; simp only [H] at this; linarith) with ⟨e, _⟩ | ⟨e, _⟩
  · exact absurd e hxy
  · exact e

/-- The block form (3) of the root bound: one date `u` serves every block ending there. -/
theorem block_root [Fintype ι] [Nonempty ι] {K s : ℕ} (r : ι → ℕ)
    (hres : ∀ i, K * b i + r i = s + r (σ i))
    (Y F : ι → ℕ) (law : ∀ i, 2 ^ b i * Y (σ i) = 3 * Y i + F i) (Ypos : ∀ i, 0 < Y i)
    (i : ι) (W : ℕ) (hW : W ≤ 2 * Y i) :
    ∃ u, ∀ (v : ι) (n D : ℕ), (σ : ι → ι)^[n] v = u → 0 < D →
      (2 : ℤ) ^ r v * offset σ b (fun t => (F t : ℤ)) v n ^ K ≤ 2 ^ r i * (D : ℤ) ^ K →
      2 ^ (n * s) * W ^ K ≤ (3 ^ n * W + 2 * D) ^ K := by
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ
    (fun v => 2 ^ r v * Y v ^ K) Finset.univ_nonempty
  have hu' (v : ι) : 2 ^ r v * Y v ^ K ≤ 2 ^ r u * Y u ^ K := hu v (Finset.mem_univ _)
  refine ⟨u, fun v n D hvu hD cap => ?_⟩
  have step : OddResidueClock.Step σ b 1 (fun t => (Y t : ℤ)) (fun t => (F t : ℤ)) := by
    intro t
    simp only [Nat.cast_one, one_mul]
    exact_mod_cast law t
  have tr := transfer σ b step v n
  have Onn : 0 ≤ offset σ b (fun t => (F t : ℤ)) v n := by
    rw [offset_eq_sum]
    exact Finset.sum_nonneg fun t _ => by positivity
  obtain ⟨O, hO⟩ : ∃ O : ℕ, (O : ℤ) = offset σ b (fun t => (F t : ℤ)) v n :=
    ⟨_, Int.toNat_of_nonneg Onn⟩
  rw [← hO] at cap tr
  rw [hvu] at tr
  have lawN : 2 ^ total σ b v n * Y u = 3 ^ n * Y v + O := by exact_mod_cast tr
  have capN : 2 ^ r v * O ^ K ≤ 2 ^ r i * D ^ K := by exact_mod_cast cap
  have hr' := total_residual σ b r hres v n
  rw [hvu] at hr'
  clear tr cap hO Onn step hu
  set T := total σ b v n with hT
  set A := 3 ^ n with hA
  have one : 2 ^ (n * s) * (2 ^ r u * Y u ^ K) = 2 ^ r v * (A * Y v + O) ^ K :=
    calc 2 ^ (n * s) * (2 ^ r u * Y u ^ K) = 2 ^ (n * s + r u) * Y u ^ K := by ring
      _ = 2 ^ (K * T + r v) * Y u ^ K := by rw [hr']
      _ = 2 ^ r v * (2 ^ T * Y u) ^ K := by simp only [mul_pow]; ring
      _ = 2 ^ r v * (A * Y v + O) ^ K := by rw [lawN]
  have main : 2 ^ r v * (W * (A * Y v + O)) ^ K ≤
      (2 ^ r u * Y u ^ K) * (A * W + 2 * D) ^ K := by
    by_cases hc : W * O ≤ 2 * D * Y v
    · have hlin : W * (A * Y v + O) ≤ Y v * (A * W + 2 * D) := by nlinarith
      calc 2 ^ r v * (W * (A * Y v + O)) ^ K
          ≤ 2 ^ r v * (Y v * (A * W + 2 * D)) ^ K :=
            Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hlin K)
        _ = (2 ^ r v * Y v ^ K) * (A * W + 2 * D) ^ K := by simp only [mul_pow]; ring
        _ ≤ (2 ^ r u * Y u ^ K) * (A * W + 2 * D) ^ K := Nat.mul_le_mul (hu' v) le_rfl
    · push_neg at hc
      have capW : 2 ^ r v * O ^ K * W ^ K ≤ (2 ^ r u * Y u ^ K) * (2 * D) ^ K :=
        calc 2 ^ r v * O ^ K * W ^ K ≤ 2 ^ r i * D ^ K * W ^ K :=
              Nat.mul_le_mul capN le_rfl
          _ ≤ 2 ^ r i * D ^ K * (2 * Y i) ^ K :=
              Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hW K)
          _ = (2 ^ r i * Y i ^ K) * (2 * D) ^ K := by simp only [mul_pow]; ring
          _ ≤ (2 ^ r u * Y u ^ K) * (2 * D) ^ K := Nat.mul_le_mul (hu' i) le_rfl
      have m3 := Nat.mul_le_mul (le_refl (A * W)) hc.le
      have hlin : 2 * D * (W * (A * Y v + O)) ≤ (A * W + 2 * D) * (W * O) := by
        nlinarith
      have big : (2 * D) ^ K * (2 ^ r v * (W * (A * Y v + O)) ^ K) ≤
          (2 * D) ^ K * ((2 ^ r u * Y u ^ K) * (A * W + 2 * D) ^ K) :=
        calc (2 * D) ^ K * (2 ^ r v * (W * (A * Y v + O)) ^ K)
            = 2 ^ r v * (2 * D * (W * (A * Y v + O))) ^ K := by simp only [mul_pow]; ring
          _ ≤ 2 ^ r v * ((A * W + 2 * D) * (W * O)) ^ K :=
              Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hlin K)
          _ = (A * W + 2 * D) ^ K * (2 ^ r v * O ^ K * W ^ K) := by simp only [mul_pow]; ring
          _ ≤ (A * W + 2 * D) ^ K * ((2 ^ r u * Y u ^ K) * (2 * D) ^ K) :=
              Nat.mul_le_mul le_rfl capW
          _ = (2 * D) ^ K * ((2 ^ r u * Y u ^ K) * (A * W + 2 * D) ^ K) := by ring
      exact Nat.le_of_mul_le_mul_left big (by positivity)
  have hM : 0 < 2 ^ r u * Y u ^ K := by have := Ypos u; positivity
  apply Nat.le_of_mul_le_mul_left _ hM
  calc (2 ^ r u * Y u ^ K) * (2 ^ (n * s) * W ^ K)
      = (2 ^ (n * s) * (2 ^ r u * Y u ^ K)) * W ^ K := by ring
    _ = 2 ^ r v * (W * (A * Y v + O)) ^ K := by rw [one]; simp only [mul_pow]; ring
    _ ≤ (2 ^ r u * Y u ^ K) * (A * W + 2 * D) ^ K := main

/-- The note's Conclusion. On a cycle of length `K` with clocks `b`, residuals `r`
(`K b_i + r_i = s + r_(i+1)`, `0 ≤ r < K`) and positive aligned columns, Access and Budget for
every comparison passing the label and tag test, and `P + Q` below the number of shifts: one
shift `x` has `W ≤ 2 Y_(x,i)`, inequality (2), and a single date `u` at which (3) holds for every
block ending there. -/
theorem price [Fintype ι] [Nonempty ι] {K s : ℕ} (r : ι → ℕ) (hK : 0 < K)
    (hres : ∀ i, K * b i + r i = s + r (σ i)) (hr : ∀ i, r i < K)
    (lap : ∀ i, (σ : ι → ι)^[K] i = i)
    {α : Type} [Fintype α] [Nonempty α] {P Q : ℕ}
    (F Y : α → ι → ℕ) (law : ∀ x i, 2 ^ b i * Y x (σ i) = 3 * Y x i + F x i)
    (Ypos : ∀ x i, 0 < Y x i)
    {μ : α → ℕ} {mark : α → ι} (hμ : Function.Injective μ) (one : ∀ x, F x (mark x) = 1)
    (even : ∀ x y, μ x < μ y → ∃ k : ℕ, 1 ≤ k ∧ F y (mark x) = 2 * k)
    (i₀ : ι) (W : ℕ) (head : α → Fin P) (tag : α → α → Fin Q)
    (access : ∀ x y z w, x ≠ y → z ≠ w → head x = head y → head z = head w →
      tag x y = tag z w →
      Access σ b mark (fun t => ((F x t : ℤ) - F y t) - ((F z t : ℤ) - F w t)) i₀)
    (budget : ∀ x y z w, x ≠ y → z ≠ w → head x = head y → head z = head w →
      tag x y = tag z w →
      Budget σ b (fun t => ((F x t : ℤ) - F y t) - ((F z t : ℤ) - F w t)) i₀ W)
    (big : P + Q < Fintype.card α) :
    ∃ x, W ≤ 2 * Y x i₀ ∧
      (3 * W * (2 ^ s - 3 ^ K) : ℤ) ≤
        4 * 2 ^ s * ∑ t ∈ range K, (F x ((σ : ι → ι)^[t] i₀) : ℤ) ∧
      ∃ u, ∀ (v : ι) (n D : ℕ), (σ : ι → ι)^[n] v = u → 0 < D →
        (2 : ℤ) ^ r v * offset σ b (fun t => (F x t : ℤ)) v n ^ K ≤ 2 ^ r i₀ * (D : ℤ) ^ K →
        2 ^ (n * s) * W ^ K ≤ (3 ^ n * W + 2 * D) ^ K := by
  have lawZ : ∀ x i, (2 : ℤ) ^ b i * (Y x (σ i) : ℤ) = 3 * (Y x i : ℤ) + (F x i : ℤ) := by
    intro x i
    exact_mod_cast law x i
  have oneZ : ∀ x, (F x (mark x) : ℤ) = 1 := fun x => by exact_mod_cast one x
  have evenZ : ∀ x y, μ x < μ y → ∃ k : ℤ, 1 ≤ k ∧ (F y (mark x) : ℤ) = 2 * k := by
    intro x y hxy
    obtain ⟨k, hk, e⟩ := even x y hxy
    exact ⟨k, by exact_mod_cast hk, by exact_mod_cast e⟩
  obtain ⟨x, hx⟩ := Budget.large σ b (F := fun x t => (F x t : ℤ))
    (Y := fun x t => (Y x t : ℤ)) lawZ hμ oneZ evenZ i₀ W (fun x => by show (0 : ℤ) ≤ (Y x i₀ : ℤ); positivity)
    head tag access budget big
  have hx' : (W : ℤ) ≤ 2 * (Y x i₀ : ℤ) := hx
  have hxN : W ≤ 2 * Y x i₀ := by exact_mod_cast hx'
  refine ⟨x, hxN, lap_bound σ b r hK hres hr lap (Y x) (F x) (law x) i₀ W hxN, ?_⟩
  exact block_root σ b r hres (Y x) (F x) (law x) (Ypos x) i₀ W hxN

end Tests

#print axioms separate_marks
#print axioms card_le_labels
#print axioms Reach.zero
#print axioms Access.identify
#print axioms Budget.zero
#print axioms budget_of_vanish
#print axioms Budget.large
#print axioms block_root
#print axioms price

end CollatzConjecture.Community.BoundaryTransfer
