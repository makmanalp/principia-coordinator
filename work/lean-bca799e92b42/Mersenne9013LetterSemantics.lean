import Mathlib
import Collatz.Community.Ledger.Mersenne9013GateUnion
import Collatz.Community.Ledger.Mersenne9013SignedForest

/-!
# Signed-forest letter semantics on the 9013 cylinder (n-c0bca94b4a)

A signed vertex `(u, k, p)` stands for the affine lower endpoint `c(X) = (2^u X - p) / 3^k`
(slope `s = 2^u/3^k`, signed intercept `r = -p/3^k`).  The two inverse letters are

* `D` (inverse of halving):            `c ↦ 2c`,          `(u,k,p) ↦ (u+1, k,   2p)`;
* `I` (inverse of `c ↦ (3c+1)/2`):     `c ↦ (2c-1)/3`,    `(u,k,p) ↦ (u+1, k+1, 2p+3^k)`.

(In terms of `P = p/3^k = -r`: `D : P ↦ 2P`, `I : P ↦ (2P+1)/3`; `s ↦ 2s`, resp. `s ↦ 2s/3`.)

Main results.
* `run_eval`: the rational endpoint of a word equals `(2^u X - p)/3^k` for `(u,k,p) = run w v0`,
  for every word, every root and every rational `X`.
* `endpoint_int`: if that endpoint is an integer `c`, then `3^k c = 2^u X - p`.
* `gate_exact` / `gate_at`: an admitted endpoint (`c ≡ 1 mod 9`) gives the gate congruence
  `2^u X ≡ p + 3^k mod 3^(k+2)`, in the exact `Nat` form used by
  `Mersenne9013GateCount.count_gate` (with `q = p + 3^k`, `j = k + 2`), at `X = X t`.
* `gate_cyl`: the same, read on the cylinder, is `Mersenne9013Transfer.gate_necessary`.
* `count_admitted`: for any finite family of (word, root) pairs with `k + 2 ≤ 14 + m`,
  `#{t < 3^m : some word has an admitted integer endpoint at X t}
     ≤ ∑ 3^(14 + m - max 14 (k+2))`.
* `GateW`, `gate_mass`, `counting_form_words`: the concrete `Gate` predicate of
  `Mersenne9013Transfer.counting_form` for a finite word family; its cylinder mass is bounded by
  the same sum, so the gate-mass hypothesis of `counting_form` reduces to one numerical
  inequality on the family.
* `path_word`: every `Mersenne9013Forest.FractionalPath u k p` is `run w (u0,0,p0)` for a word
  `w` from a root with `0 < p0 ≤ 77·2^u0`.
* `realized_run`, `realized_admits`: the surviving shallow candidate `(23, 10, 8802998)` is the
  word `IIDIDDIIIIDIIDDID` from root `(6, 0, 62)`, and its endpoint at `X t` is the integer
  `479982394 + 2^23·81·⌊X t / 3^14⌋ ≡ 10 mod 144` for EVERY `t` (admitted on the whole family).

Not formalized here: which words the finite family contains, the root bounds of the note,
the frontier `F`, the terminal mass, and the rank comparison of an admitted endpoint.
-/

namespace CollatzConjecture.Mersenne9013Letters

open Mersenne9013Transfer Mersenne9013GateCount Mersenne9013GateUnion Finset

inductive Letter
  | D
  | I
  deriving DecidableEq, Repr

/-- Signed vertex `(u, k, p)`: endpoint `(2^u X - p)/3^k`. -/
structure Vtx where
  u : ℕ
  k : ℕ
  p : ℕ
  deriving DecidableEq, Repr

namespace Letter

/-- Action of an inverse letter on the vertex data. -/
def act : Letter → Vtx → Vtx
  | D, v => ⟨v.u + 1, v.k, 2 * v.p⟩
  | I, v => ⟨v.u + 1, v.k + 1, 2 * v.p + 3 ^ v.k⟩

/-- Action of an inverse letter on a rational endpoint. -/
def inv : Letter → ℚ → ℚ
  | D, c => 2 * c
  | I, c => (2 * c - 1) / 3

/-- The forward map undoing the letter (`c ↦ c/2`, resp. `c ↦ (3c+1)/2`). -/
def fwd : Letter → ℚ → ℚ
  | D, c => c / 2
  | I, c => (3 * c + 1) / 2

theorem fwd_inv (a : Letter) (c : ℚ) : a.fwd (a.inv c) = c := by
  cases a <;> simp only [inv, fwd] <;> ring

end Letter

/-- The vertex reached from `v` by reading `w` left to right. -/
def run : List Letter → Vtx → Vtx
  | [], v => v
  | a :: w, v => run w (a.act v)

/-- The rational endpoint reached from `c` by reading `w` left to right. -/
def endpoint : List Letter → ℚ → ℚ
  | [], c => c
  | a :: w, c => endpoint w (a.inv c)

/-- Value of the affine endpoint of a vertex at `X`. -/
def Vtx.eval (v : Vtx) (X : ℚ) : ℚ := (2 ^ v.u * X - v.p) / 3 ^ v.k

theorem run_append (w w' : List Letter) (v : Vtx) : run (w ++ w') v = run w' (run w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => exact ih _

theorem run_u (w : List Letter) (v : Vtx) : (run w v).u = v.u + w.length := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    simp only [run, List.length_cons]
    rw [ih]
    cases a <;> simp only [Letter.act] <;> omega

theorem run_k (w : List Letter) (v : Vtx) : (run w v).k = v.k + w.count Letter.I := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    simp only [run]
    rw [ih]
    cases a <;> simp [Letter.act] <;> omega

theorem act_eval (a : Letter) (v : Vtx) (X : ℚ) : (a.act v).eval X = a.inv (v.eval X) := by
  have h3 : (3 : ℚ) ^ v.k ≠ 0 := by positivity
  cases a
  · simp only [Letter.act, Letter.inv, Vtx.eval]
    push_cast
    rw [pow_succ]
    ring
  · simp only [Letter.act, Letter.inv, Vtx.eval]
    push_cast
    rw [pow_succ, pow_succ]
    field_simp
    ring

/-- **Letter semantics.** For every word and root, the endpoint is `(2^u X - p)/3^k`. -/
theorem run_eval (w : List Letter) (v : Vtx) (X : ℚ) :
    (run w v).eval X = endpoint w (v.eval X) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    simp only [run, endpoint]
    rw [ih, act_eval]

/-- If the lower endpoint of `w` at `X` is an integer `c`, then `3^k c = 2^u X - p`. -/
theorem endpoint_int {w : List Letter} {v0 : Vtx} {X c : ℤ}
    (h : endpoint w (v0.eval X) = c) :
    (3 : ℤ) ^ (run w v0).k * c = 2 ^ (run w v0).u * X - (run w v0).p := by
  rw [← run_eval] at h
  unfold Vtx.eval at h
  have h3 : (3 : ℚ) ^ (run w v0).k ≠ 0 := by positivity
  rw [div_eq_iff h3] at h
  have h' : (((3 : ℤ) ^ (run w v0).k * c : ℤ) : ℚ) =
      (((2 : ℤ) ^ (run w v0).u * X - ((run w v0).p : ℤ) : ℤ) : ℚ) := by
    push_cast
    linear_combination -h
  exact_mod_cast h'

/-- An admitted endpoint (`c ≡ 1 mod 9`) gives the exact gate `3^(k+2) ∣ 2^u X - p - 3^k`. -/
theorem gate_exact {w : List Letter} {v0 : Vtx} {X c : ℤ}
    (h : endpoint w (v0.eval X) = c) (hadm : c ≡ 1 [ZMOD 9]) :
    (3 : ℤ) ^ ((run w v0).k + 2) ∣
      2 ^ (run w v0).u * X - (run w v0).p - 3 ^ (run w v0).k := by
  have e := endpoint_int h
  have h9 : (3 : ℤ) ^ 2 ∣ c - 1 := by
    rw [show (3 : ℤ) ^ 2 = 9 by norm_num]; exact Int.ModEq.dvd hadm.symm
  rw [← e, show (3 : ℤ) ^ (run w v0).k * c - 3 ^ (run w v0).k =
    3 ^ (run w v0).k * (c - 1) by ring, pow_add]
  exact mul_dvd_mul_left _ h9

/-- Read on the cylinder `X ≡ 3378688 mod 3^14`, this is `gate_necessary`. -/
theorem gate_cyl {w : List Letter} {v0 : Vtx} {X c : ℤ} (hx : X ≡ 3378688 [ZMOD 3 ^ 14])
    (h : endpoint w (v0.eval X) = c) (hadm : c ≡ 1 [ZMOD 9]) :
    (3 : ℤ) ^ (min 14 ((run w v0).k + 2)) ∣
      2 ^ (run w v0).u * 3378688 - (run w v0).p - 3 ^ (run w v0).k :=
  gate_necessary hx (endpoint_int h) hadm

/-- Integrality alone gives the ternary phase condition `2^u·3378688 ≡ p mod 3^min(14,k)`
(the `tern` test of `Mersenne9013Forest.accepts` at the end vertex). -/
theorem tern_cyl {w : List Letter} {v0 : Vtx} {X c : ℤ} (hx : X ≡ 3378688 [ZMOD 3 ^ 14])
    (h : endpoint w (v0.eval X) = c) :
    (3 : ℤ) ^ (min 14 (run w v0).k) ∣ 2 ^ (run w v0).u * 3378688 - (run w v0).p := by
  have e := endpoint_int h
  have h1 : (3 : ℤ) ^ (run w v0).k ∣ 2 ^ (run w v0).u * X - (run w v0).p := ⟨c, e.symm⟩
  have h2 : (3 : ℤ) ^ 14 ∣ 2 ^ (run w v0).u * 3378688 - 2 ^ (run w v0).u * X := by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right (Int.ModEq.dvd hx) _
  have eq : (2 : ℤ) ^ (run w v0).u * 3378688 - (run w v0).p =
      (2 ^ (run w v0).u * 3378688 - 2 ^ (run w v0).u * X) +
        (2 ^ (run w v0).u * X - (run w v0).p) := by ring
  rw [eq]
  exact dvd_add ((pow_dvd_pow 3 (min_le_left _ _)).trans h2)
    ((pow_dvd_pow 3 (min_le_right _ _)).trans h1)

/-- **Gate congruence at `X t`**, in the exact `Nat` form of `count_gate`
(`q = p + 3^k`, `j = k + 2`). -/
theorem gate_at (w : List Letter) (v0 : Vtx) (t : ℕ) {c : ℤ}
    (h : endpoint w (v0.eval (X t : ℚ)) = c) (hadm : c ≡ 1 [ZMOD 9]) :
    (2 ^ (run w v0).u * X t) % 3 ^ ((run w v0).k + 2) =
      ((run w v0).p + 3 ^ (run w v0).k) % 3 ^ ((run w v0).k + 2) := by
  have h' : endpoint w (v0.eval ((X t : ℤ) : ℚ)) = c := by
    rw [Int.cast_natCast]; exact h
  have d := gate_exact h' hadm
  have m : ((((run w v0).p + 3 ^ (run w v0).k : ℕ) : ℤ)) ≡
      (((2 ^ (run w v0).u * X t : ℕ) : ℤ)) [ZMOD (((3 ^ ((run w v0).k + 2) : ℕ)) : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    push_cast
    convert d using 1
    ring
  unfold Int.ModEq at m
  have m' := m.symm
  exact_mod_cast m'

/-- One gate covers at most `3^(14+m - max 14 j)` parameters `t < 3^m` when `j ≤ 14+m`. -/
theorem one_gate_le (m u q j : ℕ) (hj : j ≤ 14 + m) :
    ((range (3 ^ m)).filter (fun t => (2 ^ u * X t) % 3 ^ j = q % 3 ^ j)).card ≤
      3 ^ (14 + m - max 14 j) := by
  by_cases h14 : 14 ≤ j
  · rw [max_eq_right h14]; exact count_gate_le m u q j h14 hj
  · rw [max_eq_left (by omega), show 14 + m - 14 = m by omega]
    calc _ ≤ (range (3 ^ m)).card := card_filter_le _ _
      _ = 3 ^ m := card_range _

/-- Union bound over the gates of a finite word family. -/
theorem count_gates_le {ι : Type*} (m : ℕ) (W : Finset ι) (word : ι → List Letter)
    (root : ι → Vtx) (hdeep : ∀ i ∈ W, (run (word i) (root i)).k + 2 ≤ 14 + m) :
    ((range (3 ^ m)).filter (fun t => ∃ i ∈ W,
        (2 ^ (run (word i) (root i)).u * X t) % 3 ^ ((run (word i) (root i)).k + 2) =
          ((run (word i) (root i)).p + 3 ^ (run (word i) (root i)).k) %
            3 ^ ((run (word i) (root i)).k + 2))).card ≤
      ∑ i ∈ W, 3 ^ (14 + m - max 14 ((run (word i) (root i)).k + 2)) := by
  calc _ ≤ (W.biUnion (fun i => (range (3 ^ m)).filter (fun t =>
          (2 ^ (run (word i) (root i)).u * X t) % 3 ^ ((run (word i) (root i)).k + 2) =
            ((run (word i) (root i)).p + 3 ^ (run (word i) (root i)).k) %
              3 ^ ((run (word i) (root i)).k + 2)))).card := by
        apply card_le_card
        intro t ht
        simp only [mem_filter, mem_range] at ht
        obtain ⟨htm, i, hi, hg⟩ := ht
        simp only [mem_biUnion, mem_filter, mem_range]
        exact ⟨i, hi, htm, hg⟩
    _ ≤ _ := card_biUnion_le
    _ ≤ _ := sum_le_sum (fun i hi => one_gate_le m _ _ _ (hdeep i hi))

/-- `w` has an admitted integer lower endpoint at `X` from root `v0`. -/
def Admits (w : List Letter) (v0 : Vtx) (X : ℚ) : Prop :=
  ∃ c : ℤ, endpoint w (v0.eval X) = c ∧ c ≡ 1 [ZMOD 9]

open Classical in
/-- **Word-level count.** For any finite family of (word, root) pairs with `k + 2 ≤ 14 + m`,
the parameters `t < 3^m` at which some word has an admitted integer lower endpoint number at most
`∑ 3^(14+m - max 14 (k+2))`. -/
theorem count_admitted {ι : Type*} (m : ℕ) (W : Finset ι) (word : ι → List Letter)
    (root : ι → Vtx) (hdeep : ∀ i ∈ W, (run (word i) (root i)).k + 2 ≤ 14 + m) :
    ((range (3 ^ m)).filter (fun t => ∃ i ∈ W, Admits (word i) (root i) (X t : ℚ))).card ≤
      ∑ i ∈ W, 3 ^ (14 + m - max 14 ((run (word i) (root i)).k + 2)) := by
  refine le_trans (card_le_card ?_) (count_gates_le m W word root hdeep)
  intro t ht
  simp only [mem_filter, mem_range] at ht ⊢
  obtain ⟨htm, i, hi, c, hc, hadm⟩ := ht
  exact ⟨htm, i, hi, gate_at _ _ t hc hadm⟩

/-- The concrete `Gate` predicate of `counting_form` for a finite word family. -/
def GateW {ι : Type*} (W : Finset ι) (word : ι → List Letter) (root : ι → Vtx) (x : ℕ) : Prop :=
  ∃ i ∈ W, (2 ^ (run (word i) (root i)).u * x) % 3 ^ ((run (word i) (root i)).k + 2) =
    ((run (word i) (root i)).p + 3 ^ (run (word i) (root i)).k) %
      3 ^ ((run (word i) (root i)).k + 2)

theorem mul_mod_mod (a x j N : ℕ) (h : j ≤ N) : (a * (x % 3 ^ N)) % 3 ^ j = (a * x) % 3 ^ j := by
  rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 h), ← Nat.mul_mod]

theorem gateW_mod {ι : Type*} (m : ℕ) (W : Finset ι) (word : ι → List Letter)
    (root : ι → Vtx) (hdeep : ∀ i ∈ W, (run (word i) (root i)).k + 2 ≤ 14 + m) (x : ℕ) :
    GateW W word root (x % 3 ^ (14 + m)) ↔ GateW W word root x := by
  unfold GateW
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rwa [mul_mod_mod _ _ _ _ (hdeep i hi)] at h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, hi, by rwa [mul_mod_mod _ _ _ _ (hdeep i hi)]⟩

/-- Admitted at `X t` implies the concrete gate holds at the residue `X t mod 3^(14+m)`. -/
theorem admits_gateW {ι : Type*} (m : ℕ) (W : Finset ι) (word : ι → List Letter)
    (root : ι → Vtx) (hdeep : ∀ i ∈ W, (run (word i) (root i)).k + 2 ≤ 14 + m) (t : ℕ)
    (h : ∃ i ∈ W, Admits (word i) (root i) (X t : ℚ)) :
    GateW W word root (X t % 3 ^ (14 + m)) := by
  rw [gateW_mod m W word root hdeep]
  obtain ⟨i, hi, c, hc, hadm⟩ := h
  exact ⟨i, hi, gate_at _ _ t hc hadm⟩

open Classical in
/-- **Gate mass on the cylinder** for a concrete word family. -/
theorem gate_mass {ι : Type*} (m : ℕ) (W : Finset ι) (word : ι → List Letter)
    (root : ι → Vtx) (hdeep : ∀ i ∈ W, (run (word i) (root i)).k + 2 ≤ 14 + m) :
    ((cyl m).filter (GateW W word root)).card ≤
      ∑ i ∈ W, 3 ^ (14 + m - max 14 ((run (word i) (root i)).k + 2)) := by
  rw [← count_transfer m (GateW W word root)]
  refine le_trans (le_of_eq ?_) (count_gates_le m W word root hdeep)
  congr 1
  apply filter_congr
  intro t _
  exact gateW_mod m W word root hdeep (X t)

open Classical in
/-- **Counting form with the concrete word gate.** If the word family's gate sum is at most
`216 F 3^m`, and the terminal mass and `F` satisfy the paper bounds (hypotheses), then fewer
than `0.265·3^m` parameters `t < 3^m` have an admitted lower endpoint of some word of the
family or a terminal. -/
theorem counting_form_words {ι : Type*} (m : ℕ) (W : Finset ι) (word : ι → List Letter)
    (root : ι → Vtx) (hdeep : ∀ i ∈ W, (run (word i) (root i)).k + 2 ≤ 14 + m)
    (Term : ℕ → Prop) (F : ℚ) (hF : F ≤ 1224898 / 10 ^ 9)
    (hsum : ((∑ i ∈ W, 3 ^ (14 + m - max 14 ((run (word i) (root i)).k + 2)) : ℕ) : ℚ) ≤
      216 * F * 3 ^ m)
    (hterm : (((cyl m).filter Term).card : ℚ) ≤ ((144 : ℚ) / 196609) ^ 2 * F * 3 ^ m) :
    ((((range (3 ^ m)).filter (fun t => (∃ i ∈ W, Admits (word i) (root i) (X t : ℚ)) ∨
        Term (X t % 3 ^ (14 + m)))).card : ℕ) : ℚ) < 265 / 1000 * 3 ^ m := by
  have hgate : (((cyl m).filter (GateW W word root)).card : ℚ) ≤ 216 * F * 3 ^ m :=
    le_trans (by exact_mod_cast gate_mass m W word root hdeep) hsum
  have main := counting_form m (GateW W word root) Term F hF hgate hterm
  refine lt_of_le_of_lt ?_ main
  exact_mod_cast card_le_card (by
    intro t ht
    simp only [mem_filter, mem_range] at ht ⊢
    obtain ⟨htm, h | h⟩ := ht
    · exact ⟨htm, Or.inl (admits_gateW m W word root hdeep t h)⟩
    · exact ⟨htm, Or.inr h⟩)

/-! ## Fractional paths of the verified signed forest are words -/

theorem path_word {u k p : ℕ} (path : Mersenne9013Forest.FractionalPath u k p) :
    ∃ (w : List Letter) (u0 p0 : ℕ), 0 < p0 ∧ p0 ≤ 77 * 2 ^ u0 ∧
      run w ⟨u0, 0, p0⟩ = ⟨u, k, p⟩ := by
  induction path with
  | root u p pos budget _ => exact ⟨[], u, p, pos, budget, rfl⟩
  | double _ _ ih =>
    obtain ⟨w, u0, p0, h1, h2, h3⟩ := ih
    exact ⟨w ++ [Letter.D], u0, p0, h1, h2, by rw [run_append, h3]; rfl⟩
  | odd _ _ ih =>
    obtain ⟨w, u0, p0, h1, h2, h3⟩ := ih
    exact ⟨w ++ [Letter.I], u0, p0, h1, h2, by rw [run_append, h3]; rfl⟩

/-! ## The surviving shallow candidate is admitted at every parameter -/

/-- The word of `Mersenne9013Forest.realized`. -/
def wR : List Letter :=
  [.I, .I, .D, .I, .D, .D, .I, .I, .I, .I, .D, .I, .I, .D, .D, .I, .D]

def rootR : Vtx := ⟨6, 0, 62⟩

theorem realized_run : run wR rootR = ⟨23, 10, 8802998⟩ := by decide

theorem realized_admits (t : ℕ) :
    endpoint wR (rootR.eval (X t : ℚ)) =
      ((479982394 + 2 ^ 23 * 81 * (X t / 3 ^ 14 : ℕ) : ℤ) : ℚ) ∧
    (479982394 + 2 ^ 23 * 81 * (X t / 3 ^ 14 : ℕ) : ℤ) % 144 = 10 ∧
    Admits wR rootR (X t : ℚ) := by
  have hX : (X t : ℚ) = 3378688 + 3 ^ 14 * ((X t / 3 ^ 14 : ℕ) : ℚ) := by
    have := Nat.mod_add_div (X t) (3 ^ 14)
    rw [X_cyl] at this
    exact_mod_cast this.symm
  generalize X t / 3 ^ 14 = A at hX ⊢
  have e : endpoint wR (rootR.eval (X t : ℚ)) =
      ((479982394 + 2 ^ 23 * 81 * A : ℤ) : ℚ) := by
    rw [← run_eval, realized_run]
    unfold Vtx.eval
    rw [hX]
    push_cast
    rw [div_eq_iff (by norm_num)]
    ring
  have r : (479982394 + 2 ^ 23 * 81 * A : ℤ) % 144 = 10 := by
    have : (2 : ℤ) ^ 23 * 81 = 144 * 4718592 := by norm_num
    rw [this]
    omega
  refine ⟨e, r, _, e, ?_⟩
  unfold Int.ModEq
  omega

/-- Hence the candidate's gate holds at every parameter: `2^23 X t ≡ 8802998 + 3^10 mod 3^12`. -/
theorem realized_gate (t : ℕ) :
    (2 ^ 23 * X t) % 3 ^ 12 = (8802998 + 3 ^ 10) % 3 ^ 12 := by
  obtain ⟨c, hc, hadm⟩ := (realized_admits t).2.2
  have := gate_at wR rootR t hc hadm
  rw [realized_run] at this
  exact this

end CollatzConjecture.Mersenne9013Letters
