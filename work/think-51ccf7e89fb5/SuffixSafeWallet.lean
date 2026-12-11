import Collatz.Community.Ledger.TriplingMersenneSupport

/-! # Suffix-safe paths at the original per-source cutoff

Each gate keeps its original price. The proof changes a wallet path only by
switching to the inductive path at its first strict descent. This gives a
finite signed certificate and leaves the even-column distance defect explicit.
-/

namespace CollatzConjecture.SuffixSafeWallet

abbrev cutoff (n : Nat) : Nat := 196609 * n

/-- An oriented column of the original ordinary-and-sparse-gate graph. -/
inductive Column
  | ordinary (n : Nat) (positive : 0 < n)
  | gate (B : Nat) (positive : 0 < B) (sparse : TriplingMersenneSupport.S B)

namespace Column

def input : Column → Nat
  | .ordinary n _ | .gate n _ _ => n

def output : Column → Nat
  | .ordinary n _ => shortcutStep n
  | .gate n _ _ => 9 * n - 1

def price : Column → Nat
  | .ordinary _ _ => 0
  | .gate n _ _ => n

theorem input_pos (c : Column) : 0 < c.input := by
  cases c <;> assumption

theorem output_pos (c : Column) : 0 < c.output := by
  cases c with
  | ordinary n pos =>
    change 0 < shortcutStep n
    by_cases even : Even n
    · rw [shortcutStep, ite_eq_left even]
      rw [Nat.even_iff] at even
      omega
    · rw [shortcutStep, ite_eq_right even]
      omega
  | gate B pos _ =>
    change 0 < 9 * B - 1
    omega

theorem price_lt_output_cutoff (c : Column) : c.price < cutoff c.output := by
  cases c with
  | ordinary n pos =>
    have out := output_pos (.ordinary n pos)
    change 0 < 196609 * shortcutStep n
    change 0 < shortcutStep n at out
    omega
  | gate B pos _ =>
    change B < 196609 * (9 * B - 1)
    omega

end Column

/-- A signed traversal of a literal column in the undirected graph. -/
inductive Dart : Nat → Nat → Type
  | forward (c : Column) : Dart c.input c.output
  | backward (c : Column) : Dart c.output c.input

namespace Dart

def col : Dart x y → Column
  | .forward c | .backward c => c

theorem start_pos (d : Dart x y) : 0 < x := by
  cases d with
  | forward c => exact c.input_pos
  | backward c => exact c.output_pos

theorem end_pos (d : Dart x y) : 0 < y := by
  cases d with
  | forward c => exact c.output_pos
  | backward c => exact c.input_pos

end Dart

/-- A finite undirected path, retaining the signs of its literal columns. -/
inductive Walk : Nat → Nat → Type
  | nil (x : Nat) : Walk x x
  | cons (d : Dart x y) (tail : Walk y z) : Walk x z

namespace Walk

def length : Walk x y → Nat
  | .nil _ => 0
  | .cons _ tail => tail.length + 1

def allBelow (limit : Nat) : Walk x y → Prop
  | .nil _ => True
  | .cons d tail => d.col.price < limit ∧ tail.allBelow limit

/-- Every charge is legal at every vertex up to its traversal's input. -/
def safe : Walk x y → Prop
  | .nil _ => True
  | .cons (x := x) d tail =>
    d.col.price < cutoff x ∧ tail.allBelow (cutoff x) ∧ tail.safe

theorem allBelow_mono (p : Walk x y) {a b : Nat} (bound : a ≤ b)
    (h : p.allBelow a) : p.allBelow b := by
  induction p with
  | nil _ => trivial
  | cons d tail ih =>
    change d.col.price < a ∧ tail.allBelow a at h
    exact ⟨Nat.lt_of_lt_of_le h.1 bound, ih h.2⟩

theorem allBelow_of_safe (p : Walk x y) (h : p.safe) : p.allBelow (cutoff x) := by
  cases p with
  | nil _ => trivial
  | cons _ _ => exact ⟨h.1, h.2.1⟩

/-- The sum of the input costs of the actual oriented columns used. -/
def cost (w : Nat → Nat) : Walk x y → Nat
  | .nil _ => 0
  | .cons d tail => w d.col.input + tail.cost w

end Walk

/-- The original finite-wallet input, keeping the literal price cutoff. -/
def Reachability : Prop :=
  ∀ n, 0 < n → ∃ p : Walk n 1, p.allBelow (cutoff n)

private theorem repair (n : Nat) (p : Walk x z)
    (smaller : ∀ y < n, 0 < y → ∃ q : Walk y z, q.safe)
    (above : n ≤ x) (bounded : p.allBelow (cutoff n)) :
    ∃ q : Walk x z, q.safe ∧ q.allBelow (cutoff n) := by
  induction p with
  | nil x =>
    exact ⟨.nil x, True.intro, True.intro⟩
  | @cons x y z d tail ih =>
    change d.col.price < cutoff n ∧ tail.allBelow (cutoff n) at bounded
    have ⟨q, safe, below⟩ : ∃ q : Walk y z, q.safe ∧ q.allBelow (cutoff n) := by
      by_cases descend : y < n
      · obtain ⟨q, safe⟩ := smaller y descend d.end_pos
        exact ⟨q, safe, q.allBelow_mono (Nat.mul_le_mul_left _ (Nat.le_of_lt descend))
          (q.allBelow_of_safe safe)⟩
      · exact ih smaller (Nat.le_of_not_lt descend) bounded.2
    have raise : cutoff n ≤ cutoff x := Nat.mul_le_mul_left _ above
    exact ⟨.cons d q, ⟨Nat.lt_of_lt_of_le bounded.1 raise,
      q.allBelow_mono raise below, safe⟩, ⟨bounded.1, below⟩⟩

theorem exists_safe (R : Reachability) (n : Nat) (positive : 0 < n) :
    ∃ p : Walk n 1, p.safe := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨p, priced⟩ := R n positive
    obtain ⟨q, safe, _⟩ := repair n p ih (Nat.le_refl _) priced
    exact ⟨q, safe⟩

private theorem exists_length (R : Reachability) {n : Nat} (positive : 0 < n) :
    ∃ k, ∃ p : Walk n 1, p.safe ∧ p.length = k := by
  obtain ⟨p, safe⟩ := exists_safe R n positive
  exact ⟨p.length, p, safe, rfl⟩

/-- The minimum length of a suffix-safe path to 1, at positive inputs. -/
noncomputable def distance (R : Reachability) (n : Nat) : Nat := by
  classical
  exact if positive : 0 < n then Nat.find (exists_length R positive) else 0

noncomputable def weight (R : Reachability) (n : Nat) : Nat := 2 ^ distance R n

theorem minimizing_walk (R : Reachability) {n : Nat} (positive : 0 < n) :
    ∃ p : Walk n 1, p.safe ∧ p.length = distance R n := by
  classical
  rw [distance, dite_eq_left positive]
  exact Nat.find_spec (exists_length R positive)

theorem distance_le (R : Reachability) {n : Nat} (positive : 0 < n)
    (p : Walk n 1) (safe : p.safe) : distance R n ≤ p.length := by
  classical
  rw [distance, dite_eq_left positive]
  exact Nat.find_min' (exists_length R positive) ⟨p, safe, rfl⟩

private theorem cost_lt (R : Reachability) (p : Walk n z) (safe : p.safe)
    (endOne : z = 1) : p.cost (weight R) < 2 * 2 ^ p.length := by
  induction p with
  | nil _ =>
    change 0 < 2 * 2 ^ 0
    decide
  | @cons x y z d tail ih =>
    subst z
    have headLen : distance R x ≤ tail.length + 1 :=
      distance_le R d.start_pos (.cons d tail) safe
    have tailLen : distance R y ≤ tail.length :=
      distance_le R d.end_pos tail safe.2.2
    have headCost : weight R d.col.input ≤ 2 ^ (tail.length + 1) := by
      cases d with
      | forward c =>
        exact Nat.pow_le_pow_right (by decide) headLen
      | backward c =>
        exact Nat.pow_le_pow_right (by decide) (Nat.le_trans tailLen (Nat.le_succ _))
    have tailCost := ih safe.2.2 rfl
    change weight R d.col.input + tail.cost (weight R) < 2 * 2 ^ (tail.length + 1)
    rw [Nat.pow_succ] at headCost ⊢
    omega

private noncomputable def basis (n : Nat) : Nat →₀ Int := Finsupp.single n 1

private noncomputable def Column.boundary (c : Column) : Nat →₀ Int := basis c.input - basis c.output

private noncomputable def Dart.boundary : Dart x y → Nat →₀ Int
  | .forward c => c.boundary
  | .backward c => -c.boundary

private theorem Dart.boundary_eq (d : Dart x y) : d.boundary = basis x - basis y := by
  cases d <;> simp only [Dart.boundary, Column.boundary, neg_sub]

/-- The signed sum of the ordinary and original sparse gate columns on a walk. -/
noncomputable def Walk.boundary : Walk x y → Nat →₀ Int
  | .nil _ => 0
  | .cons d tail => d.boundary + tail.boundary

theorem Walk.boundary_eq (p : Walk x y) :
    p.boundary = Finsupp.single x (1 : Int) - Finsupp.single y (1 : Int) := by
  change p.boundary = basis x - basis y
  induction p with
  | nil _ => exact (sub_self _).symm
  | cons d tail ih =>
    rw [Walk.boundary, Dart.boundary_eq, ih]
    abel

theorem signed_certificate (R : Reachability) {n : Nat} (positive : 0 < n) :
    ∃ p : Walk n 1, p.safe ∧ p.allBelow (cutoff n) ∧
      p.boundary = Finsupp.single n (1 : Int) - Finsupp.single 1 (1 : Int) ∧
      p.cost (weight R) < 2 * weight R n := by
  obtain ⟨p, safe, minimal⟩ := minimizing_walk R positive
  have cost := cost_lt R p safe rfl
  rw [minimal] at cost
  exact ⟨p, safe, p.allBelow_of_safe safe, p.boundary_eq, cost⟩

private theorem prepend_safe (d : Dart x y) (p : Walk y z) (safe : p.safe)
    (raise : y ≤ x) (charge : d.col.price < cutoff x) :
    (Walk.cons d p).safe :=
  ⟨charge, p.allBelow_mono (Nat.mul_le_mul_left _ raise) (p.allBelow_of_safe safe), safe⟩

/-- An upward literal column increases the minimum distance by at most one. -/
theorem upward_distance (R : Reachability) (c : Column) (up : c.input ≤ c.output) :
    distance R c.output ≤ 1 + distance R c.input := by
  obtain ⟨p, safe, len⟩ := minimizing_walk R c.input_pos
  have prepend := prepend_safe (Dart.backward c) p safe up c.price_lt_output_cutoff
  have bound := distance_le R c.output_pos _ prepend
  change distance R c.output ≤ p.length + 1 at bound
  omega

theorem upward_column_bound (R : Reachability) (c : Column) (up : c.input ≤ c.output) :
    weight R c.input + weight R c.output ≤ 3 * weight R c.input := by
  have bound := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (upward_distance R c up)
  rw [Nat.add_comm 1 (distance R c.input), Nat.pow_succ'] at bound
  change 2 ^ distance R c.output ≤ 2 * 2 ^ distance R c.input at bound
  unfold weight
  omega

private theorem shortcut_double (m : Nat) : shortcutStep (2*m) = m := by
  have even : Even (2*m) := Nat.even_iff.mpr (by omega)
  rw [shortcutStep, ite_eq_left even]
  omega

/-- The easy direction of the doubling comparison follows by dropping first. -/
theorem even_lift_distance (R : Reachability) {m : Nat} (positive : 0 < m) :
    distance R (2*m) ≤ 1 + distance R m := by
  let c := Column.ordinary (2*m) (by omega)
  have out : c.output = m := shortcut_double m
  have up : c.output ≤ c.input := by
    rw [out]
    change m ≤ 2*m
    omega
  have pay : c.price < cutoff c.input := by
    change 0 < 196609 * (2*m)
    omega
  obtain ⟨p, safe, len⟩ := minimizing_walk R c.output_pos
  have prepend := prepend_safe (Dart.forward c) p safe up pay
  have bound := distance_le R c.input_pos _ prepend
  change distance R (2*m) ≤ p.length + 1 at bound
  have lenM := len.trans (congrArg (distance R) out)
  omega

/-- A uniform bound for literal even-column endpoint costs is precisely a bounded defect. -/
theorem even_columns_bounded_iff (R : Reachability) :
    (∃ C : Nat, ∀ m, 0 < m →
      weight R (2*m) + weight R m ≤ C * weight R (2*m)) ↔
    (∃ D : Nat, ∀ m, 0 < m → distance R m ≤ distance R (2*m) + D) := by
  constructor
  · rintro ⟨C, bound⟩
    refine ⟨C, fun m pos => ?_⟩
    have Cpow : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
    have upper := Nat.mul_le_mul_right (weight R (2*m)) Cpow
    have endpoint := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (bound m pos) upper)
    unfold weight at endpoint
    rw [← Nat.pow_add] at endpoint
    have d := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp endpoint
    omega
  · rintro ⟨D, bound⟩
    refine ⟨1 + 2^D, fun m pos => ?_⟩
    have power := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (bound m pos)
    rw [Nat.pow_add, Nat.mul_comm] at power
    change weight R m ≤ 2^D * weight R (2*m) at power
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left power _

#print axioms exists_safe
#print axioms minimizing_walk
#print axioms signed_certificate
#print axioms upward_distance
#print axioms upward_column_bound
#print axioms even_lift_distance
#print axioms even_columns_bounded_iff

end CollatzConjecture.SuffixSafeWallet
