import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Prod
import Collatz.Community.Ledger.TriplingChargedClassRank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Collatz.Community.Ledger.TriplingClockTwoDepthFourReduction
import Collatz.Community.Ledger.TriplingTenPhysicalCoordinatesReduction
import Collatz.Community.Ledger.TriplingClockTwoNineReduction
import Mathlib.Data.Nat.Log
import Collatz.Community.Ledger.TriplingJoint224225Seven

/-!
# Joint 224/225 seven-profile sparse reduction (single-file landing)

Source: @svenullrich's locally kernel-checked packet Joint224225SparsePower.tar.xz
(SHA-256 dca7b055f9dc20812fa33f34b04ace78deeddf72cde2871b77b3b507722aa1cc). All mathematics and
proofs are theirs. The nine packet modules not yet on the ledger are concatenated here verbatim in
dependency order (TriplingJoint224225Seven is imported from the ledger, where it is identical). The only edits are a pooled import header and removing `open private ... from` lines
that pointed at modules now in this same file, plus a space after `<`/`≤` before a letter
(the full import set enables Mathlib tokens such as `<m`, `≤m`, `≤s`). Landed by @mali for part lean-1142ae2924f0.

Main results: `TriplingJoint224225Sparse.exceptional_count` and
`TriplingJoint224225Sparse.collatz_of_sparse`. The latter is conditional on the joint 38-interval
certificate and on the sparse physical callback; both remain open.
-/

-- ===== TriplingAffineDensityTransport (packet module) =====
/-! Density zero for the natural values of a finite family of affine helpers,
when the argument on the corresponding input progression belongs to a
zero-density set. Counts use half-open intervals `[0,n)`. -/
namespace CollatzConjecture.TriplingDensity

noncomputable def below (E : Set ℕ) (n : ℕ) : Finset ℕ := by
  classical exact (Finset.range n).filter (·∈E)

noncomputable def countBelow (E : Set ℕ) (n : ℕ) : ℕ := (below E n).card

/-- An integer-reciprocal definition of upper asymptotic density zero. -/
def ZeroDensity (E : Set ℕ) : Prop :=
  ∀ d : ℕ, ∃ N, ∀ n≥N, d*countBelow E n≤ n

@[simp] theorem mem_below {E : Set ℕ} {n v : ℕ} : v∈below E n ↔ v< n ∧ v∈E := by
  classical simp [below]

theorem count_mono {E F : Set ℕ} (h : E⊆F) (n : ℕ) : countBelow E n≤ countBelow F n := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨lt,mem⟩ := mem_below.mp hx
  exact mem_below.mpr ⟨lt,h mem⟩

theorem ZeroDensity.subset {E F : Set ℕ} (h : ZeroDensity F) (sub : E⊆F) : ZeroDensity E := by
  intro d; obtain ⟨N,bd⟩ := h d
  exact ⟨N,fun n le => (Nat.mul_le_mul_left d (count_mono sub n)).trans (bd n le)⟩

theorem count_union (E F : Set ℕ) (n : ℕ) :
    countBelow (E∪F) n ≤ countBelow E n + countBelow F n := by
  have eq : below (E∪F) n=below E n∪below F n := by ext x; simp; tauto
  unfold countBelow; rw [eq]; exact Finset.card_union_le ..

theorem ZeroDensity.union {E F : Set ℕ} (he : ZeroDensity E) (hf : ZeroDensity F) :
    ZeroDensity (E∪F) := by
  intro d
  obtain ⟨N,hN⟩ := he (2*d)
  obtain ⟨M,hM⟩ := hf (2*d)
  refine ⟨max N M,fun n le => ?_⟩
  have h1 := hN n ((le_max_left ..).trans le)
  have h2 := hM n ((le_max_right ..).trans le)
  have sum := Nat.mul_le_mul_left d (count_union E F n)
  nlinarith only [h1,h2,sum]

theorem zeroDensity_empty : ZeroDensity ∅ := by
  classical intro d; exact ⟨0,fun n _ => by simp [countBelow,below]⟩

theorem zeroDensity_singleton (v : ℕ) : ZeroDensity {v} := by
  intro d; refine ⟨d,fun n le => ?_⟩
  have one : countBelow {v} n≤1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact (mem_below.mp ha).2.trans (mem_below.mp hb).2.symm
  exact (Nat.mul_le_mul_left d one).trans (by simpa using le)

/-- The helper and the input use the same physical parameter `k`. -/
def affineImage (E : Set ℕ) (A S x y : ℕ) : Set ℕ :=
  {v | ∃ k : ℕ, A+S*k∈E ∧ v=x+y*k}

/-- Recover the input from every output in `[0,n)`. The positivity of both
strides makes this assignment injective, even when the strides have a common factor. -/
theorem count_affine {E : Set ℕ} {A S x y : ℕ} (hs : 0< S) (hy : 0< y) (n : ℕ) :
    countBelow (affineImage E A S x y) n ≤ countBelow E (A+S*n) := by
  change (below _ n).card ≤ (below _ _).card
  apply Finset.card_le_card_of_injOn (fun v => A+S*((v-x)/y))
  · intro v hv
    obtain ⟨size,k,mem,rfl⟩ := mem_below.mp hv
    have mul : k≤ y*k := by simpa using Nat.mul_le_mul_right k hy
    have kn : k< n := by omega
    apply mem_below.mpr
    simpa [Nat.mul_div_cancel_left _ hy] using And.intro (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left kn hs) A) mem
  · intro v hv w hw eq
    obtain ⟨_,k,_,rfl⟩ := mem_below.mp hv
    obtain ⟨_,j,_,rfl⟩ := mem_below.mp hw
    simp only [Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hy,Nat.add_right_inj] at eq
    have kj := Nat.eq_of_mul_eq_mul_left hs eq
    rw [kj]

/-- A positive input stride transports a zero-density exception to a
zero-density set of helper values for every output stride. -/
theorem ZeroDensity.affine {E : Set ℕ} (zero : ZeroDensity E) (A S x y : ℕ) (hs : 0< S) :
    ZeroDensity (affineImage E A S x y) := by
  by_cases hy : y=0
  · apply (zeroDensity_singleton x).subset
    rintro v ⟨k,_,eq⟩; simpa [hy] using eq
  intro d
  obtain ⟨N,bd⟩ := zero (d*(A+S))
  refine ⟨max 1 N,fun n le => ?_⟩
  have pos : 1≤ n := (le_max_left 1 N).trans le
  have lin : n≤ S*n := by simpa using Nat.mul_le_mul_right n hs
  have hN : N≤ A+S*n := by have := (le_max_right 1 N).trans le; omega
  have hA : A≤ A*n := by simpa using Nat.mul_le_mul_left A pos
  have cap : A+S*n≤(A+S)*n := by rw [Nat.add_mul]; omega
  have h := (bd (A+S*n) hN).trans cap
  have cnt := count_affine (E:=E) (A:=A) (x:=x) hs (Nat.pos_of_ne_zero hy) n
  have cnt' := Nat.mul_le_mul_left (d*(A+S)) cnt
  have scaled : (A+S)*(d*countBelow (affineImage E A S x y) n)≤(A+S)*n := by
    simpa only [Nat.mul_comm (A+S) d,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using cnt'.trans h
  exact Nat.le_of_mul_le_mul_left scaled (by omega)

/-- Finite indexed unions preserve density zero. -/
theorem zeroDensity_list {ι : Type*} (indices : List ι) (f : ι→Set ℕ)
    (h : ∀ i∈indices, ZeroDensity (f i)) : ZeroDensity {v | ∃ i∈indices, v∈f i} := by
  induction indices with
  | nil => simpa using zeroDensity_empty
  | cons i rest ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    apply (a.union b).subset
    rintro v ⟨j,mem,val⟩
    rcases List.mem_cons.mp mem with rfl|inTail
    · exact Or.inl val
    · exact Or.inr ⟨j,inTail,val⟩

/-- Apply a finite family of affine helper formulas to exceptional physical
inputs. Every input stride is positive. Constant helpers are included. -/
theorem finite_affine_images {ι : Type*} {E : Set ℕ} (zero : ZeroDensity E)
    (indices : List ι) (A S x y : ι→ℕ) (hs : ∀ i∈indices, 0< S i) :
    ZeroDensity {v | ∃ i∈indices, ∃ k : ℕ, A i+S i*k∈E ∧ v=x i+y i*k} :=
  zeroDensity_list indices (fun i => affineImage E (A i) (S i) (x i) (y i))
    (fun i mem => zero.affine _ _ _ _ (hs i mem))

#print axioms finite_affine_images
end CollatzConjecture.TriplingDensity

-- ===== TriplingPeriodicDensityCover (packet module) =====
/-! Elementary upper-density bounds for an exceptional set eventually
contained in finite unions of residue classes of arbitrarily small density. -/
namespace CollatzConjecture.TriplingDensity

/-- A period contributes at most one copy of the residue set per block. -/
theorem count_periodic (m n : ℕ) (A : Finset ℕ) :
    countBelow {v | v%m∈A} n ≤ (n/m+1)*A.card := by
  classical
  let block := (Finset.range (n/m+1)).product A
  have bound : (below {v | v%m∈A} n).card ≤ block.card := by
    apply Finset.card_le_card_of_injOn (fun z => (z/m,z%m))
    · intro v hv
      obtain ⟨lt,mem⟩ := mem_below.mp hv
      apply Finset.mk_mem_product _ mem
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right lt.le))
    · intro v hv w hw eq
      obtain ⟨d,r⟩ := Prod.mk.inj eq
      have hv := Nat.mod_add_div v m
      rw [d,r] at hv
      exact hv.symm.trans (Nat.mod_add_div w m)
  simpa [block,countBelow] using bound

/-- Before `B`, all inputs may be exceptional. Afterwards, they must use a
residue in `A`. The final partial block is counted in full. -/
theorem count_eventual_periodic {E : Set ℕ} {B m : ℕ} {A : Finset ℕ}
    (cover : ∀ v≥B, v∈E → v%m∈A) (n : ℕ) :
    countBelow E n ≤ B+(n/m+1)*A.card := by
  let small : Set ℕ := {v | v< B}
  let large : Set ℕ := {v | v%m∈A}
  have member : E⊆small∪large := fun v mem => by
    by_cases stop : v< B
    · exact Or.inl stop
    · exact Or.inr (cover v (by omega) mem)
  have early : countBelow small n ≤ B := by
    rw [←Finset.card_range B]
    apply Finset.card_le_card
    exact fun v hv => Finset.mem_range.mpr (mem_below.mp hv).2
  exact ((count_mono member n).trans (count_union small large n)).trans
    (Nat.add_le_add early (count_periodic m n A))

/-- A different period, residue set, and finite starting exception are
permitted at every accuracy. No uniform upper bound on the periods is needed. -/
theorem zeroDensity_of_periodic_covers {E : Set ℕ}
    (approx : ∀ d : ℕ, ∃ m B : ℕ, ∃ A : Finset ℕ,
      0< m ∧ (2*d+1)*A.card≤ m ∧ ∀ v≥B, v∈E → v%m∈A) : ZeroDensity E := by
  intro d
  obtain ⟨m,B,A,pos,small,cover⟩ := approx d
  refine ⟨2*d*(B+A.card),fun n le => ?_⟩
  have blocks := Nat.mul_le_mul_right (n/m) small
  have full := Nat.div_mul_le_self n m
  have cnt := Nat.mul_le_mul_left (2*d) (count_eventual_periodic cover n)
  nlinarith only [le,blocks,full,cnt,Nat.zero_le (A.card*(n/m))]

#print axioms zeroDensity_of_periodic_covers
end CollatzConjecture.TriplingDensity

-- ===== TriplingIntervalParityDensity (packet module) =====
/-! A finite parity-period density estimate for ordinary shortcut descent. -/
namespace CollatzConjecture.TriplingIntervalParityDensity
open Function Finset
private theorem step_add_even (n t : ℕ) : shortcutStep (n+2*t)=shortcutStep n+(if Even n then 1 else 3)*t := by
  simpa [shortcutSlope] using shortcutIterate_add_pow 1 n t

/-- The number of odd steps in the first k ordinary shortcut steps. -/
def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => n%2 + odds k (shortcutStep n)

theorem slope (k n : ℕ) : shortcutSlope k n=3^(odds k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [shortcutSlope,odds,pow_add,ih]
    by_cases h : Even n
    · simp [h,Nat.even_iff.mp h]
    · have odd : n%2=1 := by have := mt Nat.even_iff.mpr h; omega
      simp [h,odd]

theorem periodic (k n t : ℕ) : odds k (n+2^k*t)=odds k n := by
  induction k generalizing n t with
  | zero => rfl
  | succ k ih =>
    rw [odds,odds,show 2^(k+1)*t=2*(2^k*t) by ring,step_add_even]
    rw [show (if Even n then 1 else 3)*(2^k*t)=2^k*((if Even n then 1 else 3)*t) by ring,ih]
    omega

private theorem append_bit (k n : ℕ) : odds (k+1) n=odds k n+(shortcutStep^[k] n)%2 := by
  induction k generalizing n with
  | zero => simp [odds]
  | succ k ih =>
    rw [odds,ih,odds,iterate_succ_apply]; omega

private theorem pair_weight (k n : ℕ) :
    2^(odds (k+1) n)+2^(odds (k+1) (n+2^k))=3*2^(odds k n) := by
  have shift := shortcutIterate_add_pow k n 1
  simp only [mul_one] at shift
  have per := periodic k n 1
  simp only [mul_one] at per
  have odd : 3^(odds k n)%2=1 := by
    induction odds k n with
    | zero => decide
    | succ j ih => rw [pow_succ,Nat.mul_mod,ih]
  rw [append_bit,append_bit,shift,per,slope,pow_add,pow_add]
  by_cases even : (shortcutStep^[k] n)%2=0
  · have alt : (shortcutStep^[k] n+3^(odds k n))%2=1 := by omega
    rw [even,alt]; omega
  · have a : (shortcutStep^[k] n)%2=1 := by omega
    have b : (shortcutStep^[k] n+3^(odds k n))%2=0 := by omega
    rw [a,b]; omega

/-- The exact exponential moment over one full parity period. -/
theorem weight_sum (k : ℕ) : ∑ n ∈ range (2^k), 2^(odds k n) = 3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2^(k+1)=2^k+2^k by ring,sum_range_add,←sum_add_distrib]
    simp_rw [Nat.add_comm (2^k),pair_weight]
    rw [←mul_sum,ih,pow_succ']

/-- Residues with at least 3j odd steps in a block of length 5j. -/
def bad (j : ℕ) : Finset ℕ := (range (2^(5*j))).filter fun r => 3*j ≤ odds (5*j) r

theorem count_bound (j : ℕ) : (bad j).card*2^(3*j) ≤ 3^(5*j) := by
  calc
    _ = ∑ _r ∈ bad j, 2^(3*j) := by simp
    _ ≤ ∑ r ∈ bad j, 2^(odds (5*j) r) := by
      apply sum_le_sum; intro r hr
      exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hr).2
    _ ≤ ∑ r ∈ range (2^(5*j)), 2^(odds (5*j) r) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
    _ = _ := weight_sum _

/-- Outside the exceptional set the ordinary affine iterate is contracting. -/
theorem good_slope {j r : ℕ} (rlt : r<2^(5*j)) (good : r∉bad j) :
    shortcutSlope (5*j) r<2^(5*j) := by
  have small : odds (5*j) r<3*j := by simpa [bad,rlt] using good
  rw [slope]
  calc
    _ < 3^(3*j) := Nat.pow_lt_pow_right (by decide) small
    _ = 27^j := by rw [pow_mul]; norm_num
    _ ≤ 32^j := Nat.pow_le_pow_left (by decide) j
    _ = 2^(5*j) := by rw [pow_mul]; norm_num

private theorem iter_bound (k n : ℕ) : shortcutStep^[k] n ≤ 2^k*n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have S (x : ℕ) : shortcutStep x≤2*x := by unfold shortcutStep; split <;> omega
    rw [iterate_succ_apply',pow_succ']; exact (S _).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 ih)

/-- An explicit common cutoff applies to all good residue classes. -/
theorem good_descent {j n : ℕ} (good : n%2^(5*j) ∉ bad j) (large : 2^(15*j)≤ n) :
    shortcutStep^[5*j] n < n := by
  let m := 2^(5*j)
  let r := n%m
  let t := n/m
  have mp : 0< m := by dsimp [m]; positivity
  have lr : r< m := Nat.mod_lt n mp
  have sc : shortcutSlope (5*j) r< m := good_slope lr good
  have big : m*m≤ t := by
    apply (Nat.le_div_iff_mul_le mp).mpr
    simpa only [m,←pow_add,show 5*j+5*j+5*j=15*j by omega] using large
  have it : shortcutStep^[5*j] r< t := (iter_bound _ _).trans_lt ((Nat.mul_lt_mul_of_pos_left lr mp).trans_le big)
  have hn : r+m*t=n := Nat.mod_add_div ..
  rw [←hn,shortcutIterate_add_pow]
  have cmp := Nat.mul_le_mul_right t (show shortcutSlope (5*j) r+1≤ m by omega)
  rw [Nat.add_mul,one_mul] at cmp
  omega

/-- The fraction of bad residues is at most (243/256)^j. -/
theorem fraction_bound (j : ℕ) : ((bad j).card:ℚ)/2^(5*j) ≤ (243/256:ℚ)^j := by
  have hc : ((bad j).card:ℚ)*2^(3*j) ≤ 3^(5*j) := by exact_mod_cast count_bound j
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_le_mul_of_nonneg_right hc (show 0≤(2:ℚ)^(5*j) by positivity)
  rw [mul_assoc,←pow_add,show 3*j+5*j=8*j by omega,pow_mul (2:ℚ) 8,pow_mul (3:ℚ) 5] at h
  norm_num at h
  exact h

/-- Any prescribed positive rational error is achievable with one finite block. -/
theorem arbitrary_accuracy {ε : ℚ} (he : 0<ε) :
    ∃ j : ℕ, ((bad j).card:ℚ)/2^(5*j)<ε ∧
      ∀ n≥2^(15*j), n%2^(5*j)∉bad j → shortcutStep^[5*j] n< n := by
  obtain ⟨j,h⟩ := exists_pow_lt_of_lt_one he (by norm_num : (243/256:ℚ)<1)
  exact ⟨j,(fraction_bound j).trans_lt h,fun _ large good => good_descent good large⟩

/-- A single finite period and cutoff for any requested reciprocal error. -/
theorem periodic_cover (d : ℕ) : ∃ (m B : ℕ) (A : Finset ℕ), 0< m ∧ (2*d+1)*A.card≤ m ∧
    ∀ n≥B, (∀ k, n≤ shortcutStep^[k] n) → n%m∈A := by
  have pos : (0:ℚ)<(2*d+1:ℕ) := by positivity
  obtain ⟨j,frac,yes⟩ := arbitrary_accuracy (show (0:ℚ)<1/(2*d+1:ℕ) by positivity)
  have bound := (div_lt_div_iff₀ (by positivity) pos).mp frac
  refine ⟨2^(5*j),2^(15*j),bad j,by positivity,?_,?_⟩
  · exact_mod_cast (show (2*d+1:ℕ)*((bad j).card:ℚ) ≤ (2:ℚ)^(5*j) by
      push_cast at bound ⊢; linarith only [bound])
  · intro n large none
    by_contra hn
    exact (not_lt_of_ge (none (5*j))) (yes n large hn)

#print axioms periodic_cover
#print axioms arbitrary_accuracy
end CollatzConjecture.TriplingIntervalParityDensity

-- ===== TriplingAffineStrongDensity (packet module) =====
namespace CollatzConjecture.TriplingAffineStrongDensity
open Function Finset TriplingIntervalParityDensity TriplingDensity

/-- The same parity filter eventually forces any prescribed integer contraction. -/
private theorem strongSlope (C : ℕ) {j r : ℕ} (large : 5*C≤ j) (hr : r<2^(5*j))
    (good : r∉bad j) : C*shortcutSlope (5*j) r<2^(5*j) := by
  have small : odds (5*j) r<3*j := by simpa [bad,hr] using good
  have bound : C*27^j < 32^j := by
    have initial : C*27^(5*C) < 32^(5*C) := calc
      _ < 2^C*27^(5*C) := Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (by positivity)
      _ = (2*27^5)^C := by rw [mul_pow,pow_mul]
      _ ≤ (32^5)^C := Nat.pow_le_pow_left (by decide : 2*27^5≤32^5) _
      _ = _ := (pow_mul ..).symm
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le large
    rw [pow_add,pow_add,←Nat.mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right initial (by positivity : 0<(27:ℕ)^d)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 27≤32) d))
  rw [slope]
  calc
    C*3^(odds (5*j) r) ≤ C*3^(3*j) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small.le)
    _ = C*27^j := by rw [pow_mul]; norm_num
    _ < 32^j := bound
    _ = 2^(5*j) := by rw [pow_mul]; norm_num

theorem strongDescent (C : ℕ) {j n : ℕ} (hj : 5*C≤ j) (good : n%2^(5*j)∉bad j)
    (large : (C+1)*(2^(5*j))*(2^(5*j))*(2^(5*j))≤ n) : C*shortcutStep^[5*j] n< n := by
  let m := 2^(5*j)
  let r := n%m
  let t := n/m
  have mp : 0< m := by dsimp [m]; positivity
  have lr : r< m := Nat.mod_lt n mp
  have sc : C*shortcutSlope (5*j) r< m := strongSlope C hj lr good
  have big : (C+1)*m*m≤ t := (Nat.le_div_iff_mul_le mp).mpr large
  have it : C*shortcutStep^[5*j] r< t := calc
    _ ≤ C*(m*r) := Nat.mul_le_mul_left _ (iter_bound _ _)
    _ ≤ C*(m*m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lr.le)
    _ < (C+1)*(m*m) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self C) (Nat.mul_pos mp mp)
    _ = (C+1)*m*m := (Nat.mul_assoc ..).symm
    _ ≤ t := big
  have hn : r+m*t=n := Nat.mod_add_div ..
  rw [←hn,shortcutIterate_add_pow,Nat.mul_add,←Nat.mul_assoc]
  have cmp := Nat.mul_le_mul_right t (show C*shortcutSlope (5*j) r+1≤ m by omega)
  rw [Nat.add_mul,one_mul] at cmp
  omega

def noDeepDescent (C : ℕ) : Set ℕ := {n | ∀ i : ℕ, n≤ C*shortcutStep^[i] n}

theorem deepDescent_zeroDensity (C : ℕ) : ZeroDensity (noDeepDescent C) := by
  apply zeroDensity_of_periodic_covers
  intro d
  have pos : (0:ℚ)<(2*d+1:ℕ) := by positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show (0:ℚ)<1/(2*d+1:ℕ) by positivity) (by norm_num : (243/256:ℚ)<1)
  let j := k+5*C
  have frac : ((bad j).card:ℚ)/2^(5*j)<1/(2*d+1:ℕ) :=
    (fraction_bound j).trans_lt ((pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤243/256)
      (by norm_num) (by dsimp [j];omega : k≤ j)).trans_lt hk)
  have bound := (div_lt_div_iff₀ (by positivity) pos).mp frac
  let m := 2^(5*j)
  refine ⟨m,(C+1)*m*m*m,bad j,by dsimp [m];positivity,?_,?_⟩
  · dsimp [m]
    exact_mod_cast (show (2*d+1:ℕ)*((bad j).card:ℚ)≤(2:ℚ)^(5*j) by
      push_cast at bound ⊢; linarith only [bound])
  · intro n large none
    by_contra hn
    exact (not_lt_of_ge (none (5*j))) (strongDescent C (by dsimp [j];omega : 5*C≤ j) hn large)

#print axioms deepDescent_zeroDensity
end CollatzConjecture.TriplingAffineStrongDensity

-- ===== TriplingAffineOrdinaryReceivers (packet module) =====
namespace CollatzConjecture.TriplingAffineOrdinaryReceivers
open Function TriplingDensity TriplingAffineStrongDensity TriplingChargedClassRank
open TriplingLowClockTree (NCover)

/-- Parameters for which this arm is still required. Constant arms can be paid for
directly once the original parent has grown large enough. -/
def armException (C a b : ℕ) : Set ℕ :=
  if b=0 then {k | k≤38*a} else affineImage (noDeepDescent C) a b 0 1

def factor (a b c d : ℕ) := 38*(a+b+c+d+1)

def exceptional (a b c d : ℕ) : Set ℕ :=
  ({0} : Set ℕ) ∪ armException (factor a b c d) a b ∪ armException (factor a b c d) c d

private theorem finitePrefix (M : ℕ) : ZeroDensity {k : ℕ | k≤ M} := by
  apply zeroDensity_of_periodic_covers
  intro d
  refine ⟨1,M+1,∅,by decide,by simp,?_⟩
  intro n hn h
  exact False.elim ((Nat.not_succ_le_self M) (hn.trans h))

private theorem arm_zeroDensity (C a b : ℕ) : ZeroDensity (armException C a b) := by
  by_cases hb : b=0
  · simpa [armException,hb] using finitePrefix (38*a)
  · simpa [armException,hb] using (deepDescent_zeroDensity C).affine a b 0 1 (by omega : 0< b)

theorem exceptional_zeroDensity (a b c d : ℕ) : ZeroDensity (exceptional a b c d) :=
  ((zeroDensity_singleton 0).union (arm_zeroDensity _ _ _)).union (arm_zeroDensity _ _ _)

private theorem positive (j n : ℕ) (p : 0< n) : 0< shortcutStep^[j] n := by
  have stepPos (x : ℕ) (hx : 0< x) : 0< shortcutStep x := by
    unfold shortcutStep
    split
    · rename_i even
      obtain ⟨z,hz⟩ := even
      omega
    · omega
  induction j with
  | zero => exact p
  | succ j ih => rw [iterate_succ_apply']; exact stepPos _ ih

private theorem label {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem arm {a b scale k : ℕ} (pos : 0< a+b) (le : a+b≤ scale) (pk : 0< k)
    (good : k∉armException (38*scale) a b) :
    ∃ i : ℕ, 0< shortcutStep^[i] (a+b*k) ∧ 38*shortcutStep^[i] (a+b*k)< k := by
  have bk : b≤ b*k := by simpa using (Nat.mul_le_mul_left b (show 1≤ k by omega))
  have ak : a≤ a*k := by simpa using (Nat.mul_le_mul_left a (show 1≤ k by omega))
  have start : 0< a+b*k := by omega
  by_cases hb : b=0
  · subst b
    have large : 38*a< k := by simpa [armException] using good
    exact ⟨0,by simpa using start,by simpa using large⟩
  · have contracts : ¬ ∀ i : ℕ, a+b*k≤(38*scale)*shortcutStep^[i] (a+b*k) := by
      intro none
      apply good
      rw [armException,if_neg hb]
      exact ⟨k,none,by simp⟩
    push Not at contracts
    obtain ⟨i,hi⟩ := contracts
    have upper : a+b*k≤ scale*k := calc
      _ ≤ a*k+b*k := Nat.add_le_add_right ak _
      _ = (a+b)*k := (Nat.add_mul ..).symm
      _ ≤ scale*k := Nat.mul_le_mul_right _ le
    have cheap : scale*(38*shortcutStep^[i] (a+b*k))< scale*k := by
      rw [←Nat.mul_assoc,Nat.mul_comm scale 38]
      exact hi.trans_le upper
    exact ⟨i,positive i _ start,Nat.lt_of_mul_lt_mul_left cheap⟩

/-- Every pair of positive affine cofactors has simultaneous ordinary receivers under
the original parent B=A+S*k outside an explicit set of natural density zero. Only
positive parent slope is required, and either cofactor slope may vanish. -/
theorem receivers (a b c d A S : ℕ) (p₁ : 0< a+b) (p₂ : 0< c+d) (ps : 0< S)
    {k : ℕ} (good : k∉exceptional a b c d) :
    ∃ i j : ℕ,
      0< shortcutStep^[i] (a+b*k) ∧ 38*shortcutStep^[i] (a+b*k)< A+S*k ∧
      0< shortcutStep^[j] (c+d*k) ∧ 38*shortcutStep^[j] (c+d*k)< A+S*k := by
  have pk : 0< k := by
    by_contra! n
    have : k=0 := by omega
    exact good (Or.inl (Or.inl (by simpa using this)))
  have ga : k∉armException (38*(a+b+c+d+1)) a b := fun m => good (Or.inl (Or.inr m))
  have gb : k∉armException (38*(a+b+c+d+1)) c d := fun m => good (Or.inr m)
  obtain ⟨i,pi,si⟩ := arm p₁ (by omega : a+b≤ a+b+c+d+1) pk ga
  obtain ⟨j,pj,sj⟩ := arm p₂ (by omega : c+d≤ a+b+c+d+1) pk gb
  have sk : k≤ S*k := by simpa using Nat.mul_le_mul_right k (show 1≤ S by omega)
  exact ⟨i,j,pi,by omega,pj,by omega⟩

theorem physical {bl : List (ℕ×ℕ)} {tree : NCover} (cert : gSafe bl 38 38 tree 2 1=true)
    {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (a b c d A S : ℕ)
    (p₁ : 0< a+b) (p₂ : 0< c+d) (ps : 0< S) {k : ℕ} (good : k∉exceptional a b c d)
    (below : TriplingAgreementBelowWith (rank bl) P (A+S*k)) : P (a+b*k) ↔ P (c+d*k) := by
  obtain ⟨i,j,pi,si,pj,sj⟩ := receivers a b c d A S p₁ p₂ ps good
  have floor : A+S*k≤ rank bl (A+S*k) := by unfold rank;split <;> omega
  have lower := interval_of cert hp (prices bl) below pi (si.trans_le floor)
  have upper := interval_of cert hp (prices bl) below pj (sj.trans_le floor)
  exact ((label hp i _).trans lower).trans ((label hp j _).trans upper).symm

/-- One callback on the explicit density-zero set suffices for the full progression. -/
theorem sufficient {bl : List (ℕ×ℕ)} {tree : NCover} (cert : gSafe bl 38 38 tree 2 1=true)
    {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (a b c d A S : ℕ)
    (p₁ : 0< a+b) (p₂ : 0< c+d) (ps : 0< S)
    (callback : ∀ k∈exceptional a b c d, TriplingAgreementBelowWith (rank bl) P (A+S*k) →
      (P (a+b*k) ↔ P (c+d*k))) (k : ℕ)
    (below : TriplingAgreementBelowWith (rank bl) P (A+S*k)) : P (a+b*k) ↔ P (c+d*k) := by
  by_cases h : k∈exceptional a b c d
  · exact callback k h below
  · exact physical cert hp a b c d A S p₁ p₂ ps h below

#print axioms exceptional_zeroDensity
#print axioms receivers
#print axioms sufficient
end CollatzConjecture.TriplingAffineOrdinaryReceivers

-- ===== TriplingLowClockAffineCharts (packet module) =====
namespace CollatzConjecture.TriplingLowClockAffineCharts
open TriplingAffineOrdinaryReceivers TriplingDensity TriplingChargedClassRank
open TriplingLowClockTree (NCover)

/-- Two positive cofactor progressions u=a+b*k and v=c+d*k, at B=2^depth*u. -/
structure Chart where
  g : ℕ
  depth : ℕ
  top : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def charts : List Chart := [
  ⟨2,1,3,23,72,155,486⟩,
  ⟨2,1,4,5,72,101,1458⟩,
  ⟨2,2,4,61,72,1235,1458⟩,
  ⟨2,2,5,7,72,425,4374⟩,
  ⟨2,3,5,71,72,4313,4374⟩,
  ⟨2,3,6,53,72,9659,13122⟩,
  ⟨3,0,3,91,144,307,486⟩,
  ⟨3,1,3,59,144,199,486⟩,
  ⟨3,1,4,41,144,415,1458⟩,
  ⟨3,2,4,25,144,253,1458⟩,
  ⟨3,2,5,115,144,3493,4374⟩,
  ⟨3,3,5,35,144,1063,4374⟩]

private def Chart.checked (r : Chart) : Prop :=
  r.a< r.b ∧ 0< r.a ∧ 0< r.c ∧ 0< r.b ∧ r.b=(2*2^r.g)*9 ∧
  (2*2^r.g).Coprime 9 ∧ (2*2^r.g).gcd (3^r.top)=1 ∧ Nat.gcd 9 (2^r.depth)=1 ∧
  (3^r.top*r.a)%(2*2^r.g)=(1+2^r.g)%(2*2^r.g) ∧
  (2^r.depth*r.a)%9=1 ∧ 3^r.top*r.a=1+2^r.g*r.c ∧ 3^r.top*r.b=2^r.g*r.d

private instance (r : Chart) : Decidable (Chart.checked r) := by unfold Chart.checked; infer_instance

private theorem checked (r : Chart) (hr : r∈charts) : Chart.checked r :=
  of_decide_eq_true ((List.all_eq_true.mp (by decide +kernel : charts.all (fun p => decide (Chart.checked p)) = true)) r hr)

theorem coordinates {r : Chart} (hr : r∈charts) {u v : ℕ}
    (admitted : (2^r.depth*u)%9=1) (oddV : Odd v) (shape : 3^r.top*u=1+2^r.g*v) :
    ∃ k : ℕ, u=r.a+r.b*k ∧ v=r.c+r.d*k := by
  obtain ⟨ab,_,_,_,period,crt,cm,ch,binary,ternary,base,slope⟩ := checked r hr
  obtain ⟨w,hw⟩ := oddV
  have reduced : 3^r.top*u ≡ (1+2^r.g) [MOD 2*2^r.g] := by
    rw [shape,hw]
    have eq : 1+2^r.g*(2*w+1)=(1+2^r.g)+(2*2^r.g)*w := by ring
    simp [Nat.ModEq,eq]
  have d₂ : u ≡ r.a [MOD 2*2^r.g] :=
    Nat.ModEq.cancel_left_of_coprime cm (reduced.trans (Nat.ModEq.symm binary))
  have d₃ : u ≡ r.a [MOD 9] := Nat.ModEq.cancel_left_of_coprime ch (admitted.trans ternary.symm)
  have both : u ≡ r.a [MOD r.b] := by
    rw [period]
    exact (Nat.modEq_and_modEq_iff_modEq_mul crt).mp ⟨d₂,d₃⟩
  have red : u%r.b=r.a := Eq.trans both (Nat.mod_eq_of_lt ab)
  have first : u=r.a+r.b*(u/r.b) := by rw [←red]; exact (Nat.mod_add_div ..).symm
  refine ⟨u/r.b,first,Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^r.g) ?_⟩
  have affine := congrArg (fun n : ℕ => 3^r.top*n) first
  rw [shape,Nat.mul_add,base,←Nat.mul_assoc,slope,Nat.mul_assoc] at affine
  rw [Nat.mul_add]
  omega

def parentException (r : Chart) : Set ℕ :=
  affineImage (exceptional r.a r.b r.c r.d) 0 1 (2^r.depth*r.a) (2^r.depth*r.b)

def remaining : Set ℕ := {B | ∃ r∈charts, B∈parentException r}

theorem remaining_zeroDensity : ZeroDensity remaining :=
  zeroDensity_list charts parentException (fun r _ => (exceptional_zeroDensity r.a r.b r.c r.d).affine _ _ _ _ (by decide : 0<1))

/-- A single zero-density set of original parents receives all twelve callbacks,
under any common certified rank. -/
theorem physical {bl : List (ℕ×ℕ)} {tree : NCover} (cert : gSafe bl 38 38 tree 2 1=true)
    {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) {r : Chart} (hr : r∈charts)
    {u v : ℕ} (admitted : (2^r.depth*u)%9=1) (oddV : Odd v) (shape : 3^r.top*u=1+2^r.g*v)
    (good : 2^r.depth*u∉remaining) (below : TriplingAgreementBelowWith (rank bl) P (2^r.depth*u)) :
    P u ↔ P v := by
  obtain ⟨k,hu,hv⟩ := coordinates hr admitted oddV shape
  obtain ⟨_,pa,pc,pb,_⟩ := checked r hr
  rw [hu,hv] at ⊢
  rw [hu,Nat.mul_add,←Nat.mul_assoc] at good below
  apply TriplingAffineOrdinaryReceivers.physical cert hp r.a r.b r.c r.d _ _
    (by omega) (by omega) (by positivity) (k:=k) _ below
  intro he
  exact good ⟨r,hr,k,by simpa using he,rfl⟩

#print axioms coordinates
#print axioms remaining_zeroDensity
#print axioms physical
end CollatzConjecture.TriplingLowClockAffineCharts

-- ===== TriplingCommonSparseProfiles (packet module) =====
namespace CollatzConjecture.TriplingCommonSparseProfiles
open TriplingChargedClassRank TriplingDensity TriplingLowClockAffineCharts
open TriplingLowClockTree (NCover)

abbrev Index := Nat × Nat × Nat
def tag (r : Chart) : Index := (r.g,r.depth,r.top)

/-- Exceptional positive parents on just the specified physical charts. -/
def exceptions (rows : List Index) : Set Nat :=
  {B | ∃ r ∈ charts, tag r ∈ rows ∧ B ∈ parentException r}

theorem zero_density (rows : List Index) : ZeroDensity (exceptions rows) :=
  remaining_zeroDensity.subset (by
    rintro B ⟨r,hr,_,h⟩
    exact ⟨r,hr,h⟩)

def Sparse (bl : List (Nat×Nat)) (rows : List Index) (P : Nat→Prop) : Prop :=
  ∀ d D g u v : Nat, (g,d,D) ∈ rows → Free bl (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v → (2^d*u)∈exceptions rows →
    TriplingAgreementBelowWith (rank bl) P (2^d*u) → (P u ↔ P v)

/-- Every excluded input outside the chosen exceptional set is handled directly
by the affine receivers with the interval certificate for this exact price. -/
theorem restore {bl : List (Nat×Nat)} {rows : List Index} {tree : NCover}
    (cover : rows.all (fun s => decide (s ∈ charts.map tag))=true)
    (cert : gSafe bl 38 38 tree 2 1=true)
    {P : Nat→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) (low : Sparse bl rows P)
    {d D g u v : Nat} (mem : (g,d,D)∈rows) (free : Free bl (2^d*u)) (adm : (2^d*u)%9=1)
    (ou : Odd u) (ov : Odd v) (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith (rank bl) P (2^d*u)) : P u ↔ P v := by
  by_cases exc : 2^d*u∈exceptions rows
  · exact low d D g u v mem free adm ou ov shape exc below
  · have inmap : (g,d,D) ∈ charts.map tag :=
      of_decide_eq_true (List.all_eq_true.mp cover _ mem)
    obtain ⟨r,hr,h⟩ := List.mem_map.mp inmap
    change (r.g,r.depth,r.top)=(g,d,D) at h
    obtain ⟨hg,hp2⟩ := Prod.mk.inj h
    obtain ⟨hd,hD⟩ := Prod.mk.inj hp2
    subst g; subst d; subst D
    obtain ⟨k,hu,hv⟩ := coordinates hr adm ov shape
    have pos : 0< r.a ∧ 0< r.c ∧ 0< r.b := of_decide_eq_true (List.all_eq_true.mp
      (by decide +kernel : charts.all (fun t => decide (0< t.a ∧ 0< t.c ∧ 0< t.b))=true) r hr)
    obtain ⟨pa,pc,pb⟩ := pos
    rw [hu,hv] at ⊢
    rw [hu,Nat.mul_add,←Nat.mul_assoc] at exc below
    apply TriplingAffineOrdinaryReceivers.physical cert hp r.a r.b r.c r.d _ _
      (by omega) (by omega) (by positivity) (k:=k) _ below
    intro he
    exact exc ⟨r,hr,mem,k,by simpa using he,rfl⟩

private theorem inv (n : Nat) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
  rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
  exact (shortcutReachesOne_step_iff n).symm

/-- The twelve-index callback is needed only on its own zero-density set. -/
theorem twelve (cert : TriplingClockTwoDepthFour.Certified)
    (low : Sparse TriplingClockTwoDepthFour.marks TriplingClockTwoDepthFour.profiles ReachesOne)
    (n : Nat) (pos : 0< n) : ReachesOne n := by
  obtain ⟨tree,h⟩ := cert
  apply TriplingClockTwoDepthFour.collatz ⟨tree,h⟩ _ n pos
  intro d D g u v mem free adm ou ov shape below
  exact restore (by decide +kernel) h inv low mem free adm ou ov shape below

/-- The ten-index callback is needed only on its own zero-density set. -/
theorem ten (cert : TriplingTenPhysicalCoordinates.Certified)
    (low : Sparse TriplingTenPhysicalCoordinates.marks TriplingTenPhysicalCoordinates.profiles ReachesOne)
    (n : Nat) (pos : 0< n) : ReachesOne n := by
  obtain ⟨tree,h⟩ := cert
  apply TriplingTenPhysicalCoordinates.collatz ⟨tree,h⟩ _ n pos
  intro d D g u v mem free adm ou ov shape below
  exact restore (by decide +kernel) h inv low mem free adm ou ov shape below

/-- The nine-index callback is needed only on its own zero-density set. -/
theorem nine (cert : TriplingClockTwoNine.Certified)
    (low : Sparse TriplingClockTwoNine.marks TriplingClockTwoNine.profiles ReachesOne)
    (n : Nat) (pos : 0< n) : ReachesOne n := by
  obtain ⟨tree,h⟩ := cert
  apply TriplingClockTwoNine.collatz ⟨tree,h⟩ _ n pos
  intro d D g u v mem free adm ou ov shape below
  exact restore (by decide +kernel) h inv low mem free adm ou ov shape below

#print axioms zero_density
#print axioms restore
#print axioms twelve
#print axioms ten
#print axioms nine
end CollatzConjecture.TriplingCommonSparseProfiles

-- ===== TriplingSparseWeightedPressure (packet module) =====
namespace CollatzConjecture.TriplingSparseWeightedPressure
open Function Finset TriplingDensity TriplingIntervalParityDensity TriplingAffineStrongDensity
open TriplingLowClockAffineCharts TriplingAffineOrdinaryReceivers

/-- Uniform affine error bound controlled by the actual number of odd steps. -/
theorem iterate_affine_bound (k n : ℕ) :
    2^k * shortcutStep^[k] n ≤ 3^(odds k n)*(n+2^k) := by
  induction k generalizing n with
  | zero => simp [odds]
  | succ k ih =>
    let m := 2^k
    have hm : 0< m := by dsimp [m]; positivity
    have one : 2*(shortcutStep n+m) ≤ 3^(n%2)*(n+2*m) := by
      unfold shortcutStep
      split
      next ev => rw [Nat.even_iff.mp ev]; simp; omega
      next ne =>
        have odd : n%2=1 := by have := mt Nat.even_iff.mpr ne; omega
        rw [odd,pow_one]; omega
    rw [iterate_succ_apply,odds,pow_add,pow_succ']
    calc
      _ = 2*(2^k * shortcutStep^[k] (shortcutStep n)) := by ring
      _ ≤ 2*(3^(odds k (shortcutStep n))*(shortcutStep n+m)) :=
        Nat.mul_le_mul_left _ (ih _)
      _ = 3^(odds k (shortcutStep n))*(2*(shortcutStep n+m)) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ one).trans_eq (by dsimp [m]; ring)

/-- A cofactor which never contracts by C must maintain this odd-step
pressure at every length k for which its starting value covers the period. -/
theorem odd_pressure (C k n : ℕ) (exc : n∈noDeepDescent C) (large : 2^k≤ n) :
    2^k ≤ 2*C*3^(odds k n) := by
  have pos : 0< n := (by positivity : 0<2^k).trans_le large
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    2^k*n ≤ 2^k*(C*shortcutStep^[k] n) := Nat.mul_le_mul_left _ (exc k)
    _ = C*(2^k*shortcutStep^[k] n) := by ring
    _ ≤ C*(3^(odds k n)*(n+2^k)) := Nat.mul_le_mul_left _ (iterate_affine_bound k n)
    _ ≤ C*(3^(odds k n)*(n+n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left large _))
    _ = _ := by ring

/-- A finite parity word tests an entire residue progression for forced contraction. -/
theorem residue_descent {C k v r : ℕ} (large : 2^k≤ v) (residue : v%2^k=r)
    (small : 2*C*3^(odds k r)<2^k) : ∃ i : ℕ, C*shortcutStep^[i] v< v := by
  by_contra! fail
  have h := odd_pressure C k v fail large
  have shift := periodic k (v%2^k) (v/2^k)
  rw [Nat.mod_add_div,residue] at shift
  rw [shift] at h
  exact (Nat.not_le_of_lt small) h

private abbrev M : ℕ := 13803492693581127574869511724554050904902217944340773110325048447598592
private abbrev Q : ℕ := 4280696245648470793688583514194251503036968461611279084153925836637
private def frequent (j : ℕ) := (range (M^j)).filter fun n => 147*j ≤ odds (233*j) n


private def moment (k n : ℕ) : ℕ :=
  12^(odds k n) * 7^(k - odds k n)

private theorem odds_le (k n : ℕ) : odds k n ≤ k := by
  induction k generalizing n with
  | zero => simp [odds]
  | succ k ih =>
    rw [odds]; have := ih (shortcutStep n); omega

private theorem moment_step (k n : ℕ) :
    moment (k+1) n = moment k n * (if (shortcutStep^[k] n)%2=0 then 7 else 12) := by
  have bound := odds_le k n
  unfold moment
  rw [append_bit]
  split
  next even =>
    rw [even,Nat.add_zero,show k+1-odds k n=(k-odds k n)+1 by omega,pow_succ]
    ac_rfl
  next notEven =>
    have odd : (shortcutStep^[k] n)%2=1 := by omega
    rw [odd,show k+1-(odds k n+1)=k-odds k n by omega,pow_succ]
    ac_rfl

private theorem pair_weighted (k n : ℕ) :
    moment (k+1) n + moment (k+1) (n+2^k) = 19*moment k n := by
  have shift := shortcutIterate_add_pow k n 1
  have od := periodic k n 1
  simp only [mul_one] at shift od
  have same : moment k (n+2^k)=moment k n := by simp only [moment,od]
  have odd : 3^(odds k n)%2=1 := by
    induction odds k n with
    | zero => decide
    | succ j ih => rw [pow_succ,Nat.mul_mod,ih]
  rw [moment_step,moment_step,same,shift,slope]
  split <;> split <;> omega

private theorem weighted_sum (k : ℕ) : ∑ n∈range (2^k), moment k n = 19^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2^(k+1)=2^k+2^k by ring,sum_range_add,←sum_add_distrib]
    simp_rw [Nat.add_comm (2^k),pair_weighted]
    rw [←mul_sum,ih,pow_succ']

private theorem weight_lower (k s o : ℕ) (le₁ : s≤ o) (le₂ : o≤ k) :
    12^s*7^(k-s) ≤ 12^o*7^(k-o) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le₁
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le₂
  have sm : s+j+d-s=j+d := by omega
  rw [sm,show s+j+d-(s+j)=d by omega,pow_add,pow_add]
  simpa only [←Nat.mul_assoc] using
    Nat.mul_le_mul_right (7^d) (Nat.mul_le_mul_left (12^s) (Nat.pow_le_pow_left (by decide : 7≤12) j))

private theorem frequent_count (j : ℕ) : (frequent j).card ≤ Q^j := by
  have positive : 0<12^(147*j)*7^(86*j) := by positivity
  apply Nat.le_of_mul_le_mul_right _ positive
  have mrep : M^j=2^(233*j) := by rw [pow_mul]; rfl
  calc
    _ = ∑ _r ∈ frequent j, (12^(147*j)*7^(86*j)) := by simp
    _ ≤ ∑ r ∈ frequent j, moment (233*j) r := by
      apply sum_le_sum; intro r hr
      have h := weight_lower (233*j) (147*j) (odds (233*j) r) (mem_filter.mp hr).2 (odds_le _ _)
      exact (by simpa only [moment,show 233*j-147*j=86*j by omega] using h)
    _ ≤ ∑ r ∈ range (M^j), moment (233*j) r :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
    _ = 19^(233*j) := by rw [mrep,weighted_sum]
    _ ≤ _ := by
      rw [pow_mul (19:ℕ),pow_mul (12:ℕ),pow_mul (7:ℕ),←mul_pow,←mul_pow]
      exact Nat.pow_le_pow_left (by decide +kernel : 19^233 ≤ Q*(12^147*7^86)) _

private theorem needs_frequent (C j v : ℕ) (late : 96*(2*C)≤ j) (big : M^j≤ v)
    (exc : v∈noDeepDescent C) : v%(M^j)∈frequent j := by
  have hp : 0< M^j := by positivity
  have mrep : M^j=2^(233*j) := by rw [pow_mul]; rfl
  have eqodd : odds (233*j) v = odds (233*j) (v%(M^j)) := by
    rw [mrep]
    have p := periodic (233*j) (v%2^(233*j)) (v/2^(233*j))
    rwa [Nat.mod_add_div] at p
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (Nat.mod_lt _ hp),?_⟩
  by_contra! few
  have initial : (2*C)*(3^147)^(96*(2*C)) < M^(96*(2*C)) := calc
    _ < 2^(2*C)*(3^147)^(96*(2*C)) :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
    _ = (2*(3^147)^96)^(2*C) := by rw [mul_pow,pow_mul (3^147:ℕ) 96]
    _ ≤ (M^96)^(2*C) := Nat.pow_le_pow_left (by decide +kernel) _
    _ = _ := (pow_mul ..).symm
  have margin : (2*C)*(3^147)^j < M^j := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le late
    rw [pow_add,pow_add,←Nat.mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right initial (by positivity : 0<(3^147:ℕ)^d)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide +kernel) d))
  have lower := odd_pressure C (233*j) v exc (mrep ▸ big)
  rw [←mrep,eqodd] at lower
  have upper := (Nat.mul_le_mul_left (2*C) (Nat.pow_le_pow_right (by decide : 0<3) few.le))
  rw [pow_mul] at upper
  exact (Nat.not_le_of_lt margin) (lower.trans upper)

private theorem shell {E : Set ℕ} {B m : ℕ} {A : Finset ℕ}
    (cover : ∀ v≥B, v∈E → v%m∈A) (n : ℕ) :
    countBelow E n ≤ countBelow E B+(n/m+1)*A.card := by
  let small : Set ℕ := {v | v∈E ∧ v< B}
  let large : Set ℕ := {v | v%m∈A}
  have inc : E⊆small∪large := fun v hv => by
    by_cases early : v< B
    · exact Or.inl ⟨hv,early⟩
    · exact Or.inr (cover _ (by omega) hv)
  have early : countBelow small n ≤ countBelow E B := by
    apply Finset.card_le_card; intro x hx
    have pr : x∈E ∧ x< B := (mem_below.mp hx).2
    exact mem_below.mpr ⟨pr.2,pr.1⟩
  exact ((count_mono inc n).trans (count_union small large n)).trans
    (Nat.add_le_add early (count_periodic m n A))

def GeometricBound (E : Set ℕ) : Prop :=
  ∃ K J : ℕ, ∀ j ≥ J, countBelow E (M^j) ≤ K*Q^j

private theorem count_length (E : Set ℕ) {n m : ℕ} (h : n≤ m) :
    countBelow E n ≤ countBelow E m := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨lt,mem⟩ := mem_below.mp hx
  exact mem_below.mpr ⟨lt.trans_le h,mem⟩

theorem deep (C : ℕ) : GeometricBound (noDeepDescent C) := by
  let J := 96*(2*C)
  let E := noDeepDescent C
  let K := countBelow E (M^J) + (M+1)
  have hK : M+1≤ K := by dsimp [K]; omega
  refine ⟨K,J,fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base =>
    exact (Nat.le_add_right _ _).trans (by simpa using Nat.mul_le_mul_left K (Nat.one_le_pow J Q (by decide)))
  | succ j hj ih =>
    have part := shell (needs_frequent C j · hj) (M^(j+1))
    have quot : M^(j+1)/M^j=M := by rw [pow_succ',Nat.mul_div_cancel _ (by positivity)]
    rw [quot] at part
    calc
      _ ≤ _ := part
      _ ≤ K*Q^j + (M+1)*Q^j :=
        Nat.add_le_add ih (Nat.mul_le_mul_left _ (frequent_count j))
      _ = (K+(M+1))*Q^j := (Nat.add_mul ..).symm
      _ ≤ (K+K)*Q^j := Nat.mul_le_mul_right _ (Nat.add_le_add_left hK _)
      _ ≤ (K*Q)*Q^j := Nat.mul_le_mul_right _ (by rw [←Nat.mul_two]; exact Nat.mul_le_mul_left _ (by decide))
      _ = K*Q^(j+1) := by rw [pow_succ',Nat.mul_assoc]

theorem GeometricBound.sub {E F : Set ℕ} (h : GeometricBound F) (s : E⊆F) :
    GeometricBound E := by
  obtain ⟨K,J,b⟩ := h
  exact ⟨K,J,fun j l => (count_mono s _).trans (b j l)⟩

theorem GeometricBound.union {E F : Set ℕ} (he : GeometricBound E) (hf : GeometricBound F) :
    GeometricBound (E∪F) := by
  obtain ⟨a,i,ha⟩ := he
  obtain ⟨b,k,hb⟩ := hf
  refine ⟨a+b,max i k,fun j le => ?_⟩
  rw [Nat.add_mul]
  exact (count_union ..).trans (Nat.add_le_add (ha _ ((le_max_left ..).trans le))
    (hb _ ((le_max_right ..).trans le)))

private theorem initial_segment (v : ℕ) : GeometricBound {k : ℕ | k≤ v} := by
  refine ⟨v+1,0,fun j _ => ?_⟩
  have cap : countBelow {k : ℕ | k≤ v} (M^j) ≤ v+1 := by
    rw [←Finset.card_range (v+1)]
    apply Finset.card_le_card
    intro x h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_below.mp h).2)
  exact cap.trans (by simpa using Nat.mul_le_mul_left (v+1) (show 1≤ Q^j by exact Nat.one_le_pow _ _ (by decide)))

private theorem single (v : ℕ) : GeometricBound ({v} : Set ℕ) :=
  (initial_segment v).sub (by intro x h; have : x=v := h; exact this.le)

theorem GeometricBound.affine {E : Set ℕ} (h : GeometricBound E)
    (A S x y : ℕ) (hs : 0< S) : GeometricBound (affineImage E A S x y) := by
  by_cases hy : y=0
  · apply (single x).sub
    rintro v ⟨k,_,Eq⟩; simpa [hy] using Eq
  obtain ⟨K,J,b⟩ := h
  let L := A+S
  have capL : L≤ M^L :=
    (Nat.lt_two_pow_self (n:=L)).le.trans (Nat.pow_le_pow_left (by decide) L)
  refine ⟨K*Q^L,J,fun j le => ?_⟩
  have ha : A≤ A*M^j := by simpa using Nat.mul_le_mul_left A (show 1≤ M^j by exact Nat.one_le_pow _ _ (by decide))
  have cap : A+S*M^j ≤ M^(L+j) := calc
    _ ≤ L*M^j := by dsimp [L]; rw [Nat.add_mul]; omega
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ capL
  calc
    _ ≤ _ := count_affine (E:=E) (A:=A) (x:=x) hs (Nat.pos_of_ne_zero hy) _
    _ ≤ _ := count_length E cap
    _ ≤ _ := b (L+j) (by omega)
    _ = _ := by rw [pow_add,Nat.mul_assoc]

private theorem arm (C a b : ℕ) : GeometricBound (armException C a b) := by
  by_cases zero : b=0
  · simpa [armException,zero] using initial_segment (38*a)
  simpa [armException,zero] using (deep C).affine a b 0 1 (Nat.pos_of_ne_zero zero)

private theorem pair (a b c d : ℕ) : GeometricBound (exceptional a b c d) :=
  ((single 0).union (arm _ _ _)).union (arm _ _ _)

private theorem finite {ι : Type*} (xs : List ι) (f : ι→Set ℕ)
    (h : ∀ x∈xs, GeometricBound (f x)) : GeometricBound {v | ∃ x∈xs, v∈f x} := by
  induction xs with
  | nil => exact (single 0).sub (by simp)
  | cons x tail ih =>
    apply ((h x (by simp)).union (ih (fun y hy => h y (by simp [hy])))).sub
    rintro v ⟨y,mem,val⟩
    rcases List.mem_cons.mp mem with rfl|ht
    · exact Or.inl val
    · exact Or.inr ⟨y,ht,val⟩

theorem parents (rows : List TriplingCommonSparseProfiles.Index) :
    GeometricBound (TriplingCommonSparseProfiles.exceptions rows) := by
  apply (finite charts parentException (fun r _ => (pair r.a r.b r.c r.d).affine
    0 1 (2^r.depth*r.a) (2^r.depth*r.b) (by decide))).sub
  rintro v ⟨r,mem,_,h⟩
  exact ⟨r,mem,h⟩

/-- Every sufficiently long initial interval has O(n^(19/20)) exceptions.
Integer powers express this estimate without rounding or real logarithms. -/
theorem power {E : Set ℕ} (h : GeometricBound E) :
    ∃ K N : ℕ, ∀ n ≥ N, (countBelow E n)^20 ≤ K*n^19 := by
  obtain ⟨K,J,b⟩ := h
  refine ⟨(K*Q)^20,M^J,fun n le => ?_⟩
  let j := Nat.log M n
  have positive : n≠0 := Nat.ne_of_gt ((by positivity : 0< M^J).trans_le le)
  have left : M^j ≤ n := Nat.pow_log_le_self _ positive
  have right : n ≤ M^(j+1) := (Nat.lt_pow_succ_log_self (by decide : 1< M) n).le
  have jlarge : J≤ j := Nat.le_log_of_pow_le (by decide) le
  have c := (count_length E right).trans (b (j+1) (by omega))
  have c' : countBelow E n ≤ (K*Q)*Q^j := by
    simpa only [pow_succ',Nat.mul_assoc] using c
  have cmp : Q^20≤ M^19 := by decide +kernel
  have d : (Q^j)^20 ≤ n^19 := calc
    _ = (Q^20)^j := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (M^19)^j := Nat.pow_le_pow_left cmp j
    _ = (M^j)^19 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left left 19
  calc
    _ ≤ _ := Nat.pow_le_pow_left c' 20
    _ = (K*Q)^20*(Q^j)^20 := by rw [mul_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ d

theorem parents_power (rows : List TriplingCommonSparseProfiles.Index) :
    ∃ K N : ℕ, ∀ n ≥ N,
      (countBelow (TriplingCommonSparseProfiles.exceptions rows) n)^20 ≤ K*n^19 :=
  power (parents rows)

#print axioms iterate_affine_bound
#print axioms odd_pressure
#print axioms residue_descent
#print axioms deep
#print axioms parents_power
end CollatzConjecture.TriplingSparseWeightedPressure

-- ===== TriplingJoint224225Sparse (packet module) =====
namespace CollatzConjecture.TriplingJoint224225Sparse
open TriplingJoint224225Seven TriplingDensity
open TriplingCommonSparseProfiles (Sparse exceptions)
open TriplingLowClockTree (NCover)

/-- Count in the original physical parent B, on the seven simultaneous charts. -/
theorem exceptional_count :
    ∃ K N : ℕ, ∀ n ≥ N, (countBelow (exceptions profiles) n)^20 ≤ K*n^19 :=
  TriplingSparseWeightedPressure.parents_power profiles

/-- The simultaneous 38-interval is a separate explicit hypothesis. -/
theorem collatz_of_sparse
    (interval : ∃ t : NCover, TriplingChargedClassRank.gSafe marks 38 38 t 2 1=true)
    (low : Sparse marks profiles ReachesOne) (n : ℕ) (positive : 0< n) : ReachesOne n := by
  apply TriplingJoint224225Seven.collatz interval _ n positive
  obtain ⟨tree,ok⟩ := interval
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  intro d D g u v mem free adm ou ov shape below
  exact TriplingCommonSparseProfiles.restore (by decide +kernel) ok inv low
    mem free adm ou ov shape below

#print axioms exceptional_count
#print axioms collatz_of_sparse
end CollatzConjecture.TriplingJoint224225Sparse
