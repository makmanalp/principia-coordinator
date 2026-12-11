import Collatz.Community.Ledger.EvenHelperScarcity
import Collatz.Community.Ledger.OneFamilyEvenCoverLow0
import Collatz.Community.Ledger.DirectedFourCofactorTransfer

/-! # Physically paid even callbacks close by strict size recursion

On the even-index half c = 10+288k, `Paid c` asks, within the clock horizon
max 768 (log2 c), for a synchronous contact (as in `Accepted`) or for two
separate positive endpoints x, y of the arms of c and 9c−1 with
196609·x ≤ c and 196609·y ≤ c. Through `EvenCoverCert.invariant_below_of_low0`
each endpoint needs only the even comparisons at sources
10+288k < 196609·x ≤ c, which are strictly smaller. So strong induction on c
discards every Paid callback, for every shortcut-invariant label.
`Accepted` implies `Paid`, so the residual inherits the 19/20 saving. -/
namespace CollatzConjecture.EvenCallbackSizeRecursion

/-- Separate positive endpoints whose sizes pay the even-index cover at c itself. -/
def ends (c i j : ℕ) : Bool :=
  let x:=shortcutStep^[i] c
  let y:=shortcutStep^[j] (9*c-1)
  decide (0<x ∧ 0<y ∧ 196609*x ≤ c ∧ 196609*y ≤ c)

/-- The physical size test on an even callback: a synchronous contact, or two
separate positive endpoints at the physical price 196609, within the clock
horizon max 768 (log2 c). -/
def Paid (c : ℕ) : Bool :=
  (List.range (max 768 c.log2+1)).any (EvenCoverParentDensity.contact c) ||
    (List.range (max 768 c.log2+1)).any fun i =>
      (List.range (max 768 c.log2+1)).any (ends c i)

private theorem budget_large : 196609 ≤ CommonRankParentTail.budget := by decide +kernel

/-- Every input accepted by the existing common-clock classifier is Paid. -/
theorem accepted_paid {c : ℕ} (h : EvenCoverParentDensity.Accepted c = true) : Paid c = true := by
  unfold EvenCoverParentDensity.Accepted at h
  unfold Paid
  rcases Bool.or_eq_true_iff.mp h with r|k
  · unfold EvenCoverParentDensity.Ready at r
    obtain ⟨j,mem,t⟩:=List.any_eq_true.mp r
    unfold EvenCoverParentDensity.test at t
    obtain ⟨a,b,p,q⟩:=of_decide_eq_true t
    have big := budget_large
    apply Bool.or_eq_true_iff.mpr; right
    apply List.any_eq_true.mpr
    refine ⟨j,mem,List.any_eq_true.mpr ⟨j,mem,?_⟩⟩
    unfold ends
    apply decide_eq_true
    refine ⟨a,b,?_,?_⟩
    · exact ((Nat.mul_le_mul_right _ big).trans p.le)
    · exact ((Nat.mul_le_mul_right _ big).trans q.le)
  · exact Bool.or_eq_true_iff.mpr (Or.inl k)

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply'];exact ih.trans (inv _)

/-- A Paid even callback needs only the comparisons at strictly smaller
even sources. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {c : ℕ}
    (paid : Paid c = true)
    (smaller : ∀ k, 10+288*k < c → (P (10+288*k) ↔ P (9*(10+288*k)-1))) :
    P c ↔ P (9*c-1) := by
  unfold Paid at paid
  rcases Bool.or_eq_true_iff.mp paid with hit|sep
  · obtain ⟨j,_,h⟩:=List.any_eq_true.mp hit
    exact EvenCoverParentDensity.direct inv h
  · obtain ⟨i,_,h⟩:=List.any_eq_true.mp sep
    obtain ⟨j,_,h⟩:=List.any_eq_true.mp h
    unfold ends at h
    obtain ⟨px,py,cx,cy⟩:=of_decide_eq_true h
    have one (z : ℕ) (pz : 0<z) (cz : 196609*z ≤ c) : P z ↔ P 1 :=
      EvenCoverCert.invariant_below_of_low0 inv z
        (fun k hk => smaller k (by omega)) z pz le_rfl
    exact ((label inv i c).trans (one _ px cx)).trans
      ((label inv j (9*c-1)).trans (one _ py cy)).symm

/-- Universal agreement on the even-index half is equivalent to agreement
on its unpaid callbacks alone. -/
theorem low0_iff_unpaid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ k, P (10+288*k) ↔ P (9*(10+288*k)-1)) ↔
      (∀ k, Paid (10+288*k) ≠ true → (P (10+288*k) ↔ P (9*(10+288*k)-1))) := by
  refine ⟨fun h k _ => h k, fun h k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases p : Paid (10+288*k) = true
    · exact pay inv p (fun m hm => ih m (by omega))
    · exact h k p

/-- An exact Collatz criterion on the unpaid even callbacks. -/
theorem collatz_iff_unpaid :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ k, Paid (10+288*k) ≠ true →
        (ReachesOne (10+288*k) ↔ ReachesOne (9*(10+288*k)-1)) := by
  rw [EvenCoverCert.collatz_iff_low0]
  exact low0_iff_unpaid OneFamilyChainEndToEnd.reachesOne_shortcut_invariant

/-- The unpaid callbacks up to X. -/
def unpaid (X : ℕ) : Finset ℕ := (Finset.Icc 1 X).filter fun c => Paid c ≠ true

/-- The 19/20 power saving holds for the smaller unpaid residual. -/
theorem unpaid_saving {X : ℕ} (large : WholeParentPowerBlocks.cutoff ≤ X) :
    (unpaid X).card^20 ≤ WholeParentPowerBlocks.constant*X^19 := by
  apply EvenHelperScarcity.subset large
  intro c hc
  obtain ⟨within,off⟩:=Finset.mem_filter.mp hc
  obtain ⟨pos,bound⟩:=Finset.mem_Icc.mp within
  exact ⟨pos,bound,fun acc => off (accepted_paid acc)⟩

/-- The cofinal physical low0 family c = 2^(768+6t) − 2147958 is Paid at the
separate clocks (37,42): the lower arm is 3^12·2^(a−37) − 8 and the upper arm
is 3^15·2^(a−42) − 7, both positive and within the physical price 196609. -/
theorem family_paid (t : ℕ) :
    (2^(768+6*t) - 2147958) % 288 = 10 ∧ Paid (2^(768+6*t) - 2147958) = true := by
  have hu : 2^(768+6*t) = 4398046511104 * 2^(726+6*t) := by
    rw [show 768+6*t = 42+(726+6*t) by ring, pow_add]; norm_num
  have u1 : 1 ≤ 2^(726+6*t) := Nat.one_le_two_pow
  have u9 : 2^(726+6*t) % 9 = 1 := by
    rw [show 726+6*t = 6*(121+t) by ring, pow_mul, Nat.pow_mod]; norm_num
  generalize 2^(726+6*t) = u at hu u1 u9
  rw [hu]
  refine ⟨by omega, ?_⟩
  have hx : shortcutStep^[37] (4398046511104*u - 2147958) = 17006112*u - 8 := by
    rw [show 4398046511104*u - 2147958 = 137436805514 + 2^37*(32*u-1) by norm_num; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[37] 137436805514 = 531433 by decide +kernel,
      show shortcutSlope 37 137436805514 = 531441 by decide +kernel]
    omega
  have hy : shortcutStep^[42] (9*(4398046511104*u - 2147958)-1) = 14348907*u - 7 := by
    rw [show 9*(4398046511104*u - 2147958)-1 = 39582399268313 + 2^42*(9*u-9) by norm_num; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[42] 39582399268313 = 14348900 by decide +kernel,
      show shortcutSlope 42 39582399268313 = 1594323 by decide +kernel]
    omega
  unfold Paid
  apply Bool.or_eq_true_iff.mpr; right
  have m37 : 37 ∈ List.range (max 768 (4398046511104*u - 2147958).log2+1) :=
    List.mem_range.mpr (by have := le_max_left 768 (4398046511104*u - 2147958).log2; omega)
  have m42 : 42 ∈ List.range (max 768 (4398046511104*u - 2147958).log2+1) :=
    List.mem_range.mpr (by have := le_max_left 768 (4398046511104*u - 2147958).log2; omega)
  refine List.any_eq_true.mpr ⟨37, m37, List.any_eq_true.mpr ⟨42, m42, ?_⟩⟩
  unfold ends
  apply decide_eq_true
  simp only [hx, hy]
  omega

#print axioms family_paid
#print axioms accepted_paid
#print axioms pay
#print axioms low0_iff_unpaid
#print axioms collatz_iff_unpaid
#print axioms unpaid_saving
end CollatzConjecture.EvenCallbackSizeRecursion
