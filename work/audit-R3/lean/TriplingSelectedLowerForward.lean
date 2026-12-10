import Collatz.Community.Ledger.TriplingGenuineSparseSymmetricResidual

/-! The full lower forward test on the selected parents follows from the
already accepted survival of their actual row-17311 source (@polarisli).
The two shortcut trajectories agree from parent clock four and source clock one.
-/
namespace CollatzConjecture.TriplingSelectedLowerForward
open Function TriplingOneFamilySparseRequests TriplingGenuineSparseSymmetricResidual

private theorem survivor {n x f : ℕ} (h : drops n f x=false) {i : ℕ} (hi : i≤f)
    (pos : 0 < shortcutStep^[i] x) : n ≤ shortcutStep^[i] x := by
  induction f generalizing x i with
  | zero =>
    obtain rfl : i=0 := by omega
    change 0<x at pos
    simpa [drops,pos] using h
  | succ f ih =>
    obtain ⟨now,later⟩ := Bool.or_eq_false_iff.mp h
    cases i with
    | zero =>
      change 0<x at pos
      simpa [pos] using now
    | succ i =>
      exact ih later (by omega : i≤f) pos

/-- Source survival directly excludes every economically positive lower
forward iterate, including the final allowed parent clock. -/
theorem forward_miss {s k v : ℕ} (physical : Physical s k v) :
    ¬∃ i≤(10+144*k).log2+1, 0<shortcutStep^[i] (10+144*k) ∧
      196609*shortcutStep^[i] (10+144*k) ≤ 10+144*k := by
  obtain ⟨vp,small,dyadic,_,reserve,_,_⟩ := physical
  let H := 3^s
  let B := 10+144*k
  let w := 2^H*v
  let n := 2*w-1
  have wp : 0<w := Nat.mul_pos (by positivity) vp
  have Bexpr : B=16*w-6 := by
    have id : B+6=16*w := calc
      _ = 2^(H+4)*v := dyadic
      _ = 16*w := by dsimp [w];rw [pow_add];ring
    omega
  have nplus : n+1=2*w := by dsimp [n];omega
  have base : B=8*n+2 := by omega
  have full := LowerArmSparseMembership.source_survives (36*s+334) H v reserve vp small
  have ns : 2^(H+1)*v-1=n := by dsimp [n,w];rw [pow_succ];congr 1; ring
  change drops (2^(H+1)*v-1) _ _=false at full
  rw [ns] at full
  have bp : 0<B := by dsimp [B];omega
  have window : B.log2<n.size+3 := by
    apply (Nat.log2_lt bp.ne').mpr
    rw [pow_add]
    have q := Nat.lt_size_self n
    omega
  have h1 : shortcutStep B=8*w-3 := by
    rw [Bexpr,shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega)]
    omega
  have h2 : shortcutStep (8*w-3)=12*w-4 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
    omega
  have h3 : shortcutStep (12*w-4)=6*w-2 := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega)]
    omega
  have h4 : shortcutStep (6*w-2)=3*w-1 := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega)]
    omega
  have hn : shortcutStep n=3*w-1 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)]
    omega
  have link : shortcutStep^[4] B=shortcutStep n := by
    change shortcutStep (shortcutStep (shortcutStep (shortcutStep B)))=shortcutStep n
    rw [h1,h2,h3,h4,hn]
  rintro ⟨i,clock,positive,fee⟩
  change i≤B.log2+1 at clock
  change 0<shortcutStep^[i] B at positive
  change 196609*shortcutStep^[i] B≤B at fee
  by_cases early : i<4
  · interval_cases i
    · change 196609*B≤B at fee
      omega
    · change 196609*shortcutStep B≤B at fee
      rw [h1] at fee
      omega
    · change 196609*shortcutStep (shortcutStep B)≤B at fee
      rw [h1,h2] at fee
      omega
    · change 196609*shortcutStep (shortcutStep (shortcutStep B))≤B at fee
      rw [h1,h2,h3] at fee
      omega
  · let j := i-4
    have index : i=j+4 := by dsimp [j];omega
    have eq : shortcutStep^[i] B=shortcutStep^[j+1] n := by
      rw [index,Function.iterate_add_apply,link]
      rfl
    rw [eq] at positive fee
    have inside : j+1≤n.size := by omega
    have floor := survivor full inside positive
    omega

end CollatzConjecture.TriplingSelectedLowerForward
