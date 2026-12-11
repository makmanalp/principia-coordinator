import Collatz.Community.Ledger.TriplingFullHorizonProgression
import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

/-! Full-horizon occupancy on the original sparse request table, following
@PiggeGnidde in Principia note n-7713d80952. -/

namespace CollatzConjecture.FullHorizonOccupancy

/-- Each pair is (modulus, required parent residue). -/
def ParentCylinder (cs : List (ℕ × ℕ)) (p : ℕ) : Prop :=
  ∀ c ∈ cs, p ≡ c.2 [MOD c.1]

/-- The joint modulus of the finite list of parent observations. -/
def cylinderModulus : List (ℕ × ℕ) → ℕ
  | [] => 1
  | c :: cs => Nat.lcm c.1 (cylinderModulus cs)

/-- The exact period in the parameter of a ray of stride D. -/
def cylinderPeriod (cs : List (ℕ × ℕ)) (D : ℕ) : ℕ :=
  cylinderModulus cs / Nat.gcd (cylinderModulus cs) D

theorem cylinderModulus_pos {cs : List (ℕ × ℕ)} (hp : ∀ c ∈ cs, 0 < c.1) :
    0 < cylinderModulus cs := by
  induction cs with
  | nil => decide
  | cons c cs ih =>
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (ne_of_gt (hp c (by simp)))
      (ne_of_gt (ih (fun k hk => hp k (List.mem_cons_of_mem _ hk)))))

theorem cylinderPeriod_pos {cs : List (ℕ × ℕ)} (D : ℕ) (hp : ∀ c ∈ cs, 0 < c.1) :
    0 < cylinderPeriod cs D := by
  have hm := cylinderModulus_pos hp
  exact Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left _ D)) (Nat.gcd_pos_of_pos_left D hm)

private theorem parentCylinder_cons {p : ℕ} {c : ℕ × ℕ} {cs : List (ℕ × ℕ)} :
    ParentCylinder (c :: cs) p ↔ p ≡ c.2 [MOD c.1] ∧ ParentCylinder cs p := by
  simp [ParentCylinder]

theorem parentCylinder_iff_modEq {cs : List (ℕ × ℕ)} {p u : ℕ} (hu : ParentCylinder cs u) :
    ParentCylinder cs p ↔ p ≡ u [MOD cylinderModulus cs] := by
  induction cs with
  | nil => exact ⟨fun _ => Nat.modEq_one, fun _ c h => by simp at h⟩
  | cons c cs ih =>
    obtain ⟨hu₁, hu₂⟩ := parentCylinder_cons.mp hu
    rw [parentCylinder_cons, ih hu₂, cylinderModulus, ← Nat.modEq_and_modEq_iff_modEq_lcm]
    exact and_congr_left (fun _ => ⟨fun h => h.trans hu₁.symm, fun h => h.trans hu₁⟩)

private theorem affine_modEq_iff {C D t u m : ℕ} (hm : 0 < m) :
    C + D*t ≡ C + D*u [MOD m] ↔ t ≡ u [MOD m / Nat.gcd m D] := by
  constructor
  · intro h
    exact (Nat.ModEq.add_left_cancel' C h).cancel_left_div_gcd hm
  · intro h
    let g := Nat.gcd m D
    have hmg : g ∣ m := Nat.gcd_dvd_left m D
    have hDg : g ∣ D := Nat.gcd_dvd_right m D
    have hh : g*t ≡ g*u [MOD m] := by
      change t ≡ u [MOD m / g] at h
      have hh' := h.mul_left' g
      rwa [Nat.mul_div_cancel' hmg] at hh'
    have hD : D*t ≡ D*u [MOD m] := by
      simpa only [← Nat.mul_assoc, Nat.div_mul_cancel hDg] using hh.mul_left (D / g)
    exact hD.add_left C

theorem parentCylinder_ray_iff_modEq {cs : List (ℕ × ℕ)} {C D u : ℕ}
    (hp : ∀ c ∈ cs, 0 < c.1) (hu : ParentCylinder cs (C + D*u)) (t : ℕ) :
    ParentCylinder cs (C + D*t) ↔ t ≡ u [MOD cylinderPeriod cs D] :=
  (parentCylinder_iff_modEq hu).trans (affine_modEq_iff (cylinderModulus_pos hp))

/-- Compatibility can be decided by testing only the parameters below the period. -/
theorem parentCylinder_exists_iff_bounded {cs : List (ℕ × ℕ)} {C D : ℕ}
    (hp : ∀ c ∈ cs, 0 < c.1) :
    (∃ t, ParentCylinder cs (C + D*t)) ↔
      ∃ t < cylinderPeriod cs D, ParentCylinder cs (C + D*t) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u % cylinderPeriod cs D, Nat.mod_lt _ (cylinderPeriod_pos D hp), ?_⟩
    apply (parentCylinder_ray_iff_modEq hp hu _).mpr
    exact Nat.mod_modEq _ _
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

/-- An arbitrary finite cylinder cuts an affine ray in the empty set or one
    progression. The argument covers non-coprime moduli and non-unit strides. -/
theorem parentCylinder_ray_cases {cs : List (ℕ × ℕ)} {C D : ℕ}
    (hp : ∀ c ∈ cs, 0 < c.1) :
    (∀ t, ¬ ParentCylinder cs (C + D*t)) ∨
      ∃ t0 P, 0 < P ∧ ∀ t, ParentCylinder cs (C + D*t) ↔ ∃ e, t = t0 + P*e := by
  by_cases h : ∃ t, ParentCylinder cs (C + D*t)
  · obtain ⟨u, hu⟩ := h
    let P := cylinderPeriod cs D
    have hP : 0 < P := cylinderPeriod_pos D hp
    refine Or.inr ⟨u % P, P, hP, fun t => ?_⟩
    rw [parentCylinder_ray_iff_modEq hp hu]
    change (t % P = u % P) ↔ _
    constructor
    · intro ht
      exact ⟨t / P, by rw [← ht, Nat.mod_add_div]⟩
    · rintro ⟨e, rfl⟩
      simp
  · exact Or.inl (fun t ht => h ⟨t, ht⟩)

end CollatzConjecture.FullHorizonOccupancy

/-! Full-horizon sparse occupancy on actual request rays, following the source
criterion of @PiggeGnidde (n-7713d80952). All tests refer to the original
positive-stride source and parent. -/

namespace CollatzConjecture.FullHorizonOccupancy

open Function TriplingOneFamilySparseRequests

private theorem step_positive {x : ℕ} (hx : 0 < x) : 0 < shortcutStep x := by
  unfold shortcutStep
  split_ifs with he
  · obtain ⟨y, hy⟩ := he
    omega
  · omega

private theorem drops_false_iff_stays (n f x : ℕ) (hx : 0 < x) :
    drops n f x = false ↔ ∀ i ≤ f, n ≤ shortcutStep^[i] x := by
  induction f generalizing x with
  | zero => simp [drops, hx]
  | succ f ih =>
    simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not, hx, true_and,
      not_lt, ih _ (step_positive hx)]
    constructor
    · rintro ⟨base, later⟩ (_ | i) hi
      · exact base
      · exact later i (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩

/-- The executable sparse request test agrees with full-horizon survival for
positive sources, including the final permitted iterate. -/
theorem live_iff_drops {n : ℕ} (hn : 0 < n) :
    Live n ↔ drops n (n.log2+1) n = false := by
  rw [drops_false_iff_stays _ _ _ hn]
  exact ⟨And.right, And.intro hn⟩

/-- Bounds are tested at the physical parent. -/
def CofinalParents (P : ℕ → Prop) : Prop := ∀ K, ∃ c, K < c ∧ P c

private def rayIn (C : ℕ → Prop) (r : RequestRay) (c : ℕ) : Prop :=
  ∃ t, parent r t = c ∧ C c ∧ c%144=10 ∧
    drops (source r t) ((source r t).log2+1) (source r t) = false

private theorem affine_mono (a b : ℕ) : Monotone (fun t => a+b*t) :=
  fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_left b h) a

private theorem affine_ge_parameter (a b t : ℕ) (hb : 0 < b) : t ≤ a+b*t := by
  have h := Nat.mul_le_mul_right t (show 1 ≤ b by omega)
  simpa using (calc 1*t ≤ b*t := h
                    _ ≤ a+b*t := Nat.le_add_left _ _)

/-- Once the parent and profile congruences have been combined into one
cofactor progression, precisely the noncontracting forced prefixes give
unboundedly many surviving requests. -/
theorem ray_cofinal_iff (C : ℕ → Prop) (r : RequestRay) {t₀ m : ℕ}
    (hs : 0 < r.sourceStride) (hp : 0 < r.parentStride) (hm : 0 < m)
    (cell : ∀ t, (C (parent r t) ∧ parent r t % 144 = 10) ↔ ∃ e, t = t₀+m*e) :
    (∀ K, ∃ t, K < parent r t ∧ C (parent r t) ∧ parent r t % 144 = 10 ∧
        drops (source r t) ((source r t).log2+1) (source r t) = false) ↔
    ∀ i ≤ (r.sourceStride*m).factorization 2, 2^i ≤ shortcutSlope i (source r t₀) := by
  rw [← progression_iff (source r t₀) (r.sourceStride*m) (Nat.mul_pos hs hm)]
  have source_mono : Monotone (source r) := affine_mono _ _
  have parent_mono : Monotone (parent r) := affine_mono _ _
  have transport (e : ℕ) :
      source r (t₀+m*e) = source r t₀ + (r.sourceStride*m)*e := by
    unfold source
    ring
  constructor
  · intro unbounded K
    obtain ⟨t, hK, hC, profile, survives⟩ := unbounded (parent r K)
    have hKt : K < t := lt_of_not_ge (fun h => (not_le_of_gt hK) (parent_mono h))
    have hsK : K < source r t := hKt.trans_le (affine_ge_parameter _ _ _ hs)
    obtain ⟨e,rfl⟩ := (cell t).1 ⟨hC,profile⟩
    refine ⟨_, hsK, ?_, (live_iff_drops (by omega)).2 survives⟩
    rw [transport]
    exact Nat.add_modulus_mul_modEq_iff.mpr .rfl
  · intro unbounded K
    obtain ⟨n, hn, hmod, alive⟩ := unbounded (max (source r t₀) (source r K))
    have hbase : source r t₀ ≤ n := by omega
    obtain ⟨e, he⟩ := (Nat.modEq_iff_exists_eq_add hbase).1 hmod.symm
    have hn' : n = source r (t₀ + m*e) := he.trans (transport e).symm
    have hKs : source r K < source r (t₀+m*e) := by omega
    have hKt : K < t₀+m*e := lt_of_not_ge (fun h => (not_le_of_gt hKs) (source_mono h))
    obtain ⟨inside, profile⟩ := (cell _).2 ⟨e,rfl⟩
    refine ⟨_, hKt.trans_le (affine_ge_parameter _ _ _ hp), inside, profile, ?_⟩
    rw [← hn']
    exact (live_iff_drops alive.1).1 alive

private theorem cofinal_rayIn_iff (C : ℕ → Prop) (r : RequestRay) :
    CofinalParents (rayIn C r) ↔ (∀ K, ∃ t, K < parent r t ∧ C (parent r t) ∧
      parent r t % 144 = 10 ∧
      drops (source r t) ((source r t).log2+1) (source r t) = false) := by
  constructor
  · intro h K
    obtain ⟨_,large,t,rfl,inside,profile,survives⟩ := h K
    exact ⟨t,large,inside,profile,survives⟩
  · intro h K
    obtain ⟨t,large,inside,profile,survives⟩ := h K
    exact ⟨_,large,t,rfl,inside,profile,survives⟩

private theorem cofinal_finite_union {α : Type*} (P : α → ℕ → Prop) (xs : List α) :
    CofinalParents (fun c => ∃ x ∈ xs, P x c) ↔ ∃ x ∈ xs, CofinalParents (P x) := by
  classical
  induction xs with
  | nil => simp [CofinalParents]
  | cons x xs ih =>
    constructor
    · intro h
      by_cases hx : CofinalParents (P x)
      · exact ⟨x,List.mem_cons_self,hx⟩
      · unfold CofinalParents at hx
        push Not at hx
        obtain ⟨bound,hbound⟩ := hx
        have rest : CofinalParents (fun c => ∃ y ∈ xs, P y c) := by
          intro K
          obtain ⟨c,hc,y,hy,hP⟩ := h (max K bound)
          rcases List.mem_cons.mp hy with rfl | hmem
          · exfalso
            exact hbound c (by omega) hP
          · exact ⟨c,by omega,y,hmem,hP⟩
        obtain ⟨y,hy,hcy⟩ := ih.1 rest
        exact ⟨y,List.mem_cons_of_mem _ hy,hcy⟩
    · rintro ⟨y,hy,unbounded⟩ K
      obtain ⟨c,hK,hP⟩ := unbounded K
      exact ⟨c,hK,y,hy,hP⟩

private theorem sparse_union {rays : List RequestRay} (C : ℕ → Prop)
    (hp : ∀ r ∈ rays, 0 < r.parentStride) (c : ℕ) :
    (C c ∧ sparse (fun n => n.log2+1) rays c=true) ↔ ∃ r ∈ rays, rayIn C r c := by
  rw [sparse_iff]
  constructor
  · rintro ⟨inside,r,hr,t,_,pos,profile,survives⟩
    exact ⟨r,hr,t,pos,inside,profile,survives⟩
  · rintro ⟨r,hr,t,pos,inside,profile,survives⟩
    exact ⟨inside,r,hr,t,hp r hr,pos,profile,survives⟩

private theorem joint_parentCylinder (cs : List (ℕ × ℕ)) (c : ℕ) :
    ParentCylinder ((144,10)::cs) c ↔ ParentCylinder cs c ∧ c % 144 = 10 := by
  simp [ParentCylinder, Nat.ModEq, and_comm]

/-- For any finite table of affine requests with positive strides, a cylinder
contains arbitrarily large actual sparse parents precisely when one of its
compatible request rays passes the forced-prefix test. The list of congruences
may include arbitrary positive powers of 2 or 3. The 214 residue is automatic. -/
theorem sparse_parentCylinder_cofinal_iff (rays : List RequestRay) (cs : List (ℕ × ℕ))
    (strides : ∀ r ∈ rays, 0 < r.sourceStride ∧ 0 < r.parentStride)
    (mods : ∀ c ∈ cs, 0 < c.1) :
    CofinalParents (fun c => ParentCylinder cs c ∧ sparse (fun n => n.log2+1) rays c=true) ↔
      ∃ r ∈ rays, ∃ t₀ m, 0 < m ∧
        (∀ t, ParentCylinder ((144,10)::cs) (parent r t) ↔ ∃ e, t=t₀+m*e) ∧
        ∀ i ≤ (r.sourceStride*m).factorization 2, 2^i ≤ shortcutSlope i (source r t₀) := by
  have hsparse := sparse_union (ParentCylinder cs) (fun r hr => (strides r hr).2)
  have extn : (fun c => ParentCylinder cs c ∧ sparse (fun n => n.log2+1) rays c=true) =
      (fun c => ∃ r ∈ rays, rayIn (ParentCylinder cs) r c) := by
    funext c
    exact propext (hsparse c)
  rw [extn,cofinal_finite_union]
  constructor
  · rintro ⟨r,hr,unbounded⟩
    obtain ⟨hs,hp⟩ := strides r hr
    have pos : ∀ c ∈ (144,10)::cs, 0 < c.1 := by simpa using mods
    rcases parentCylinder_ray_cases (C := r.parentBase) (D := r.parentStride) pos with
      empty | ⟨t₀,m,hm,cell⟩
    · obtain ⟨_,_,t,rfl,inside,profile,_⟩ := unbounded 0
      exact False.elim (empty t ((joint_parentCylinder _ _).2 ⟨inside,profile⟩))
    · refine ⟨r,hr,t₀,m,hm,cell,?_⟩
      exact (ray_cofinal_iff _ r hs hp hm
        (fun t => (joint_parentCylinder _ _).symm.trans (cell t))).1
        ((cofinal_rayIn_iff _ _).1 unbounded)
  · rintro ⟨r,hr,t₀,m,hm,cell,test⟩
    obtain ⟨hs,hp⟩ := strides r hr
    refine ⟨r,hr,(cofinal_rayIn_iff _ _).2 ?_⟩
    exact (ray_cofinal_iff _ r hs hp hm
      (fun t => (joint_parentCylinder _ _).symm.trans (cell t))).2 test

#print axioms live_iff_drops
#print axioms ray_cofinal_iff
#print axioms sparse_parentCylinder_cofinal_iff

end CollatzConjecture.FullHorizonOccupancy

/-! A finite enumeration of the original sparse parents in every noncofinal
mixed cylinder. Constructive operations include the exceptional zero source. -/
namespace CollatzConjecture.FullHorizonOccupancy
open TriplingOneFamilySparseRequests

/-- Executable membership in a list of parent congruences. -/
def inCylinder (cs : List (ℕ × ℕ)) (p : ℕ) : Bool :=
  cs.all (fun c => p % c.1 == c.2 % c.1)

theorem inCylinder_iff {cs : List (ℕ × ℕ)} {p : ℕ} :
    inCylinder cs p = true ↔ ParentCylinder cs p := by
  simp [inCylinder,ParentCylinder,Nat.ModEq]

private def maxOn {α : Type*} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x::xs => max (f x) (maxOn f xs)

private theorem le_maxOn {α : Type*} (f : α → ℕ) (xs : List α) {x : α} (hx : x ∈ xs) :
    f x ≤ maxOn f xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · exact Nat.le_max_left _ _
    · exact (ih hm).trans (Nat.le_max_right _ _)

/-- Largest of the explicit source cutoffs among the contracting forced
prefixes. The count via prime factors is computable. -/
def sourceCap (N q : ℕ) : ℕ :=
  maxOn (fun i => if shortcutSlope i N < 2^i then
    max (2^(i-1)-1) (offset i N / (2^i-shortcutSlope i N)) else 0)
    (List.range (q.primeFactorsList.count 2 + 1))

private theorem le_sourceCap {N q i : ℕ} (hi : i ≤ q.factorization 2)
    (ha : shortcutSlope i N < 2^i) :
    max (2^(i-1)-1) (offset i N / (2^i-shortcutSlope i N)) ≤ sourceCap N q := by
  unfold sourceCap
  have hmem : i ∈ List.range (q.primeFactorsList.count 2 + 1) := by
    rw [List.mem_range,Nat.primeFactorsList_count_eq]
    omega
  have h := le_maxOn (fun j => if shortcutSlope j N < 2^j then
    max (2^(j-1)-1) (offset j N / (2^j-shortcutSlope j N)) else 0) _ hmem
  simpa only [ite_eq_left ha] using h

/-- Inspect only the compatible cofactor residues in a full parameter period,
then transfer the source bound back through the original affine parent. -/
def rayParentCap (r : RequestRay) (cs : List (ℕ × ℕ)) : ℕ :=
  let d := cylinderPeriod ((144,10)::cs) r.parentStride
  maxOn (fun u =>
    if inCylinder ((144,10)::cs) (parent r u) then
      let cap := sourceCap (source r u) (r.sourceStride*d)
      parent r ((cap-r.sourceBase)/r.sourceStride)
    else 0) (List.range d)

def tableParentCap (rays : List RequestRay) (cs : List (ℕ × ℕ)) : ℕ :=
  maxOn (fun r => rayParentCap r cs) rays

/-- Compute the finite list by testing each candidate against the actual sparse
predicate and the target cylinder. It is exhaustive in every noncofinal cell. -/
def finiteParents (rays : List RequestRay) (cs : List (ℕ × ℕ)) : List ℕ :=
  (List.range (tableParentCap rays cs + 1)).filter
    (fun c => inCylinder cs c && sparse (fun n => n.log2+1) rays c)

private theorem with_profile {cs : List (ℕ × ℕ)} {c : ℕ} :
    ParentCylinder ((144,10)::cs) c ↔ ParentCylinder cs c ∧ c%144=10 := by
  simp [ParentCylinder,Nat.ModEq,and_comm]

private theorem representative_cell {cs : List (ℕ × ℕ)} {r : RequestRay} {t : ℕ}
    (mods : ∀ c ∈ cs, 0 < c.1) (hit : ParentCylinder cs (parent r t)) :
    let d := cylinderPeriod cs r.parentStride
    ∀ z, ParentCylinder cs (parent r z) ↔ ∃ e, z = t%d + d*e := by
  intro d z
  change ParentCylinder cs (r.parentBase+r.parentStride*z) ↔ _
  rw [parentCylinder_ray_iff_modEq (C:=r.parentBase) (D:=r.parentStride) mods hit]
  change z%d = t%d ↔ _
  constructor
  · intro hz
    exact ⟨z/d,by rw [←hz,Nat.mod_add_div]⟩
  · rintro ⟨e,rfl⟩
    simp

/-- In a noncofinal parent cylinder, the computable table maximum bounds every
actual surviving request, including the case in which its source is zero. -/
theorem sparse_parent_le_tableCap (rays : List RequestRay) (cs : List (ℕ × ℕ))
    (strides : ∀ r ∈ rays, 0 < r.sourceStride ∧ 0 < r.parentStride)
    (mods : ∀ c ∈ cs, 0 < c.1)
    (bounded : ¬ CofinalParents (fun c => ParentCylinder cs c ∧
      sparse (fun n => n.log2+1) rays c=true))
    {c : ℕ} (inside : ParentCylinder cs c) (hit : sparse (fun n => n.log2+1) rays c=true) :
    c ≤ tableParentCap rays cs := by
  obtain ⟨r,hr,t,_,rfl,prof,hd⟩ := sparse_iff.mp hit
  obtain ⟨hs,hp⟩ := strides r hr
  let cases := (144,10)::cs
  let d := cylinderPeriod cases r.parentStride
  let u := t%d
  let q := r.sourceStride*d
  let N := source r u
  have hall : ∀ c ∈ cases, 0 < c.1 := by simpa [cases] using mods
  have hcd : ParentCylinder cases (parent r t) := with_profile.mpr ⟨inside,prof⟩
  have hdpos : 0<d := cylinderPeriod_pos _ hall
  have hu : u<d := Nat.mod_lt _ hdpos
  have cell : ∀ z, ParentCylinder cases (parent r z) ↔ ∃ e, z=u+d*e :=
    representative_cell hall hcd
  have huC := (cell u).2 ⟨0,by simp⟩
  have neg : ¬ (∀ i ≤ q.factorization 2, 2^i ≤ shortcutSlope i N) := by
    intro test
    exact bounded ((sparse_parentCylinder_cofinal_iff rays cs strides mods).2
      ⟨r,hr,u,d,hdpos,cell,test⟩)
  push Not at neg
  obtain ⟨i,hi,ha⟩ := neg
  obtain ⟨e,he⟩ := (cell t).1 hcd
  have srcEq : source r t = N + q*e := by
    change r.sourceBase+r.sourceStride*t =
      r.sourceBase+r.sourceStride*u + (r.sourceStride*d)*e
    conv_lhs => rw [he]
    ring
  have hmod : source r t ≡ N [MOD q] := by
    rw [srcEq]
    exact Nat.add_modulus_mul_modEq_iff.mpr .rfl
  have small : source r t ≤ sourceCap N q := by
    rcases Nat.eq_zero_or_pos (source r t) with hzero | hpos
    · simp [hzero]
    · have alive := (live_iff_drops hpos).2 hd
      have dy : 2^i ∣ q := (Nat.pow_dvd_pow 2 hi).trans (Nat.ordProj_dvd q 2)
      exact (contracting_bound (Nat.ModEq.of_dvd dy hmod) ha alive).trans (le_sourceCap hi ha)
  have tsmall : t ≤ (sourceCap N q-r.sourceBase)/r.sourceStride := by
    apply (Nat.le_div_iff_mul_le hs).2
    change r.sourceBase + r.sourceStride*t ≤ _ at small
    rw [Nat.mul_comm]
    omega
  have psmall : parent r t ≤ parent r ((sourceCap N q-r.sourceBase)/r.sourceStride) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ tsmall) _
  have hcap : parent r ((sourceCap N q-r.sourceBase)/r.sourceStride) ≤ rayParentCap r cs := by
    unfold rayParentCap
    change _ ≤ maxOn (fun v => if inCylinder cases (parent r v) then
        parent r ((sourceCap (source r v) q - r.sourceBase)/r.sourceStride) else 0) (List.range d)
    have hm := le_maxOn (fun v => if inCylinder cases (parent r v) then
        parent r ((sourceCap (source r v) q - r.sourceBase)/r.sourceStride) else 0)
      (List.range d) (List.mem_range.mpr hu)
    simpa only [inCylinder_iff.mpr huC, ite_true] using hm
  exact (psmall.trans hcap).trans (le_maxOn (fun v => rayParentCap v cs) rays hr)

/-- The computed list contains exactly the surviving original sparse parents in
a noncofinal cylinder. In particular emptiness can be tested by this list. -/
theorem mem_finiteParents_iff (rays : List RequestRay) (cs : List (ℕ × ℕ))
    (strides : ∀ r ∈ rays, 0 < r.sourceStride ∧ 0 < r.parentStride)
    (mods : ∀ c ∈ cs, 0 < c.1)
    (bounded : ¬ CofinalParents (fun c => ParentCylinder cs c ∧
      sparse (fun n => n.log2+1) rays c=true)) (c : ℕ) :
    c ∈ finiteParents rays cs ↔ ParentCylinder cs c ∧
      sparse (fun n => n.log2+1) rays c=true := by
  simp only [finiteParents,List.mem_filter,List.mem_range,Bool.and_eq_true,inCylinder_iff]
  exact ⟨And.right, fun h => ⟨by
    have := sparse_parent_le_tableCap rays cs strides mods bounded h.1 h.2
    omega, h⟩⟩

/-- Executable forced-prefix test at the indicated source residue. -/
def prefixesPass (N q : ℕ) : Bool :=
  (List.range (q.primeFactorsList.count 2 + 1)).all
    (fun i => decide (2^i ≤ shortcutSlope i N))

private theorem prefixesPass_iff {N q : ℕ} :
    prefixesPass N q=true ↔ ∀ i ≤ q.factorization 2, 2^i ≤ shortcutSlope i N := by
  simp [prefixesPass,Nat.primeFactorsList_count_eq]

/-- Decide cofinal sparse occupancy by inspecting only the cofactor residues
below the joint period and the forced binary prefixes in each such residue. -/
def cofinalTest (rays : List RequestRay) (cs : List (ℕ × ℕ)) : Bool :=
  rays.any (fun r =>
    let cs' := (144,10)::cs
    let d := cylinderPeriod cs' r.parentStride
    (List.range d).any (fun u =>
      inCylinder cs' (parent r u) && prefixesPass (source r u) (r.sourceStride*d)))

theorem cofinalTest_iff (rays : List RequestRay) (cs : List (ℕ × ℕ))
    (strides : ∀ r ∈ rays, 0 < r.sourceStride ∧ 0 < r.parentStride)
    (mods : ∀ c ∈ cs, 0 < c.1) :
    cofinalTest rays cs = true ↔ CofinalParents (fun c => ParentCylinder cs c ∧
      sparse (fun n => n.log2+1) rays c=true) := by
  simp only [cofinalTest,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    inCylinder_iff,prefixesPass_iff]
  rw [sparse_parentCylinder_cofinal_iff rays cs strides mods]
  have hall : ∀ c ∈ (144,10)::cs, 0<c.1 := by simpa using mods
  constructor
  · rintro ⟨r,hr,u,hu,inside,test⟩
    let d := cylinderPeriod ((144,10)::cs) r.parentStride
    have cell : ∀ t, ParentCylinder ((144,10)::cs) (parent r t) ↔ ∃ e, t=u%d+d*e :=
      representative_cell hall inside
    have umod : u%d=u := Nat.mod_eq_of_lt hu
    refine ⟨r,hr,u,d,cylinderPeriod_pos _ hall,?_,test⟩
    intro t
    simpa only [umod] using cell t
  · rintro ⟨r,hr,t₀,m,hm,cell,test⟩
    let d := cylinderPeriod ((144,10)::cs) r.parentStride
    let u := t₀ % d
    have hp : 0<d := cylinderPeriod_pos _ hall
    have hu : u<d := Nat.mod_lt _ hp
    have ht := (cell t₀).2 ⟨0,by simp⟩
    have cell' : ∀ t, ParentCylinder ((144,10)::cs) (parent r t) ↔ ∃ e, t=u+d*e :=
      representative_cell hall ht
    have huC := (cell' u).2 ⟨0,by simp⟩
    obtain ⟨hs,hp'⟩ := strides r hr
    have unbounded := (ray_cofinal_iff (ParentCylinder cs) r hs hp' hm
      (fun t => with_profile.symm.trans (cell t))).2 test
    exact ⟨r,hr,u,hu,huC,(ray_cofinal_iff (ParentCylinder cs) r hs hp' hp
      (fun t => with_profile.symm.trans (cell' t))).1 unbounded⟩

/-- When the decision returns false, membership in the finite executable list
is equivalent to the original sparse-parent test throughout the cylinder. -/
theorem finiteParents_of_test_false (rays : List RequestRay) (cs : List (ℕ × ℕ))
    (strides : ∀ r ∈ rays, 0 < r.sourceStride ∧ 0 < r.parentStride)
    (mods : ∀ c ∈ cs, 0 < c.1) (h : cofinalTest rays cs = false) (c : ℕ) :
    c ∈ finiteParents rays cs ↔ ParentCylinder cs c ∧
      sparse (fun n => n.log2+1) rays c=true := by
  apply mem_finiteParents_iff _ _ strides mods _ c
  intro live
  have := (cofinalTest_iff rays cs strides mods).2 live
  simp_all

#print axioms cofinalTest_iff
#print axioms finiteParents_of_test_false

#print axioms sparse_parent_le_tableCap
#print axioms mem_finiteParents_iff

end CollatzConjecture.FullHorizonOccupancy
