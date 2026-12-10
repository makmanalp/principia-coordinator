import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.List.Basic

namespace CollatzConjecture.Mersenne9013Forest

/-- Component number, forward distance, odd count. Component zero reaches one. -/
def walk : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | fuel,p,n,o =>
    if p=1 then some (0,n,o) else if p=25 then some (1,n,o) else if p=10 then some (2,n,o)
    else match fuel with
    | 0 => none
    | f+1 => if p%2=0 then walk f (p/2) (n+1) o else walk f ((3*p-1)/2) (n+1) (o+1)

private def pure (p u : ℕ) : Bool :=
  match walk 700 p 0 0 with
  | none => true
  | some (0,_,_) => false
  | some (1,n,o) => decide (7*u+11*o=7*n+33)
  | some (_,n,o) => decide (2*u+3*o=2*(1+n)+3)

/-- Decode the deterministic signed forward trajectory until its first integer root.
An unclassified root is conservatively retained. -/
def accepts : ℕ → ℕ → ℕ → Bool
  | u,0,p => decide (0 < p ∧ p ≤ 77*2^u) && pure p u
  | 0,_+1,_ => false
  | u+1,k+1,p =>
      if (3378688*2^(u+1)) % (3^(min 14 (k+1))) ≠ p % (3^(min 14 (k+1))) then false
      else if p%2=0 then accepts u (k+1) (p/2)
      else if 3^k ≤ p then accepts u k ((p-3^k)/2) else false

def modulus (k : ℕ) := 3^(min 14 (k+2))
def binary (k : ℕ) := (16-(10*3^k)%16)%16
def ternary (k u : ℕ) := (3378688*2^u-3^k) % modulus k

def seed (k u : ℕ) : ℕ :=
  let m := modulus k
  let t := ternary k u
  t + m*(((binary k+16-t%16)*(m%16)^3)%16)

/-- Bound inherited from p₀ ≤ 77·2^x at the last integer root. -/
def ceiling (k u : ℕ) := 77*2^u+3^k*2^(u-k-4)

def hits (k u : ℕ) : List ℕ :=
  if u < k+4 ∨ 144*3^k < 2^u then [] else
    let a := seed k u
    let d := 16*modulus k
    if ceiling k u < a then [] else
      ((List.range ((ceiling k u-a)/d+1)).map (fun i => a+d*i)).filter (accepts u k)

def byDepth (k : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 33).flatMap (fun u => (hits k u).map (fun p => (k,u,p)))

/-- Fractional inverse paths from a phase-compatible positive integer root in
the signed forest's p/s ≤ 77 envelope. Both target components are allowed. -/
inductive FractionalPath : ℕ → ℕ → ℕ → Prop
  | root (u p : ℕ) (pos : 0 < p) (budget : p ≤ 77*2^u) (phase : pure p u=true) :
      FractionalPath u 0 p
  | double {u k p : ℕ} (prev : FractionalPath u (k+1) p)
      (tern : 3378688*2^(u+1) % (3^(min 14 (k+1))) = (2*p) % (3^(min 14 (k+1)))) :
      FractionalPath (u+1) (k+1) (2*p)
  | odd {u k p : ℕ} (prev : FractionalPath u k p)
      (tern : 3378688*2^(u+1) % (3^(min 14 (k+1))) = (2*p+3^k) % (3^(min 14 (k+1)))) :
      FractionalPath (u+1) (k+1) (2*p+3^k)

private theorem tiny_table : ∀ u < 4, ∀ p < 617, 0 < p → p ≤ 77*2^u → pure p u=true →
    3378688*2^(u+1)%3 ≠ (2*p+1)%3 := by decide +kernel

private theorem reserve {u k p : ℕ} (path : FractionalPath u k p) : k=0 ∨ k+4 ≤ u := by
  induction path with
  | root => exact Or.inl rfl
  | double prev _ ih => exact Or.inr (by omega)
  | @odd u k p prev tern ih =>
    apply Or.inr
    rcases ih with rfl|ge
    · cases prev with
      | root u p pos budget phase =>
        by_contra! h
        have low : u < 4 := by omega
        have up := Nat.pow_le_pow_right (by decide : 0 < 2) (show u ≤ 3 by omega)
        exact tiny_table u low p (by omega) pos budget phase (by simpa using tern)
    · omega

theorem extra_bits {u k p : ℕ} (path : FractionalPath u (k+1) p) : k+1+4 ≤ u := by
  have := reserve path
  omega

theorem path_sound {k u p : ℕ} (path : FractionalPath u k p) :
    k ≤ u ∧ p ≤ ceiling k u ∧ accepts u k p=true := by
  induction path with
  | root u p pos budget phase =>
    refine ⟨by omega,?_,?_⟩
    · unfold ceiling; omega
    · simp [accepts,pos,budget,phase]
  | @double u k p prev tern ih =>
    obtain ⟨ku,bound,ok⟩ := ih
    refine ⟨by omega,?_,?_⟩
    · have reserve := extra_bits prev
      have eq : ceiling (k+1) (u+1)=2*ceiling (k+1) u := by
        unfold ceiling; rw [show u+1-(k+1)-4=(u-(k+1)-4)+1 by omega,pow_succ (2:ℕ) u,pow_succ (2:ℕ) (u-(k+1)-4)]; ring
      rw [eq]; omega
    · simp [accepts,tern,ok]
  | @odd u k p prev tern ih =>
    obtain ⟨ku,bound,ok⟩ := ih
    refine ⟨by omega,?_,?_⟩
    · have extra := Nat.mul_le_mul_left (3^k) (show 1 ≤ (2:ℕ)^(u-k-4) from Nat.pow_pos (by decide))
      unfold ceiling at *
      rw [Nat.add_sub_add_right,pow_succ (2:ℕ) u,pow_succ (3:ℕ) k]
      nlinarith
    · have par : (2*p+3^k)%2=1 := by simp [Nat.add_mod,Nat.pow_mod]
      simp [accepts,tern,par,ok]

set_option maxHeartbeats 800000 in
private theorem seed_mod : ∀ k < 17, ∀ u < 33,
    seed k u % 16=binary k ∧ seed k u % modulus k=ternary k u ∧
    seed k u < 16*modulus k := by decide +kernel

theorem candidate_mem (k u p : ℕ) (hk : k < 17) (hu : u < 33) (ku : k+4 ≤ u)
    (price : 2^u ≤ 144*3^k) (bound : p ≤ ceiling k u)
    (dyadic : p%16=binary k) (triadic : p%modulus k=ternary k u)
    (pass : accepts u k p=true) : (k,u,p) ∈ byDepth k := by
  obtain ⟨hb,ht,hs⟩ := seed_mod k hk u hu
  have cop : Nat.Coprime 16 (modulus k) := (by decide : Nat.Coprime 16 3).pow_right _
  have mod : Nat.ModEq (16*modulus k) p (seed k u) :=
    (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨dyadic.trans hb.symm,triadic.trans ht.symm⟩
  have rm : p%(16*modulus k)=seed k u := Eq.trans mod (Nat.mod_eq_of_lt hs)
  let d := 16*modulus k
  have de : seed k u+d*(p/d)=p := by simpa [d,rm] using Nat.mod_add_div p d
  have pd : 0 < d := by dsimp [d,modulus]; positivity
  have ci : p/d < (ceiling k u-seed k u)/d+1 := by
    have le : d*(p/d) ≤ ceiling k u-seed k u := by omega
    have q : p/d ≤ (ceiling k u-seed k u)/d := (Nat.le_div_iff_mul_le pd).mpr (by simpa [mul_comm] using le)
    omega
  apply List.mem_flatMap.mpr
  refine ⟨u,List.mem_range.mpr hu,List.mem_map.mpr ⟨p,?_,rfl⟩⟩
  unfold hits
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p/d,List.mem_range.mpr ci,de⟩,pass⟩

theorem realized : FractionalPath 23 10 8802998 := by
  have h0 : FractionalPath 6 0 62 := .root _ _ (by decide) (by decide) (by decide +kernel)
  have h1 : FractionalPath 7 1 125 := .odd h0 (by decide +kernel)
  have h2 : FractionalPath 8 2 253 := .odd h1 (by decide +kernel)
  have h3 : FractionalPath 9 2 506 := .double h2 (by decide +kernel)
  have h4 : FractionalPath 10 3 1021 := .odd h3 (by decide +kernel)
  have h5 : FractionalPath 11 3 2042 := .double h4 (by decide +kernel)
  have h6 : FractionalPath 12 3 4084 := .double h5 (by decide +kernel)
  have h7 : FractionalPath 13 4 8195 := .odd h6 (by decide +kernel)
  have h8 : FractionalPath 14 5 16471 := .odd h7 (by decide +kernel)
  have h9 : FractionalPath 15 6 33185 := .odd h8 (by decide +kernel)
  have h10 : FractionalPath 16 7 67099 := .odd h9 (by decide +kernel)
  have h11 : FractionalPath 17 7 134198 := .double h10 (by decide +kernel)
  have h12 : FractionalPath 18 8 270583 := .odd h11 (by decide +kernel)
  have h13 : FractionalPath 19 9 547727 := .odd h12 (by decide +kernel)
  have h14 : FractionalPath 20 9 1095454 := .double h13 (by decide +kernel)
  have h15 : FractionalPath 21 9 2190908 := .double h14 (by decide +kernel)
  have h16 : FractionalPath 22 10 4401499 := .odd h15 (by decide +kernel)
  have h17 : FractionalPath 23 10 8802998 := .double h16 (by decide +kernel)
  exact h17

theorem surviving_screen : 2^23 ≤ 144*3^10 ∧ 8802998%16=binary 10 ∧
    8802998%modulus 10=ternary 10 23 := by decide +kernel

end CollatzConjecture.Mersenne9013Forest

namespace CollatzConjecture.Mersenne9013Forest

/-- Cheapest integer slope, with any later integer phase granted whenever its
residue could pass at ternary exponent at least two. -/
private def integerScreen (p n o T O ax ay : ℕ) : Bool :=
  let m := (o+O-1-ay)/O
  let a := ax+n
  let b := T*m
  let den := 2^(b-a)
  let num := 2^(a-b)*3^(ay+O*m-o)
  decide ((num < 144*den ∨ (num=144*den ∧ 134 < p)) ∧
    ((3378688*num)%9=((p+1)*den)%9 ∨ p%9=8))

def integerPossible (p : ℕ) : Bool :=
  match walk 700 p 0 0 with
  | none => true
  | some (0,_,_) => false
  | some (1,n,o) => integerScreen p n o 11 7 0 3
  | some (_,n,o) => integerScreen p n o 3 2 1 1

set_option maxRecDepth 100000 in
private theorem integerTable :
    (List.range 693).all (fun i => !(integerPossible (6+16*i)))=true := by decide +kernel

theorem no_integer_gate (p : ℕ) (cap : p ≤ 77*144) (binary : p%16=6) :
    integerPossible p=false := by
  have shape := Nat.mod_add_div p 16
  rw [binary] at shape
  have mem : p/16 ∈ List.range 693 := List.mem_range.mpr (by omega)
  have no := List.all_eq_true.mp integerTable (p/16) mem
  simpa [shape] using no

def negativePure (d p : ℕ) : Bool :=
  match walk 700 p 0 0 with
  | none => true
  | some (0,_,_) => false
  | some (1,n,o) => decide (11*o=7*(d+n)+33)
  | some (_,n,o) => decide (3*o=2*(d+1+n)+3)

private theorem negativeTable : ∀ d < 7, ∀ p < 78, 0 < d → 0 < p → p*2^d ≤ 77 →
    negativePure d p=false := by decide +kernel

theorem no_negative_pure (d p : ℕ) (dp : 0 < d) (pp : 0 < p) (price : p*2^d ≤ 77) :
    negativePure d p=false := by
  have powpos : 0 < (2:ℕ)^d := by positivity
  have pbd : p ≤ p*2^d := Nat.le_mul_of_pos_right _ powpos
  have dbd : 2^d ≤ p*2^d := Nat.le_mul_of_pos_left _ pp
  have dh : d < 7 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  exact negativeTable d dh p (by omega) dp pp price

end CollatzConjecture.Mersenne9013Forest

namespace CollatzConjecture.Mersenne9013Forest

/-- Cancel the common power of three after one signed step. The denominator
remains a power of three, with the exponent recorded separately. -/
def cancelUpper : ℕ → ℕ → ℕ × ℕ
  | 0,q => (q,0)
  | k+1,q => if q%3=0 then cancelUpper k (q/3) else (q,k+1)

def upperRun : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0,q,k,o => (q,k,o)
  | n+1,q,k,o =>
    let odd := q%2
    let a := if odd=0 then q/2 else (3*q-3^k)/2
    let z := cancelUpper k a
    upperRun n z.1 z.2 (o+odd)

theorem upper_gate :
    cancelUpper 10 (9*8802998+3^10)=(8809559,8) ∧
    upperRun 34 8809559 8 0=(10,0,17) ∧
    2*((23:ℤ)-34-1)+3*(-8+17-1)=0 := by decide +kernel

end CollatzConjecture.Mersenne9013Forest
