import Collatz.Ledger.PowerLastZero

/-!
# An index-dependent budget for the third comparison

An index carrying at least one trit is always on the low schedule.
Else the extra amount tapers on successive binary multiples. Each
doubling still costs strictly more, and the 2048 to 2187 exchange
is earlier. The upper tier has a large enough ladder to buy a
negative one-cycle after either normalization clock.
-/
namespace CollatzConjecture.PowerTradedPrice
open PowerCofactorJoins (left turn right)
open PowerCofactorPaths (Door)
open PowerDoorDrop (doorL doorT doorR)
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000

variable {d v u x y k j : ℕ}

def Wide (u : ℕ) := ¬3∣u ∧ ¬16∣u

def factor (u : ℕ) :=
  if 3∣u then 257
  else if 2048∣u then 257
  else if 1024∣u then 513
  else if 512∣u then 1025
  else if 256∣u then 2049
  else if 128∣u then 4097
  else if 64∣u then 8193
  else if 32∣u then 16385
  else if 16∣u then 32769
  else 65537

theorem band (u : ℕ) : 257≤factor u ∧ factor u≤65537 := by
  unfold factor
  split_ifs <;> decide

theorem high (p : Wide u) : factor u=65537 := by
  unfold factor
  unfold Wide at p
  split_ifs <;> omega

theorem low (p : 3∣u) : factor u=257 := by
  unfold factor
  rw [ite_eq_left p]

theorem trit (p : 2048∣u) : factor u=257 := by
  unfold factor
  rw [ite_eq_left p]
  split <;> rfl

theorem taper (u : ℕ) : factor u < 2*factor (2*u) := by
  unfold factor
  split_ifs <;> omega

def index (d : ℕ) := (d+877166)/(9*2^80)

def cap (d : ℕ) :=
  if d%2359296=1482130 then 36864*factor (index d)*d else 8*d

theorem recover (p : 0<u) : index (right u)=u := by
  unfold index right
  omega

theorem capL (p : 0<u) : cap (left u)=8*left u := by
  unfold cap left
  rw [ite_eq_right (by omega)]

theorem capT (p : 0<u) : cap (turn u)=8*turn u := by
  unfold cap turn
  rw [ite_eq_right (by omega)]

theorem capR (p : 0<u) : cap (right u)=36864*factor u*right u := by
  unfold cap
  rw [ite_eq_left (by unfold right;omega),recover p]

theorem range (d : ℕ) :
    PowerRightReserve.cap d≤cap d ∧ cap d≤65537*PowerRightReserve.cap d := by
  unfold PowerRightReserve.cap cap
  split
  · rw [mul_assoc 36864]
    have a:=Nat.mul_le_mul_right d (band (index d)).1
    have b:=Nat.mul_le_mul_right d (band (index d)).2
    omega
  omega

theorem base (d : ℕ) : 8*d≤cap d := by
  refine le_trans ?_ (range d).1
  unfold PowerRightReserve.cap
  split <;> omega

theorem ceiling (p : 0<u) (h : Wide u) : cap (right u)=65537*PowerRightReserve.cap (right u) := by
  rw [capR p,high h,PowerRightReserve.capR p]
  ring

theorem comparison (p : 0<u) (q : 0<v) (a : u<v) (b : factor u≤factor v) :
    cap (right u)<cap (right v) := by
  rw [capR p,capR q]
  have c:= (band v).1
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ b))
    (Nat.mul_lt_mul_of_pos_left (by unfold right;omega) (by positivity))

theorem twice (p : 0<u) : cap (right u)<cap (right (2*u)) := by
  rw [capR p,capR (by omega)]
  have c:=(band (2*u)).1
  calc
    _ ≤ 36864*(2*factor (2*u))*right u :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (taper u).le)
    _ = 36864*factor (2*u)*(2*right u) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by unfold right;omega) (by positivity)

theorem multiple (p : 0<u) (k : ℕ) : cap (right u)≤cap (right (2^k*u)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact ih.trans (twice (by positivity)).le

theorem trade (p : 0<u) : cap (right (2048*u))<cap (right (2187*u)) := by
  apply comparison (by omega) (by omega) (by omega)
  rw [trit (dvd_mul_right _ _),low (by omega)]

theorem formula (p : 0<u) : right u+877166=(9*2^80)*u := by unfold right;omega

private theorem unique_r (p : 0<u) (q : 0<v) (e : cap (right u)=cap (right v)) :
    right u=right v := by
  rw [capR p,capR q,mul_assoc,mul_assoc] at e
  have b:=band u
  have a:=band v
  have g:=congrArg (factor u * ·) (formula p)
  have h:=congrArg (factor v * ·) (formula q)
  rw [mul_add,mul_comm (factor u) 877166,mul_left_comm (factor u) (9*2^80)] at g
  rw [mul_add,mul_comm (factor v) 877166,mul_left_comm (factor v) (9*2^80)] at h
  have e' : factor u*right u=factor v*right v :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0<36864) e
  have small (t : ℕ) (m : t≤65537) : 877166*t<9*2^80 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ m) (by decide)
  have l:=small (factor u) b.2
  have r:=small (factor v) a.2
  have same : factor u*u=factor v*v := by
    rcases lt_trichotomy (factor u*u) (factor v*v) with t|t|t
    · have:=Nat.mul_le_mul_left (9*2^80) (show factor u*u+1≤factor v*v from t)
      linarith only [g,h,e',this,r]
    · exact t
    have:=Nat.mul_le_mul_left (9*2^80) (show factor v*v+1≤factor u*u from t)
    linarith only [g,h,e',this,l]
  have d : factor u=factor v := by
    rw [same] at g
    linarith only [g,h,e']
  rw [d] at e'
  exact Nat.eq_of_mul_eq_mul_left (show 0<factor v by omega) e'

private theorem separate (p : 0<u) (o : v%1179648=302482) (e : cap (right u)=8*v) :
    False := by
  rw [capR p,mul_assoc] at e
  omega

theorem unique (f : Door x) (g : Door y) (e : cap x=cap y) : x=y := by
  have a:=(PowerCofactorRank.target f).1
  have b:=(PowerCofactorRank.target g).1
  obtain ⟨u,p,rfl|rfl|rfl⟩:=f <;> obtain ⟨v,q,rfl|rfl|rfl⟩:=g
  · rw [capL p,capL q] at e;omega
  · rw [capL p] at e;exact (separate q a e.symm).elim
  · rw [capL p,capT q] at e;omega
  · rw [capL q] at e;exact (separate p b e).elim
  · exact unique_r p q e
  · rw [capT q] at e;exact (separate p b e).elim
  · rw [capT p,capL q] at e;omega
  · rw [capT p] at e;exact (separate q a e.symm).elim
  rw [capT p,capT q] at e;omega

#print axioms high
#print axioms taper
#print axioms range
#print axioms twice
#print axioms multiple
#print axioms trade
#print axioms unique
end CollatzConjecture.PowerTradedPrice
