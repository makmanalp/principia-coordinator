import Collatz.Community.Ledger.MixedPhaseSixOrbit

namespace CollatzConjecture.MixedPhaseSixContacts
open Function MixedPhaseSixOrbit

set_option maxRecDepth 32000
set_option maxHeartbeats 3900000
set_option exponentiation.threshold 65536

def exponent (s : ℕ) := 806+54*s
def stride : ℕ := 180224

structure Cell where
  seed : ℕ
  remainder : ℕ
  x0 : ℕ
  y0 : ℕ
  mersenneClock : ℕ
  terminalClock : ℕ

def cell (i : Fin 17) : Cell := ![
  ⟨3997, 1, 52657, 108275, 15, 17⟩,
  ⟨9277, 1, 92337, 19443, 14, 18⟩,
  ⟨12029, 10, 103089, 123425, 17, 27⟩,
  ⟨15261, 1, 93617, 67315, 16, 16⟩,
  ⟨17500, 6, 34009, 92025, 17, 21⟩,
  ⟨20028, 8, 7641, 31697, 17, 17⟩,
  ⟨33884, 1, 34009, 12107, 17, 18⟩,
  ⟨50749, 10, 22705, 98337, 15, 26⟩,
  ⟨60444, 6, 71385, 24953, 16, 23⟩,
  ⟨76861, 1, 75953, 35827, 14, 17⟩,
  ⟨94109, 1, 118193, 42739, 15, 17⟩,
  ⟨105373, 1, 28081, 1779, 16, 16⟩,
  ⟨125799, 2, 71649, 3121, 17, 17⟩,
  ⟨140861, 10, 88241, 32801, 15, 26⟩,
  ⟨162685, 10, 11953, 28193, 17, 25⟩,
  ⟨166973, 1, 10417, 101363, 14, 17⟩,
  ⟨179069, 5, 11953, 44611, 17, 19⟩
  ] i

def sourceParameter (i : Fin 17) (t : ℕ) := (cell i).seed+stride*t

private theorem seed_lt (i : Fin 17) : (cell i).seed < stride := by
  fin_cases i <;> decide +kernel

private theorem seed_injective : Function.Injective (fun i : Fin 17 => (cell i).seed) := by
  unfold Function.Injective
  decide +kernel

/-- Different entries describe disjoint full exponent progressions. -/
theorem disjoint {i j : Fin 17} {t u : ℕ}
    (same : sourceParameter i t=sourceParameter j u) : i=j := by
  have residue (k : Fin 17) (s : ℕ) : sourceParameter k s%stride=(cell k).seed := by
    have small := seed_lt k
    unfold sourceParameter stride at *
    omega
  have eq := congrArg (fun n : ℕ => n%stride) same
  rw [residue i t,residue j u] at eq
  exact seed_injective eq

private def valid (c : Cell) : Prop :=
  let x:=c.x0
  let u:=2^c.remainder*c.y0
  (exponent c.seed-9)%11=c.remainder ∧
  (3:ℕ)^((exponent c.seed-8)%32768)%131072=x ∧
  (3:ℕ)^((7*((exponent c.seed-9)/11)+3)%32768)%131072=c.y0 ∧
  0 < x ∧ 17 ≤ u ∧ c.mersenneClock ≤ 17 ∧ c.terminalClock ≤ c.remainder+17 ∧
  shortcutStep^[c.mersenneClock] (27*x-1)=shortcutStep^[c.mersenneClock] (x-1) ∧
  shortcutSlope c.mersenneClock (27*x-1)*27=shortcutSlope c.mersenneClock (x-1) ∧
  shortcutStep^[c.terminalClock+4] (16*u-17)=shortcutStep^[c.terminalClock] (27*u-17) ∧
  shortcutSlope (c.terminalClock+4) (16*u-17)=shortcutSlope c.terminalClock (27*u-17)*27

private theorem validation (i : Fin 17) : valid (cell i) := by
  fin_cases i <;> unfold valid <;> decide +kernel

private theorem power_mod (n : ℕ) :
    (3:ℕ)^n%131072=3^(n%32768)%131072 := by
  have e : n=32768*(n/32768)+n%32768 := by omega
  conv_lhs =>
    rw [e,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod,
      show (3:ℕ)^32768%131072=1 by decide +kernel]
  simp

private theorem scaled_shape {j k x y w d : ℕ} (fit : j ≤ k) (nonneg : d ≤ w*x) :
    w*(x+2^k*y)-d=(w*x-d)+2^j*(w*(2^(k-j)*y)) := by
  have split : (2:ℕ)^k=2^j*2^(k-j) := by rw [←pow_add,Nat.add_sub_of_le fit]
  have eq : w*(x+2^k*y)=w*x+2^j*(w*(2^(k-j)*y)) := by rw [split];ring
  rw [eq]
  omega

private theorem same_word {i j x y k l u : ℕ}
    (meet : shortcutStep^[i] x=shortcutStep^[j] y)
    (slope : shortcutSlope i x*k=shortcutSlope j y*l) :
    shortcutStep^[i] (x+2^i*(k*u))=shortcutStep^[j] (y+2^j*(l*u)) := by
  rw [shortcutIterate_add_pow,shortcutIterate_add_pow]
  calc
    _ = shortcutStep^[i] x+(shortcutSlope i x*k)*u := by ring
    _ = shortcutStep^[j] y+(shortcutSlope j y*l)*u := by rw [meet,slope]
    _ = _ := by ring

/-- Genuine contact on both comparisons, for every member of each of the
seventeen complete exponent progressions. -/
theorem contacts (i : Fin 17) (t : ℕ) :
    let a:=exponent (sourceParameter i t)
    let g:=(a-9)/11
    let r:=(a-9)%11
    let c:=cell i
    shortcutStep^[c.mersenneClock] (3^(a-5)-1)=shortcutStep^[c.mersenneClock] (3^(a-8)-1) ∧
    shortcutStep^[c.terminalClock+4] (16*v g r-17)=shortcutStep^[c.terminalClock] (27*v g r-17) := by
  let c:=cell i
  let A:=exponent (sourceParameter i t)
  let A0:=exponent c.seed
  let g:=(A-9)/11
  let g0:=(A0-9)/11
  let r:=(A-9)%11
  have certificate : valid c := validation i
  obtain ⟨rr,rx,ry,xpos,upos,hm,ht,hitM,slopeM,hitT,slopeT⟩ := certificate
  have shiftA : A=A0+9732096*t := by
    dsimp [A,A0,c,sourceParameter,exponent,stride]
    ring
  have boundA0 : 9 ≤ A0 := by dsimp [A0,exponent];omega
  have gShift : g=g0+884736*t := by dsimp [g,g0];rw [shiftA];omega
  have rKeep : r=c.remainder := by
    change (A0-9)%11=c.remainder at rr
    dsimp [r]
    rw [shiftA]
    omega
  have mx : (3:ℕ)^(A-8)%131072=c.x0 := by
    rw [power_mod,show (A-8)%32768=(A0-8)%32768 by rw [shiftA];omega]
    exact rx
  have my : (3:ℕ)^(7*g+3)%131072=c.y0 := by
    rw [power_mod,show (7*g+3)%32768=(7*g0+3)%32768 by rw [gShift];omega]
    exact ry
  let q:=(3:ℕ)^(A-8)/131072
  let w:=(3:ℕ)^(7*g+3)/131072
  have powx : (3:ℕ)^(A-8)=c.x0+2^17*q := by
    have e := Nat.mod_add_div ((3:ℕ)^(A-8)) 131072
    rw [mx] at e
    exact e.symm
  have powy : (3:ℕ)^(7*g+3)=c.y0+2^17*w := by
    have e := Nat.mod_add_div ((3:ℕ)^(7*g+3)) 131072
    rw [my] at e
    exact e.symm
  have xm : (3:ℕ)^(A-5)=27*3^(A-8) := by
    rw [show A-5=3+(A-8) by rw [shiftA];omega,pow_add]
    rfl
  have vp : v g r = 2^r*(3^(7*g+3)) := by
    unfold v
    rw [pow_add,pow_mul]
    rfl
  change shortcutStep^[c.mersenneClock] (3^(A-5)-1)=shortcutStep^[c.mersenneClock] (3^(A-8)-1) ∧
    shortcutStep^[c.terminalClock+4] (16*v g r-17)=shortcutStep^[c.terminalClock] (27*v g r-17)
  constructor
  · rw [xm,powx,scaled_shape hm (by omega : 1 ≤ 27*c.x0),
      show c.x0+2^17*q-1=1*(c.x0+2^17*q)-1 by simp,
      scaled_shape hm (by omega : 1 ≤ 1*c.x0)]
    simpa only [Nat.one_mul] using (same_word (k:=27) (l:=1)
      (u:=2^(17-c.mersenneClock)*q) hitM (by simpa only [Nat.mul_one] using slopeM))
  · rw [vp,powy,rKeep]
    let rr:=c.remainder
    let z:=2^rr*c.y0
    have f : 2^rr*(c.y0+2^17*w)=z+2^(rr+17)*w := by rw [pow_add];unfold z;ring
    have fl : 16*(z+2^(rr+17)*w)=16*z+2^(rr+17+4)*w := by rw [pow_add];ring
    have hv : 17 ≤ z := upos
    have hct : c.terminalClock ≤ rr+17 := ht
    have fit : c.terminalClock+4 ≤ rr+17+4 := by omega
    rw [f,fl,
      show 16*z+2^(rr+17+4)*w-17=1*(16*z+2^(rr+17+4)*w)-17 by simp,
      scaled_shape fit (by omega : 17 ≤ 1*(16*z)),
      scaled_shape hct (by omega : 17 ≤ 27*z),
      show rr+17+4-(c.terminalClock+4)=rr+17-c.terminalClock by omega]
    simpa only [Nat.one_mul] using (same_word (k:=1) (l:=27)
      (u:=2^(rr+17-c.terminalClock)*w) hitT (by simpa only [Nat.mul_one] using slopeT))

#print axioms contacts
#print axioms disjoint
end CollatzConjecture.MixedPhaseSixContacts
