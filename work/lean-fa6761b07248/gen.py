import sys
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def it(x,m):
    o=0
    for _ in range(m): o+=x%2; x=T(x)
    return x,o
tab={3:(3,17,2,8,1,3),4:(5,77,0,17,1,11),5:(4,13,1,11,1,4),6:(4,7,0,12,1,4),7:(6,31,-1,17,1,8),8:(5,5,2,15,1,5),9:(7,23,0,18,1,7),10:(7,13,-1,20,1,8),11:(8,19,-1,19,1,6),12:(6,1,3,16,1,2),13:(8,5,0,20,1,5),14:(9,7,1,26,9,10),15:(10,11,0,24,1,7),16:(10,7,-1,28,9,10),17:(9,1,2,25,9,6),18:(11,5,0,27,1,7),19:(10,1,1,27,9,6),21:(11,1,1,29,9,6)}
only=[int(a) for a in sys.argv[2].split(',')] if len(sys.argv)>2 else list(tab)
core=open('core.lean').read()
head,tail=core.rsplit('end CollatzConjecture.ThreeRow224TowerNormalForm',1)
out=[]
def dexp(d): return 'V' if d==0 else (f'V + {d}' if d>0 else f'V - {-d}')
for j in only:
    e,th,d,L,c,s=tab[j]
    A,O=it(179,j+2); R=O+2-e; eps=3**R*th-A-1; E=L-j-2
    M=2**E; n0=[x for x in range(M) if (3**e*x+th)%M==0][0]
    assert R-eps==d
    up=f'3 ^ ({dexp(d)}) * w - 1'
    dy=f'1 + 2 ^ (V - {s}) * w' if c==1 else f'1 + {c} * 2 ^ (V - {s}) * w'
    B='(244 + 288 * k)'
    out.append(f'''
theorem upper_j{j} (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ {j} * n) (hx : 3 ^ {e} * n + {th} = 2 ^ V * w)
    (hw : 0 < w) (hV : 1 ≤ V) :
    shortcutStep^[{j+2} + V] (9 * {B} - 1) = {up} := by
  have h := upper_core {j} {e} {th} {R} {eps} k n V w (by decide) (by decide) (by decide) hB hx hw hV
  rw [show ({j} : ℕ) + 2 + V = {j+2} + V by omega, show V + {R} - {eps} = {dexp(d)} by omega] at h
  exact h

theorem lower_j{j} (k n V w : ℕ) (hB : 56 + 72 * k = 2 ^ {j} * n) (hx : 3 ^ {e} * n + {th} = 2 ^ V * w)
    (hV : {s} < V) :
    shortcutStep^[{L}] {B} = {dy} := by
  have h := lower_core {j} {e} {th} {E} {c} {s} {n0} k n V w (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hB hx hV
  rw [show ({j} : ℕ) + 2 + {E} = {L} by omega{", one_mul" if c==1 else ""}] at h
  exact h

/-- Row 224, height {j}, `V > {s}`: callback iff `T_dyad`. -/
theorem shell_j{j} {{P : ℕ → Prop}} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n V w : ℕ)
    (hB : 56 + 72 * k = 2 ^ {j} * n) (hx : 3 ^ {e} * n + {th} = 2 ^ V * w) (hw : 0 < w) (hV : {s} < V) :
    (P {B} ↔ P (9 * {B} - 1)) ↔ (P ({dy}) ↔ P ({up})) :=
  shell_core hp _ _ _ _ _ (lower_j{j} k n V w hB hx hV) (upper_j{j} k n V w hB hx hw (by omega))
''')
open(sys.argv[1],'w').write(head+''.join(out)+'\nend CollatzConjecture.ThreeRow224TowerNormalForm\n')
