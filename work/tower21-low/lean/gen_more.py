import sys, re
sys.path.insert(0,'<repo>/work/audit-R3')
sys.path.insert(0,'<repo>/work/tower21-low')
import tl
from tl import *
from decode import load
rays=load(tl.LEAN)
src=open(tl.LEAN).read()
i=src.index('def chunks'); j=src.index('private def digit')
chunks=[(int(a),int(b),c) for a,b,c in re.findall(r'\((\d+),(\d+),"([^"]*)"\)',src[i:j])]
starts=[]; pos=2
for ci,(cnt,_,_) in enumerate(chunks):
    starts.append(pos); pos+=cnt
def chunk_of(idx):
    for ci,s in enumerate(starts):
        if s<=idx<s+chunks[ci][0]: return ci
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def slope(i,x):
    o=0
    for _ in range(i):
        o+=x%2; x=T(x)
    return 3**o
CLS=[(7,20,630563),(8,24,9674531),(11,30,960575691),(12,29,159834727),(13,31,1684451579),(14,55,13284405127795279),(16,50,756949867087639),(17,41,183271732539),(18,41,413341942619)]
allr=load_rays()
out=[]; rows=[]; seen=set()
def pw(n):
    return f"2 ^ {n.bit_length()-1}" if n&(n-1)==0 else str(n)
for (h,s,R) in CLS:
    m=(h-2)//2
    cs=certs(h,s,R,allr)
    if not cs: print("SKIP",h); continue
    r=min(cs,key=lambda c:(c['a'],c['ray']))
    idx=r['ray']; sb,ss,pb,ps=rays[idx]; ci=chunk_of(idx)
    t0,M,N,a,v=r['t0'],r['M'],r['N'],r['a'],r['v']
    assert ss*M==2**a*v and N==sb+ss*t0 and v%2==1
    assert all(2**i<=slope(i,N) for i in range(a+1))
    C=1
    while N+2*2**a*v>2**(a+C): C+=1
    e=0
    while 2**(e+1+C)>3**(e+1): e+=1
    rho=0
    while not (pb+ps*t0<=2**(a+rho) and ps*M<=2**(a+rho)): rho+=1
    P0=pb+ps*t0; P=ps*M; k0=(P0-10)//144; K=P//144
    assert (243*k0+17)%2**h==0 and (243*K)%2**h==0
    w0=(243*k0+17)>>h; W=243*K>>h
    assert (3**m*w0)%2**s==R and pb%144==10 and ps%144==0 and (3**m*W)%2**s==0
    d=3**m*W>>s
    g=a+e+rho
    Mp=pw(M)
    RAYDEF=""
    if idx not in seen:
        seen.add(idx)
        RAYDEF=f"""def rayM{idx} : RequestRay := ⟨{sb}, {ss}, {pb}, {ps}⟩

theorem rayM{idx}_mem : rayM{idx} ∈ paperRequests :=
  SteepRowPaper.mem_paper_of_chunk (i := {ci}) (by decide +kernel) (by decide +kernel)

"""
    out.append(f"""/-! #### Cell {h}: ray {idx} (chunk {ci}), t0 = {t0}, a = {a}, C = {C}, e = {e}, ρ = {rho} -/

{RAYDEF}theorem pre_{h} : ∀ i, i ≤ {a} → 2 ^ i ≤ shortcutSlope i (source rayM{idx} {t0}) := by
  decide +kernel

theorem fam_{h} (q : ℕ) : InClass {h} {m} {s} {R} (parent rayM{idx} ({t0} + {Mp} * q)) := by
  have e : parent rayM{idx} ({t0} + {Mp} * q) = {P0} + {P} * q := by
    show {pb} + {ps} * ({t0} + {Mp} * q) = _
    ring
  rw [e]
  exact class_of_affine (k0 := {k0}) (w0 := {w0}) (K := {K}) (W := {W})
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨{d}, by norm_num⟩ q

/-- **Cell {h}.**  For `X ≥ 2 ^ {g+36}`, at least one sparse parent up to `X` in
`18822 * 24 * 2 ^ {g+7}` is in the merge class of cell {h} (`tower_merge_{h}`, clock {h+4+s}). -/
theorem share_{h} (X : ℕ) (large : 2 ^ {g+36} ≤ X) :
    (SymmetricShare.sparseUpTo X).card ≤
      18822 * 24 * 2 ^ {g+7} * (classUpTo (InClass {h} {m} {s} {R}) X).card :=
  class_share rayM{idx} rayM{idx}_mem (by decide) (fun t => by
      show ({pb} + {ps} * t) % 144 = 10
      omega) {t0} ({Mp}) {a} {v} {C} {e} {rho} ⟨{(v-1)//2}, rfl⟩ (by decide +kernel) pre_{h}
    (by decide +kernel) (by decide +kernel) ⟨by decide +kernel, by decide +kernel⟩ _ fam_{h} X large
""")
    rows.append((h,idx,t0,M.bit_length()-1 if M&(M-1)==0 else M,a,C,e,rho,g+7))
    print(rows[-1], file=sys.stderr)
hdr="""import Collatz.Community.Ledger.TowerMergeClassShare

/-! # Class shares for nine more merge classes (cells 7, 8, 11, 12, 13, 14, 16, 17, 18)

Sorbet182 (backlog #339): one `class_share` instance `share_h` for each class of
`TowerMergeClassShare.tower_merge_h`, built exactly as `share_9`.  The ray, `t0`, `a`, reserve
constants and sizes were produced by `work/tower21-low/lean/gen_more.py` (the logic of
`consts.py` on the shortest certificate ray of `final.py`).  Each share says: for `X` large, the
sparse set up to `X` has at most `18822 * 24 * 2 ^ n` times as many elements as the sparse
parents up to `X` lying in the class `InClass h m s R`, on which `tower_merge_h` merges the arms.
Shares of single residue classes; `StepOnS` is not reduced. -/

namespace CollatzConjecture.TowerMergeClassShareMore

open Finset Function
open CollatzConjecture.FullHorizonOccupancy CollatzConjecture.FullHorizonShare
open TriplingOneFamilySparseRequests TriplingMersenneSupport
open CollatzConjecture.TowerMergeClassShare

set_option maxRecDepth 100000

"""
ftr="\n#print axioms share_7\n#print axioms share_14\n\nend CollatzConjecture.TowerMergeClassShareMore\n"
open('TowerMergeClassShareMore.lean','w').write(hdr+"\n".join(out)+ftr)
