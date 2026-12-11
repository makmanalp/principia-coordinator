T=lambda x: x//2 if x%2==0 else (3*x+1)//2
# graph mod 27 on coprime residues, edges realized by actual integers
cop=[r for r in range(27) if r%3]
E=set()
for x in range(1,27*64):
    if x%3: E.add((x%27,T(x)%27,'R' if x%2 else 'B'))
Ep=[e for e in E if 20 not in e[:2]]
inc={r:set() for r in cop}
for a,b,c in Ep: inc[b].add(a)
print('no incoming in Gamma27 minus 20:',[r for r in cop if r!=20 and not (inc[r]-{r})], 'selfloops',[e for e in Ep if e[0]==e[1]])
# iteratively remove nodes with no incoming from other remaining nodes
rem=set(cop)-{20}; trans=[]
while True:
    dead=[r for r in rem if not any(a in rem and a!=r for a in inc[r])]
    if not dead: break
    trans+=dead; rem-=set(dead)
tail=sorted(rem); print('transient',trans,'tail',tail)
print('tail edges',sorted(e for e in Ep if e[0] in rem and e[1] in rem))
# check: every tail edge's target is in tail or 20 (closure)
bad=[e for e in E if e[0] in rem and e[1] not in rem and e[1]!=20]; print('escapes from tail',bad)
# descent-or-hit within 4 steps from tail nodes, x>1
worst=0
for x in range(2,3*10**6):
    if x%27 not in rem: continue
    y=x
    for j in range(1,10):
        y=T(y)
        if y%27==20: break
        if y<x:
            assert y%27 in rem; break
    else: raise Exception(x)
    worst=max(worst,j)
print('max steps tail descent-or-hit',worst)
# residue check mod 432: is the outcome determined by x mod 432 (for x>=2)?
import itertools
out={}
for x in range(2,432*200):
    if x%27 not in rem: continue
    y=x; seq=[]
    for j in range(1,5):
        y=T(y)
        if y%27==20: seq=('hit',j);break
        if y<x: seq=('desc',j);break
    out.setdefault(x%432,set()).add(seq if seq else None)
print('ambiguous residues mod 432:',[r for r,s in out.items() if len(s)>1][:10], 'None:',[r for r,s in out.items() if None in s][:10], len(out))
