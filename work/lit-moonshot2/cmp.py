import sys,os,json; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from game2 import solve,verify
from collections import Counter
P=int(sys.argv[1]);K=int(sys.argv[2])
openc=[1,2]; rows=[]; share=Counter(); shold=Counter(); lost=0
for p in range(1,P+1):
    still=[]
    for v0 in openc:
        r=solve(v0,p,K,'new',12,6)
        ro=solve(v0,p,4,'old')
        if ro is not None and r is None: lost+=1
        if ro is not None and len(ro)>1: shold[v0%32 if p>=5 else -1]+=2.0**-p
        if r is None: still.append(v0); continue
        verify(v0,p,r)
        if len(r)>1:
            share[v0%32 if p>=5 else -1]+=2.0**-p
            rows.append((p,v0,r,ro is not None))
    openc=still+[v+(1<<p) for v in still]
print("classes closed by old(K4) at the same node but not by new:",lost)
print("helper classes new:",len(rows),"of which also old-closed at same depth:",sum(1 for x in rows if x[3]))
print("branch v mod 32 : new helper share inside branch | old (same tree, undercounts old where new closed earlier)")
for b in (1,5,9,13,17,21,25,29): print(b, round(share[b]*32,4), round(shold[b]*32,4))
ev=sum(s for b,s in share.items() if b%2==0 and b>=0); print("even v share of all v:",round(ev,4), "total helper share", round(sum(share.values()),4))
json.dump(rows,open(f"cmp_P{P}_K{K}.json","w"))
for p,v0,r,o in rows:
    if p<=11: print(p,v0,r,"old" if o else "NEW")
