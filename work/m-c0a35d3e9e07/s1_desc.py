# Descendants of c_j = 3700+1990656 j under: node 16 (row-224 h3) then the unchanged (II) menus.
# Stops at row-224 heights 3,4,5,7 (unpaid in (II)); reports any return to the b- or c-family.
import sys; sys.path.insert(0,'<repo>/work/dingus17')
from graph import *
from collections import Counter
def inB(x): return x>=1234 and (x-1234)%663552==0
def inC(x): return x>=3700 and (x-3700)%1990656==0
node16=[n for n in N if n['seed']==6 and n['period']==216][0]
def desc(j,skipB=True):
    c=3700+1990656*j; u=(c-3700)//124416
    start=[g[0]+g[1]*u for g in node16['gates']]
    seen={}; stack=[(x,1) for x in start]; stops=Counter(); ret=[]
    while stack:
        x,d=stack.pop()
        if x in seen: continue
        seen[x]=d
        if inC(x): ret.append(('C',x,d)); continue
        if inB(x):
            ret.append(('B',x,d))
            if skipB: continue
        k,ls=leaves_of(x)
        if k in('h3','h4','h5','h7','h8+','other'): stops[k]+=1; continue
        if not ls: stops['unpaid-'+k+'-'+(cls314(x) if k=='314' else '')]+=1; continue
        l,p=ls[0]
        for y in helpers(l,p): stack.append((y,d+1))
    return seen,stops,ret
if __name__=='__main__':
    for j in range(int(sys.argv[1]) if len(sys.argv)>1 else 12):
        seen,stops,ret=desc(j)
        print(j,len(seen),dict(stops),ret[:6],max(seen.values()))
