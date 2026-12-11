import sys; sys.path.insert(0,'<repo>/work/dingus17')
from graph import *
sys.setrecursionlimit(10000)
from functools import lru_cache
@lru_cache(maxsize=None)
def succ(b):
    k,lv=leaves_of(b)
    if k=='h3':
        # union over alternative nodes (any landed node may pay)
        s=set()
        for l,u in lv: s|=set(helpers(l,u))
        return tuple(sorted(s))
    assert len(lv)<=1,(b,k,len(lv))
    return tuple(sorted(helpers(*lv[0]))) if lv else ()
def label(b):
    k=kind(b); return cls314(b) if k=='314' else k
best=None; found=[]
def dfs(start,b,path,depth):
    for c in succ(b):
        if c==start:
            found.append(path+[c]); return True
        if depth>1 and c<start*2**22 and c not in path:
            if dfs(start,c,path+[c],depth-1): return True
    return False
import itertools
starts=[]
for n in range(0,4000): starts+= [82+288*n,244+288*n]
cnt=0
for s in starts:
    if kind(s) in('h8+','other') : continue
    if kind(s)=='314' and (cls314(s)=='guard'): continue
    if not succ(s): continue
    cnt+=1
    if dfs(s,s,[s],4): 
        p=found[-1]; print('CYCLE',[(x,label(x)) for x in p]); 
        if len(found)>=12: break
print('starts',cnt,'cycles',len(found))
