# Certificates for the chain test. usage: cert.py <popclasses.json> <D> <out.jsonl>
# one line per covering class: {"r":..,"m":..,"pop":count mod 2^K,"path":[10,["g",9],9,["m"],11,...]}
import sys,json
from collections import deque
sys.path.insert(0,'<repo>/work/think-517bb2bb13fa')
sys.setrecursionlimit(10000)
from dy import *
from gates import *
pop=Trie()
for r,k in json.load(open(sys.argv[1])): add(pop,r,k)
D=int(sys.argv[2]); K=max(D,29)
AFF=[1,3,4,5,7,8,9,11,12]
N0=nodes(); FULL=Trie(); FULL.full=True
out=open(sys.argv[3],'w')
def path(st):
    adj={i:[] for i in range(17)}
    for g in AFF: adj[g].append((g+1,['g',g])); adj[g+1].append((g,['g',g]))
    seen={}
    for i in range(17): seen.setdefault(st[i],[]).append(i)
    for grp in seen.values():
        for a in grp:
            for b in grp:
                if a!=b: adj[a].append((b,['m']))
    prev={10:None}; q=deque([10])
    while q:
        a=q.popleft()
        if a==11: break
        for b,lab in adj[a]:
            if b not in prev: prev[b]=(a,lab); q.append(b)
    if 11 not in prev: return None
    p=[11]; a=11
    while prev[a] is not None:
        a,lab=prev[a]; p+= [lab,a]
    return p[::-1]
tot=[0,0]
def rec(m,r,st,p):
    pa=path(st)
    if pa is not None:
        c=count(p,m,K); tot[0]+=c; tot[1]+=1
        out.write(json.dumps({'r':r,'m':m,'pop':c,'path':pa})+'\n'); return
    if m==D: return
    for b in (0,1):
        q=FULL if p.full else p.ch[b]
        if q is None: continue
        ns=[]
        for v,s in st:
            v+=s*b
            ns.append((v>>1,s) if v&1==0 else ((3*v+1)>>1,3*s))
        rec(m+1,r|(b<<m),ns,q)
rec(0,0,N0,pop)
print('D',D,'classes',tot[1],'covered',tot[0],'mod 2^%d'%K)
