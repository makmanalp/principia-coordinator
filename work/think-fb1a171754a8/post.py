"""Refine one-hop records (old-bundle gates: Interior + all ExtraCheap) to the hosted
Row314LocalizedFootprints.LowDonors = Called or JointInterior.Donors or DirectSupport.Donors or VirtualLocalRays.Donors.
usage: post.py in.csv[.gz] out.csv"""
import sys, json, math, gzip, csv
from fractions import Fraction
B=19051242651603663922; BS=504857282956046106624
hd=json.load(open('hosted_donors.json'))
fam={'C':hd['Called'],'D':hd['DirectSupport'],'V':hd['VirtualLocal']}
old=json.load(open('../footprints/donors.json'))['ExtraCheap']
pm={}
for S0,C0 in old: pm.setdefault(S0,set()).add(C0)
child={}  # (S0,C0) -> S -> {C:tag}
for tag,xs in fam.items():
    for S,C in xs:
        for S0,cs in pm.items():
            if S%S0==0 and C%S0 in cs:
                child.setdefault((S0,C%S0),{}).setdefault(S,{}).setdefault(C,tag)
print('parents with hosted children',len(child),'of',len(old),flush=True)
cache={}
def idx(S0,C0,S,g):
    k=(S0,C0,S,g)
    if k not in cache:
        d={}
        for C,tag in child[(S0,C0)][S].items(): d.setdefault(C%g,[]).append((C,tag))
        cache[k]=d
    return cache[k]
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def It(n,k):
    for _ in range(k): n=T(n)
    return n
inp=sys.argv[1]; f=gzip.open(inp,'rt') if inp.endswith('.gz') else open(inp)
out=[]; nondy=0; nE=nI=0
for row in csv.DictReader(f):
    dt=int(row['period']);t=int(row['t']);k=int(row['clock']);a=int(row['a']);o=int(row['direct'])
    H=int(row['H']);inc=int(row['HS']);S0=int(row['gate_mod']);C0=int(row['gate_res']);tag=row['tag']
    if tag=='I': nI+=1; out.append((dt,t,k,a,o,H,inc,S0,C0,'I')); continue
    nE+=1
    for S in child.get((S0,C0),()):
        g=math.gcd(inc,S)
        for C,tg in idx(S0,C0,S,g).get(H%g,()):
            per=S//g
            q=((C-H)//g*pow(inc//g,-1,per))%per if per>1 else 0
            if per&(per-1): nondy+=1; continue
            out.append((dt*per,t+dt*q,k,a,o,H+inc*q,inc*per,S,C,tg))
out.sort()
import random; random.seed(2)
for rec in (out if len(out)<20000 else random.sample(out,20000)):
    dt,t,k,a,o,H,inc,S,C,tg=rec
    for v in (0,1,3):
        tt=t+dt*v; b=B+BS*tt; h=H+inc*v
        assert 0<h<b and h%2304==2098 and h%S==C and h%9==1 and h%9437184!=6010930
        lo,hi=It(b,k),It(9*b-1,k)
        if o: assert It(h,a)==lo and It(9*h-1,a)==hi
        else: assert It(h,a)==hi and It(9*h-1,a)==lo
def measure(recs):
    sn={}; tt=Fraction(0); n=0
    for rec in recs:
        dt,t=rec[0],rec[1]
        if any(t%m in rows for m,rows in sn.items()): continue
        sn.setdefault(dt,set()).add(t); tt+=Fraction(1,dt); n+=1
    return tt,n
print('input: I',nI,'E',nE,' hosted records',len(out),' non-dyadic dropped',nondy)
for name,sel in (('all hosted',None),('Interior','I'),('Called','C'),('DirectSupport','D'),('VirtualLocal','V')):
    m,n=measure([r for r in out if sel is None or r[9]==sel])
    print('%-14s classes %7d  measure %s = %.4e'%(name,n,m,float(m)))
for A in (0,4,8,12,16,20,24,28,32,36):
    m,n=measure([r for r in out if r[3]<=A]); print(' a<=%d: %.4e'%(A,float(m)),end=';')
print()
with open(sys.argv[2],'w') as g:
    g.write('period,t,clock,a,direct,H,HS,gate_mod,gate_res,tag\n')
    for r in out: g.write(','.join(map(str,r))+'\n')
