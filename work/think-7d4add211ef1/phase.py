import sys,re,json,collections
sys.path.insert(0,'<repo>/work/footprints')
from lib2 import *
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def no(x):
    n=o=0
    while x!=1:
        o+=x&1; x=T(x); n+=1
    return n,o
def D(x):
    a=no(x); b=no(9*x-1)
    return (b[0]-2*b[1])-(a[0]-2*a[1])-4
G=[(31129325362,19327352832),(102956847922,57982058496),(64302142258,57982058496),(132185465650,77309411328),(810292663090,463856467968),(14296163122,9663676416),(655673840434,463856467968),(83629495090,57982058496),(501055017778,463856467968),(678889313074,463856467968),(833508135730,463856467968),(524270490418,463856467968),(136054711090,77309411328)]
NT=int(sys.argv[1]) if len(sys.argv)>1 else 16
pool={}
for g,(c,s) in enumerate(G):
    for t in range(NT):
        x=c+s*t; hp=(x-82)//288
        assert x%2304==2098 and (x-82)%288==0
        ok = hp%32768!=20871 and FloorS(x)
        if ok: pool.setdefault(D(x),[]).append((g,t))
        else: print('pool reject',g,t)
S1=set(pool)|{-d for d in pool}
S2={a+b for a in S1 for b in S1}
S3={a+b for a in S2 for b in S1}
print('pool size',sum(map(len,pool.values())),'shifts',sorted(pool))
if __name__=='__main__':
    VMAX=int(sys.argv[2]); out=[]
    for v in range(VMAX):
        h=7+8*v; B=82+288*h
        if not F2(h): continue
        if not MiddleS(B) or FloorS(B): continue
        d=D(B)
        cls='1' if d in S1 else '2' if d in S2 else '3' if d in S3 else '>3'
        out.append((h,d,cls))
    c=collections.Counter(x[2] for x in out); print('open Middle non-Floor callers',len(out),c)
    three=[x for x in out if x[2]=='3']; print('three-only (first 40)',three[:40])
    json.dump(out,open('callers_%d_%d.json'%(NT,VMAX),'w'))
