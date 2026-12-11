import sys
from fractions import Fraction as Fr
from collections import Counter
rows=[l.split() for l in open(sys.argv[1]).read().split('\n')[2:] if l.strip()]
rows=[(int(a),int(b),c.strip('-'),d.strip('-')) for a,b,c,d in rows]
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def v2(x):
    r=0
    while x%2==0: x//=2; r+=1
    return r
def cls(c):
    if c%9!=1: return ('bad',0)
    if c%288==244: return ('224',v2(56+72*(c//288)))
    if c%144==91: return ('303',v2(3*c-1))
    if c%288==82: return ('314',v2(46+162*(c//288)))
    if c%144==46: return ('213',0)
    if c%576==568: return ('235',0)
    if c%288==118: return ('313',0)
    if c%576==460: return ('325',0)
    if c%288==28: return ('225',0)
    if c%144==10: return ('214own',0)
    return ('other',0)
def gates(k):
    B=10+144*k
    (k0,M,wu,wv),=[r for r in rows if k%r[1]==r[0]]
    u=B//2; v=(81*u-1)//4
    out=[]
    ends=[]
    for x,w in ((u,wu),(v,wv)):
        for L in w:
            if L in 'GR':
                c=x if L=='G' else (x+1)//9
                out.append(c)
            x={'H':T(x),'O':T(x),'D':2*x,'I':(2*x-1)//3,'G':9*x-1,'R':(x+1)//9}[L]
        ends.append(x)
    assert ends[0]==ends[1]
    return out,(k0,M)
a=int(sys.argv[2]); 
stat=Counter(); worst=Counter(); leaves=Counter(); cnt=0; n=1; ex=[]
while cnt<400:
    v=(1<<a)*n
    if v%162==46:
        h=(v-46)//162; B=82+288*h
        d=10+(1<<(a-1))*9*n   # centre 10, s=a-1, e=2  -> X_a <-> X_{a+4}
        # verify the link numerically is done elsewhere; here compose
        g,leaf=gates((d-10)//144); leaves[leaf]+=1
        for c in g:
            nm,ht=cls(c); key=(nm,ht if nm in('224','303','314') and ht<24 else ('hi' if nm in ('224','303','314') else ''))
            stat[key]+=1; worst[key]=max(worst[key],Fr(c,B))
        if cnt<3: ex.append((n,B,d,[(c,cls(c),round(float(Fr(c,B)),4)) for c in g]))
        cnt+=1
    n+=2
print('height',a,'members',cnt,'leaves used',dict(leaves))
for k in sorted(stat,key=str): print('  gate class',k,'uses',stat[k],'max c/B %.5g'%float(worst[k]))
for e in ex: print(e)
