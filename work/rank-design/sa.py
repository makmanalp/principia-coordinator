import re,json
from fractions import Fraction as F
D='<scratch>/d3/'
t=open(D+'ThreeRow314StoppedArms.lean').read()
def v2(x):
    n=0
    while x%2==0: x//=2;n+=1
    return n
def cls(c0,K):
    out=set()
    for k in range(4096):
        c=c0+K*k
        if c%288==244: out.add('224h%d'%min(v2(56+72*(c//288)),8))
        elif c%144==91: out.add('303h%d'%min(v2(3*c-1),7))
        elif c%288==82:
            h=c//288; out.add('314o%dc%d'%(min(v2(46+162*h),6),min(v2(56+216*h),7)))
        else: out.add('other')
    return sorted(out)
parts=re.split(r'\ntheorem (\w+_stopped)',t)
res={}
for i in range(1,len(parts),2):
    name=parts[i]; body=parts[i+1]
    m=re.search(r'TriplingAgreementBelowWith ThreeCompanionSevenRank.W P \((\d+) \+ (\d+) \* t\)',body)
    a,s=int(m[1]),int(m[2])
    gs=re.findall(r'gate hp \(b := [^)]*\) \(c0 := (\d+)\) \(A := (\d+)\) \(e := (\d+)\) \(K := (\d+)\)',body)
    L=[]
    for c0,A,e,K in gs:
        c0,A,e,K=map(int,(c0,A,e,K)); assert 2**A*3**e==K
        r=max(F(c0,a),F(K,s))
        L.append(dict(c0=c0,A=A,e=e,K=K,cls=cls(c0,K),ratio=float(r),rn=r.numerator,rd=r.denominator))
    res[name]=dict(a=a,s=s,gates=L)
    print(name,a,s,len(L))
    from collections import Counter
    cn=Counter(); mx={}
    for g in L:
        k='|'.join(g['cls']); cn[k]+=1; mx[k]=max(mx.get(k,0),g['ratio'])
    for k in sorted(cn): print('   %-40s n=%2d max ratio %.4g'%(k,cn[k],mx[k]))
json.dump(res,open('sa.json','w'))
