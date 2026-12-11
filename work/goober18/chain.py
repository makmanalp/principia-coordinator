import sys
sys.path.insert(0,'<repo>/work/dingus14')
import os; os.chdir('<repo>/work/dingus14')
from rows import ROWS
import re
src=open('TwoHelperBook.lean',encoding='utf8').read()
FULL=[tuple(int(x) if x.isdigit() else x=='true' for x in m.groups()) for m in re.finditer(r'⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(true|false),(true|false),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩',src)]
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def endpoint(c,s,j):
    assert s%(2**j)==0,('nonuniform',j)
    odd=0
    for _ in range(j):
        odd+=c%2; c=T(c)
    return (c,3**odd*(s>>j))
def v2(n):
    a=0
    while n%2==0:n//=2;a+=1
    return a
def up(f): return (9*f[0]-1,9*f[1])
FREE={9:('D',20),13:('E',24),19:('D',23),26:('D',25),45:('D',26),7:('E',28)}
for v,(free,m) in FREE.items():
    b,bs,d,ds,e,es,da,ea,i,j,k,l,p,q,mD,mE=FULL[v]
    B=(b,bs);Dd=(d,ds);E=(e,es)
    lim=lambda f,a: up(f) if a else f
    # contacts
    assert endpoint(*B,i)==endpoint(*lim(Dd,da),j)
    assert endpoint(*lim(Dd,not da),k)==endpoint(*lim(E,not ea),l)
    assert endpoint(*lim(E,ea),q)==endpoint(*up(B),p)
    F=Dd if free=='D' else E
    assert endpoint(*F,m)==endpoint(*up(F),m)
    # minimal merger clock
    mm=min(x for x in range(m+1) if endpoint(*F,x)==endpoint(*up(F),x))
    print('row',v,'h class', 'H1' if ((b-82)//288)%2==0 else 'H2','free',free,'clock',m,'min',mm,'v2 slopes B,D,E',v2(bs),v2(ds),v2(es),'da,ea',da,ea,'ijklpq',i,j,k,l,q,p)
    if free=='D':
        # B ~ limb(D,da) --free--> limb(D,!da) ~ limb(E,!ea) ; limb(E,ea) ~ 9B-1
        # T^i B = T^j X, T^k X' = T^l Y with T^m X = T^m X'
        M=max(j,k,m)
        cB=i+(M-j); cE=l+(M-k)
        print('  one-donor through E: T^%d B = T^%d %s ; T^%d %s = T^%d (9B-1)'%(cB,cE,'E' if ea else '9E-1',q,'9E-1' if ea else 'E',p))
        try:
            assert endpoint(*B,cB)==endpoint(*lim(E,not ea),cE); print('   uniform affine identity OK', endpoint(*B,cB))
            print('   Chain: caller',B,'start',cB,'hop',(E,'backwards=%s'%(not ea),cE,q),'end',p)
        except AssertionError as ex: print('   NOT uniform',ex, 'need 2^%d|bs(v2=%d), 2^%d|es(v2=%d)'%(cB,v2(bs),cE,v2(es)))
        don=E;dn='E'
    else:
        # limb(D,!da) ~ limb(E,!ea) --free--> limb(E,ea) ~ 9B-1 : T^k X = T^l Y, T^q Y' = T^p U
        M=max(l,q,m)
        cD=k+(M-l); cU=p+(M-q)
        print('  one-donor through D: T^%d B = T^%d %s ; T^%d %s = T^%d (9B-1)'%(i,j,'9D-1' if da else 'D',cD,'D' if da else '9D-1',cU))
        try:
            assert endpoint(*lim(Dd,not da),cD)==endpoint(*up(B),cU); print('   uniform affine identity OK',endpoint(*up(B),cU))
            print('   Chain: caller',B,'start',i,'hop',(Dd,'backwards=%s'%da,j,cD),'end',cU)
        except AssertionError as ex: print('   NOT uniform',ex,'need 2^%d|ds(v2=%d), 2^%d|bs(v2=%d)'%(cD,v2(ds),cU,v2(bs)))
        don=Dd;dn='D'
    # thresholds at helper fee f=2^30: min caller price p with f*x<p*b and f*xs<=p*bs
    f=2**30
    def thr(x,xs): return max(f*x//b+1,-(-f*xs//bs))
    print('  fee thresholds (helper fee 2^30): two-helper',max(thr(d,ds),thr(e,es)),' one-donor(%s)'%dn,thr(*don),' ratio B/donor const %.4f slope %.4f'%(b/don[0],bs/don[1]), 'donor%9',don[0]%9,don[1]%9,'donor<caller',don[0]<b and don[1]<=bs)
