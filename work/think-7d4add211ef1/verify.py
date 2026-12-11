# usage: verify.py B0 beta cap "e,g,t;e,g,t;e,g,t"   -- exact certificate + replay + family predicates
import sys,json,io,contextlib,math,random,os
args=sys.argv[:]
with contextlib.redirect_stdout(io.StringIO()):
    exec(open("solve.py").read().split("if __name__==")[0])
from math import gcd
B0=int(args[1]); beta=int(args[2]); cap=float(args[3])
trip=[tuple(map(int,x.split(','))) for x in args[4].split(';')]
gs=[(e,g,G[g][0]+G[g][1]*t) for e,g,t in trip]
alpha,s,nodes,N,a,b=dp(B0,gs,beta,cap)
if len(args)>5: alpha=max(alpha,int(args[5]))
print('caller B0',B0,'h0',(B0-82)//288,'D',D(B0),'gate shifts',[(e,D(c)) for e,g,c in gs],'sum',sum(e*D(c) for e,g,c in gs))
# slopes
xs=[0,2,4,6]; ys=[1,3,5,7]
A=[0]*8; Bt=[0]*8
for j in range(4):
    d=s[j+1]-s[j]; x,y=xs[j],ys[j]
    A[y]=A[x]+N[y][0]-N[x][0]-2*d; Bt[y]=Bt[x]+N[x][1]-N[y][1]+d
    if j<3: A[y+1]=A[y]; Bt[y+1]=Bt[y]+2*gs[j][0]
assert A[7]==0 and Bt[7]==2
slope=[2**(alpha+A[i])*3**(beta+Bt[i]) for i in range(8)]
def aff(a0,m,k):
    for _ in range(k):
        assert m%2==0,'slope odd'
        if a0%2==0: a0,m=a0//2,m//2
        else: a0,m=(3*a0+1)//2,3*m//2
    return a0,m
def T(n): return n//2 if n%2==0 else (3*n+1)//2
names=['B']
for i,(e,g,c) in enumerate(gs,1): names+= ['C%d'%i,'U(C%d)'%i] if e>0 else ['U(C%d)'%i,'C%d'%i]
names.append('U(B)')
cert=dict(B=(B0,slope[0]),alpha=alpha,beta=beta,joins=[],helpers=[])
ok=True; clocks=[]
for j in range(4):
    d=s[j+1]-s[j]; x,y=xs[j],ys[j]
    i=N[x][0]-1+2*max(d,0); jj=N[y][0]-1+2*max(-d,0)
    # shorten: common extra steps can be removed while forms still agree
    ex=aff(nodes[x],slope[x],i); ey=aff(nodes[y],slope[y],jj)
    ok&= ex==ey
    while i>0 and jj>0 and aff(nodes[x],slope[x],i-1)==aff(nodes[y],slope[y],jj-1): i-=1; jj-=1
    ex=aff(nodes[x],slope[x],i)
    clocks.append((x,i,y,jj))
    print('join %d: T^%d %s = T^%d %s = %d + 2^%d*3^%d z   equal:%s'%(j+1,i,names[x],jj,names[y],ex[0],v(ex[1],2),v(ex[1],3),ex==aff(nodes[y],slope[y],jj)))
    cert['joins'].append((names[x],i,names[y],jj,ex[0],v(ex[1],2),v(ex[1],3)))
print('ALL JOINS EXACT',ok)
print('B  = %d + 2^%d*3^%d z ; h = %d + 2^%d*3^%d z'%(B0,alpha,beta,(B0-82)//288,alpha-5,beta-2))
lgB=math.log2(slope[0])
for i,(e,g,c) in enumerate(gs):
    ci=1+2*i if e>0 else 2+2*i
    m=slope[ci]; S=G[g][1]; t0=(c-G[g][0])//S
    hp=(c-82)//288
    chk=dict(gate_member=(c-G[g][0])%S==0, stride_div_gate=m%S==0, comp5=c%2304==2098 and m%2304==0, nonspecial=hp%32768!=20871 and (m//288)%32768==0,
             c_mod9=c%9==1 and m%9==0, lower_intercept=c<B0, lower_stride=m<slope[0], fee65_intercept=c<2**65*B0, fee65_stride=m<=2**65*slope[0], FloorOld=FloorS(c))
    print('C%d = %d + 2^%d*3^%d z  gate%d start t=%d (t = %d + %d z) orient %+d  log2 stride ratio %.2f'%(i+1,c,v(m,2),v(m,3),g,t0,t0,m//S,e,math.log2(m)-lgB)); print('    ',chk)
    ok&=all(v_ for k_,v_ in chk.items() if k_ not in('lower_intercept','lower_stride'))
    cert['helpers'].append((c,v(m,2),v(m,3),g,t0,e,chk['lower_intercept'] and chk['lower_stride']))
# member replay
random.seed(5); bad=0; cnt=0
for z in list(range(0,40))+[random.randrange(2**random.choice([8,64,400])) for _ in range(160)]:
    val=[nodes[i]+slope[i]*z for i in range(8)]
    assert val[7]==9*val[0]-1
    for i,(e,g,c) in enumerate(gs):
        C=val[1+2*i] if e>0 else val[2+2*i]; UC=val[2+2*i] if e>0 else val[1+2*i]
        if UC!=9*C-1 or C%9!=1 or (C-G[g][0])%G[g][1] or C<=0: bad+=1
        if not (C< 2**65*val[0]): bad+=1
    for x,i,y,jj in clocks:
        p,q=val[x],val[y]
        for _ in range(i): p=T(p)
        for _ in range(jj): q=T(q)
        bad+= p!=q
    cnt+=1
print('member replay: members',cnt,'failures',bad)
# family predicates (TwoFamilyIndependent-era data via work/footprints: Foot/LowDonors/OwnOne lists, Six, Cheap, Splice, Interior, Direct cells)
m=slope[0]; h0=(B0-82)//288; mh=m//288
def st(C,S,x0=B0,mm=m):
    g=gcd(S,mm)
    if (x0-C)%g: return 0
    return 2 if mm%S==0 else 1
def fam(I):
    r=[(st(c,s),s,c) for s,cs in I.items() for c in cs]
    return [x for x in r if x[0]==2],[x for x in r if x[0]==1]
for nm,I in (('Foot',FOOT),('ExtraCheap',XC),('Interior.Donors',INT),('OwnOne(Graded)',OWN)):
    al,so=fam(I); print('family vs %s: always-gates %d %s ; partial-gates %d %s'%(nm,len(al),[(s,c) for _,s,c in al[:2]],len(so),[(v(s,2),v(s,3)) for _,s,c in so[:4]]))
print('h0 mod 8',h0%8,'h slope div by 2^15',mh%32768==0,'h0 mod 32768',h0%32768,'(special 20871)')
print('img127 possible',st(127,288,h0,mh),' img1007 possible',st(1007,1728,h0,mh))
print('Six hits',[(a_,m_,st(a_,m_,h0,mh)) for a_,m_ in SIX if st(a_,m_,h0,mh)])
print('Cheap hits',[(a_,m_,st(a_,m_,h0,mh)) for a_,m_ in CHEAP if st(a_,m_,h0,mh)],'Splice hits',[(a_,m_,st(a_,m_,h0,mh)) for a_,m_ in SPL if st(a_,m_,h0,mh)])
print('Interior hits',[(r_,m_,st(r_,m_,h0,mh)) for r_,m_ in INTR if st(r_,m_,h0,mh)])
v0=(h0-7)//8; mv=mh//8
print('Direct cell hits (fee<=2^65)',[(a_,m_,st(a_,m_,v0,mv)) for a_,m_,fee in CELLS if fee<=2**65 and st(a_,m_,v0,mv)],'any fee',sum(1 for a_,m_,fee in CELLS if st(a_,m_,v0,mv)))
print('center: F2',F2(h0),'Middle',MiddleS(B0),'Floor',FloorS(B0),'Keep',KeepS(B0),'pexp',pexp(h0))
samp=[h0+mh*z for z in range(300)]
print('first 300 members: F2',sum(F2(h) for h in samp),'Middle&!Floor',sum(MiddleS(82+288*h) and not FloorS(82+288*h) for h in samp))
print('OK' if ok and bad==0 else 'FAIL')
json.dump(cert,open('cert_%d.json'%B0,'w'),default=str)
