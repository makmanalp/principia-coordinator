import sys, math
from math import comb, log2
sys.setrecursionlimit(100000)
LAM=log2(3); L0=log2(1026/16)
P17=3**17
XR=200
ETA=float(sys.argv[1]) if len(sys.argv)>1 else 1e-6
RHOMAX=int(sys.argv[2]) if len(sys.argv)>2 else 39
AMAXLO=int(sys.argv[3]) if len(sys.argv)>3 else 8
def succ(s2,bp):  # alpha=2^s2/3^bp < 16/1026
    if s2>=0: return 1026*2**s2 < 16*3**bp
    return 1026*3**0 < 16*3**bp*2**(-s2)
def shadow_bound(s2,rho,q):
    # boundary descendants: am more D's, rho more I's
    tot=0.0; qq=abs(q)+1
    am=0
    while True:
        c1=qq*2.0**am*(0.75)**rho
        if c1>=2-1e-9:
            c2=comb(am+rho-1,rho-1) if rho>=1 else 1
            cnt=min(c1,c2)
            L=s2+am+rho+L0
            per=min(1.0,P17*2.0**(-2*L))
            tot+=cnt*per
            if am>400 or (cnt*per<1e-30 and am>50): break
        am+=1
        if am>600: break
    return tot
stats=dict(nodes=0,succ_det=[],tail_det=0.0,tail_sh=0.0,T_rand=0.0,nrand=0,maxa=0)
rand_entries=[]
def run(a,bp,s2,Q,tag):
    stack=[(a,bp,s2,Q,'')]
    while stack:
        a,bp,s2,Q,w=stack.pop()
        stats['nodes']+=1
        stats['maxa']=max(stats['maxa'],a)
        if bp<0:
            r=Q%3
            if r==1: continue
            b=shadow_bound(s2,-bp,Q)
            if b<ETA:
                stats['tail_sh']+=b; continue
            stack.append((a+1,bp,s2+1,2*Q-1,w+'D'))
            if r==0:
                stack.append((a,bp+1,s2+1,2*Q//3,w+'I'))
            continue
        # bp>=0 determined phase: u*3^bp = 2^s2 X + Q
        if bp<=17 and succ(s2,bp):
            stats['succ_det'].append((tag,w,a,bp)); continue
        gap=s2-bp*LAM+L0
        assert abs(gap)>1e-5
        if bp==17:
            stats['T_rand']+=2.0**(-2*gap); stats['nrand']+=1
            rand_entries.append((a,bp,s2,Q,tag+w)); continue
        M=3**(bp+1)
        N=(pow(2,s2,P17*9) if s2>=0 else pow(pow(2,-s2,P17*9),-1,P17*9))*XR+Q
        assert N%(3**bp)==0
        r=(N//3**bp)%3
        if r==1: continue
        b=3.0**(17-bp)*2.0**(-2*gap)
        if b<ETA:
            stats['tail_det']+=b; continue
        stack.append((a+1,bp,s2+1,2*Q-3**bp,w+'D'))
        if r==0:
            stack.append((a,bp+1,s2+1,2*Q,w+'I'))
# C1 chain end (X): a=2,bp=0,s2=0,Q=0
run(2,0,0,0,'DD I^n | ')
# C2 chain end X/2: dead (100 = 1 mod 3) -> run handles
run(1,0,-1,0,'ID I^(n-1) | ')
for rho in range(1,RHOMAX+1):
    # exit by D from u=(3/2)^rho X : q=-1 after D, s2=-rho+1
    run(3,-rho,-rho+1,-1,'DD I^(n-%d) D | '%rho)
    run(2,-rho,-rho-1+1,-1,'ID I^(n-1-%d) D | '%rho)
# exits rho>RHOMAX: bound sum_{rho>RHOMAX} 2 chains
big=0.0
for rho in range(RHOMAX+1,RHOMAX+400):
    for sh in (0,1):  # C1: a_b=2+a_s, s2_b=a_s ; C2: s2_b=a_s-1
        b=shadow_bound(-rho+1-sh,rho,-1)
        big+=b
print(stats['nodes'],'nodes; maxa',stats['maxa'])
print('determined successes',stats['succ_det'][:20],len(stats['succ_det']))
print('tail_det',stats['tail_det'],'tail_sh',stats['tail_sh'],'T_rand',stats['T_rand'],'nrand',stats['nrand'],'big-rho',big)
print('TOTAL upper bound', stats['tail_det']+stats['tail_sh']+stats['T_rand']+big)
rand_entries.sort()
for e in rand_entries[:12]: print(e[0],e[2],e[4], 2.0**(-2*(e[2]-17*LAM+L0)))
import pickle; pickle.dump(rand_entries,open('rand.pkl','wb'))
