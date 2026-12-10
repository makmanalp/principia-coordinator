"""Exact check of the height-specific receiver through the -17 class (label 28).
r = 2^h m - 1, c = 2^e 3^(7t) m - 8 with e = h+3-11t.  Chain:
  r ~T~ 4r  -G(helper 4r)->  36r-1 ~T~ 9c-1  -R(helper c)->  c ~T~ r' = 2^(h-4t) m - 1 < r."""
import random,sys
A='/private/tmp/claude-501/s/990722999094/scratchpad/numpty/arch/'
marks=[tuple(map(int,l.split())) for l in open(A+'mask.txt')]
U=[int(l.split()[2]) for l in open(A+'mixed-cover-0-15-refined-2-160000.tsv') if l[0]=='U']
T17=3**17
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,k):
    for _ in range(k): n=T(n)
    return n
def free(c): return c%9==1 and all(c%M!=res for M,res in marks)
def chain(h,m,t):
    e=h+3-11*t
    r=2**h*m-1; c=2**e*3**(7*t)*m-8; rp=2**(h-4*t)*m-1
    ok=[free(4*r), free(c), 0<c<38*r, 4*r<38*r, 0<rp<r]
    # T-merges
    ok.append(it(4*r,2)==r)
    w=2**(e-5)*3**(7*t+5)*m-61            # common point on the -17 cycle
    ok.append(it(36*r-1,4+11*t)==w and it(9*c-1,5)==w)
    ok.append(it(c,3)==2**(e-3)*3**(7*t)*m-1 and it(c,e)==3**(h-4*t)*m-1 and it(rp,h-4*t)==3**(h-4*t)*m-1)
    return ok
random.seed(1)
res={}
bad=0;tested=0
for h in range(14,330):
    ts=[t for t in range(1,60) if 6<=h+3-11*t<=39]
    good=[]
    for t in ts:
        allok=True
        for trial in range(40):
            if trial<25:
                N=random.choice(U)
                m=(N+1)*pow(2**h,-1,T17)%T17
                if m%2==0: m+=T17
                while (pow(3,h-1,4)*m)%4!=1: m+=2*T17      # phase 0
                m+=4*T17*random.randrange(0,10**6)
            else:
                m=2*random.randrange(1,10**9)+1              # any odd m with r = 7 mod 9
                while (2**h*m-1)%9!=7: m+=2
            ok=chain(h,m,t); tested+=1
            if not all(ok): allok=False; fail=ok
        if allok: good.append(t)
    res[h]=(ts,good)
hs=[h for h in res if res[h][1]]
print('heights with a verified chain:',min(hs),'..',max(hs),'count',len(hs),'missing in range',[h for h in range(min(hs),max(hs)+1) if h not in hs])
print('h=141',res[141],'h=289',res[289],'h=290',res[290],'tested',tested)
# which condition fails at h=290
h=290;t=24;m=2*10**6+1
while (2**h*m-1)%9!=7: m+=2
print('h=290,t=24:',chain(h,m,t), 'cost ratio', (2**(h+3-11*t)*3**(7*t)*m-8)/(2**h*m-1))
# e=4,5 failures for some m (marks 128|8,72,88)
