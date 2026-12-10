import sys
P=3**40; XR=200
# (1) verify the a=16 word + I^18 on actual integers
suf='DIDDIDDDIIDIIDIDDDIDIIIIIIDIIII'+'I'*18
# model: start at C1 exit rho=1 after D: bp=-1,s2=0,q=-1
bp=-1;s2=0;Q=-1
for ch in suf:
    if bp<0:
        if ch=='D': Q=2*Q-1
        else: assert Q%3==0; Q=2*Q//3; bp+=1
    else:
        if ch=='D': Q=2*Q-3**bp
        else: Q=2*Q; bp+=1
    s2+=1
print('bp',bp,'s2',s2,'alpha<16/1026:',1026*2**s2<16*3**bp, 'alpha*64.125=',2**s2/3**bp*64.125)
X0=(-Q*pow(2,-s2,3**bp))%3**bp
print('X0 mod 3^17 =',X0%3**17,' class modulus 3^%d'%bp)
for n in (41,58):
    m=(X0*pow(2,-n,3**bp))%3**bp
    while (3**n*m)%8!=5: m+=3**bp
    X=2**n*m; x=(3**n*m-1)//4
    w='DD'+'I'*(n-1)+'D'+suf; ok=True
    for ch in w:
        if ch=='D': x=2*x
        else:
            if (2*x-1)%3: ok=False;break
            x=(2*x-1)//3
    print('n',n,'legal',ok,'D count',w.count('D'),'38-interval 1026*Q<16X-14:',1026*x<16*X-14,'ratio X/(Q+1)=',X/(x+1))
# (2) R-pattern scan in determined phase: alpha<16/3, u=9 mod 81, 128|u (last I-run>=7 or on chain)
AMAX=16; hits=[]; cnt=0
def run(a,bp,s2,Q,tag,irun):
    global cnt
    st=[(a,bp,s2,Q,tag,irun)]
    while st:
        a,bp,s2,Q,w,irun=st.pop(); cnt+=1
        if bp<0:
            r=Q%3
            if r==1: continue
            if a<AMAX: st.append((a+1,bp,s2+1,2*Q-1,w+'D',0))
            if r==0: st.append((a,bp+1,s2+1,2*Q//3,w+'I',irun+1))
            continue
        if bp>13: continue
        N=(pow(2,s2,P) if s2>=0 else pow(pow(2,-s2,P),-1,P))*XR+Q
        u=(N//3**bp)%81
        al = (3*2**s2<16*3**bp) if s2>=0 else (3<16*3**bp*2**(-s2))
        if al and u==9 and irun>=7: hits.append((a,bp,s2,w))
        r=u%3
        if r==1: continue
        if a<AMAX: st.append((a+1,bp,s2+1,2*Q-3**bp,w+'D',0))
        if r==0: st.append((a,bp+1,s2+1,2*Q,w+'I',irun+1))
run(2,0,0,0,'DDc0|',99); run(1,0,-1,0,'IDc0|',99)
for rho in range(1,45):
    run(3,-rho,-rho+1,-1,'DDc%d|D'%rho,0); run(2,-rho,-rho,-1,'IDc%d|D'%rho,0)
print('R-pattern nodes (a<=16, <=13 I past boundary):',len(hits),hits[:10],'nodes scanned',cnt)
# chain nodes themselves: u=(3/2)^rho X (C1), (3/2)^rho X/2 (C2), rho<=4 (alpha<16/3)
for rho in range(0,5):
    for nm,half in (('C1',1),('C2',2)):
        u=(3**rho*XR*pow(2**rho*half,-1,3**17))%81
        print(nm,rho,'u mod 81 =',u, 'alpha=',1.5**rho/half)
