import sys
AMAX=14; BP=12; P=3**19; XR=200
S=set()
def run(a,bp,s2,Q,tag):
    st=[(a,bp,s2,Q,tag,False)]
    while st:
        a,bp,s2,Q,w,afterI=st.pop()
        if bp<0:
            r=Q%3
            if r==1: continue
            if a<AMAX: st.append((a+1,bp,s2+1,2*Q-1,w+'D',False))
            if r==0: st.append((a,bp+1,s2+1,2*Q//3,w+'I',True))
            continue
        if bp==BP:
            S.add(w); continue
        N=(pow(2,s2,P) if s2>=0 else pow(pow(2,-s2,P),-1,P))*XR+Q
        r=(N//3**bp)%3
        if r==1: continue
        if a<AMAX: st.append((a+1,bp,s2+1,2*Q-3**bp,w+'D',False))
        if r==0: st.append((a,bp+1,s2+1,2*Q,w+'I',True))
def expand(w,n):
    head,rest=w.split('|'); pre=head[:2]; rho=int(head[3:])
    k=(n-rho) if pre=='DD' else (n-1-rho)
    return pre+'I'*k+rest
run(2,0,0,0,'DDc0|'); run(1,0,-1,0,'IDc0|')
for rho in range(1,60):
    run(3,-rho,-rho+1,-1,'DDc%d|D'%rho); run(2,-rho,-rho,-1,'IDc%d|D'%rho)
print('model words at bp=12, a<=14:',len(S))
for n,t in ((41,12345),(43,999)):
    Xr=200+3**17*t; m=(Xr*pow(2,-n,3**40))%3**40
    while (3**n*m)%8!=5: m+=3**40
    y=(3**n*m-1)//4
    B=set(); st=[(y,0,0,'')]
    while st:
        x,a,b,w=st.pop()
        if b==n+BP: B.add(w); continue
        if a<AMAX: st.append((2*x,a+1,b,w+'D'))
        if (2*x-1)%3==0: st.append(((2*x-1)//3,a,b+1,w+'I'))
    M=set(expand(w,n) for w in S)
    print('n',n,'brute words',len(B),'equal sets:',B==M, len(B-M),len(M-B))
