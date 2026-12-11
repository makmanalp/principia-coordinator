"""Independent integer-level check of a certificate file (not via the affine checker), plus the M_e / L_E identities."""
import re,sys
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def parse(s):
    pos=[0]
    def p():
        assert s[pos[0]]=='('; pos[0]+=1
        if s.startswith('.leaf',pos[0]):
            m=re.match(r'\.leaf "([^"]*)"\)',s[pos[0]:]); pos[0]+=m.end(); return ('L',m.group(1))
        k=2 if s.startswith('.two',pos[0]) else 3
        pos[0]+= 5 if k==2 else 7
        ch=[]
        for i in range(k):
            ch.append(p())
            if s[pos[0]]==' ': pos[0]+=1
        assert s[pos[0]]==')'; pos[0]+=1
        return (str(k),)+tuple(ch)
    return p()
def run(word,x,M,r):
    for ch in word:
        if ch=='A': assert x%2==1 and T(x-1)==(x+1)//2-1; x=(x+1)//2
        elif ch=='a': y=2*x-1; assert T(y-1)==x-1; x=y
        elif ch=='B': assert x%2==0 and x>0 and T(x-1)==3*x//2-1; x=3*x//2
        elif ch=='b': assert x%3==0; y=2*x//3; assert y>0 and T(y-1)==x-1; x=y
        elif ch=='J': assert x%4==3; assert T(T(x-1))==T(T(3*x-1))  ; x=3*x
        elif ch=='k': assert x%3==0 and (x//3)%4==3; x//=3
        elif ch=='j': assert x%3==0; c=x//3; assert c%4==1 and c%M==r and c>=5; x=c
        else: raise ValueError
    return x
def check(tr,a,b,M,r,st):
    if tr[0]=='L':
        st[0]+=1
        for t in list(range(40))+[10**6+7,3**30+t0 if (t0:=5) else 0]:
            x=a*t+b; y=run(tr[1],x,M,r); assert 2<=y<x,(a,b,t)
        return
    k=int(tr[0])
    for i in range(k): check(tr[1+i],k*a,b+i*a,M,r,st)
for f,M,r in [('cert_E3.txt',16,1),('cert_E4.txt',64,1),('cert_M1.txt',16,9),('cert_M2.txt',64,33),('cert_M3.txt',256,129)]:
    tr=parse(open(f).read()); st=[0]; check(tr,1,3,M,r,st)
    # every x in 3..5000 lies in exactly one leaf by construction of splits; leaves counted
    print(f,'M',M,'r',r,'leaves',st[0],'integer replay OK')
# identities: crest c ≡ 2*4^e+1 mod 4^(e+1):  c-1 ~ u,  3c-1 ~ T(3^e u), u odd
def orb(n,k):
    for _ in range(k): n=T(n)
    return n
for e in range(1,7):
    for t in range(0,200):
        u=2*t+1; c=4**(e+1)*t+2*4**e+1
        assert orb(c-1,2*e+1)==u and orb(3*c-1,2*e+2)==T(3**e*u)
    for s in range(1,200):
        c=4**e*s+1
        assert orb(c-1,2*e)==s and orb(3*c-1,2*e)==3**(e+1)*s+2
print('identities M_e, L_(e+1) OK for e=1..6')
