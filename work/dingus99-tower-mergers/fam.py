import sys
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def orbit_hit(s,e,cap=10**6):
    """true orbit of x=(1+e)+3^-s in Z_(2); return (j, V) if it reaches 1 with exactly s+1 odd steps"""
    M=(1+e)*3**s+1; r=s; odd=0; vec=[]
    while odd<=s+1 and len(vec)<cap:
        if r==0 and M==1 and odd==s+1:
            return len(vec)+1, ''.join(vec)+'0', (M,r)
        if M%2==0: M//=2; vec.append('0')
        else:
            if r>0: M=(M+3**(r-1))//2; r-=1
            else: M=(3*M+1)//2
            odd+=1; vec.append('1')
    return None
def Nexit(s,e):
    M=(1+e)*3**s+1; r=s; t=0
    while r>0:
        if M%2==0: M//=2
        else: M=(M+3**(r-1))//2; r-=1
        t+=1
    return M,t
def wclass(n,e,V):
    """class of w mod 2^j such that X0 has parity vector V"""
    j=len(V); i=V.count('1'); beta=0
    for p,c in enumerate(V):
        if c=='1': beta=3*beta+2**p
    # 3^i X0 + beta = 0 mod 2^j
    m=2**j
    X0=(-beta*pow(3**i,-1,m))%m
    if e==0: w=((X0-1)*pow(3**n,-1,m))%m
    else: w=((X0-2)*pow(3**(n+1),-1,m))%m
    return w
def replay(n,e,j,w0,reps=3):
    h=3+2*n+e; s=n+5
    # w = w0 mod 2^j, 2^h w = 17 mod 243
    m2=2**j; ok=0
    wres3=(17*pow(2**h,-1,243))%243
    # CRT
    w=(w0+m2*(((wres3-w0)*pow(m2,-1,243))%243))
    for rep in range(reps):
        ww=w+rep*m2*243
        if ww%2==0: return False
        t=2**h*ww; assert (t-17)%243==0
        k=(t-17)//243; B=10+144*k
        a=B; b=9*B-1; c=7+2*n+e+j
        for _ in range(c): a=T(a); b=T(b)
        if a!=b: return False
        # check not merged one step earlier is not required
    return True
if __name__=="__main__":
    S=int(sys.argv[1]); hits={0:[],1:[]}
    for e in (0,1):
        for s in range(1,S+1):
            res=orbit_hit(s,e)
            if res: hits[e].append((s,res[0],res[1]))
    for e in (0,1):
        print("e",e,"hits",len(hits[e]),"of",S, "first:",[(s,j) for s,j,_ in hits[e][:40]])
    # replay for s>=5 (n=s-5)
    bad=0; tot=0
    for e in (0,1):
        for s,j,V in hits[e]:
            if s<5: continue
            n=s-5; w0=wclass(n,e,V); tot+=1
            if not replay(n,e,j,w0): bad+=1; print("REPLAY FAIL",e,s,j)
            if s<=12: print(f"cell n={n} e={e} h={3+2*n+e}: j={j} w={w0} mod 2^{j}  V={V}")
    print("replayed",tot,"fail",bad)
