# Refined thin-family theorem (worker Numpty, think-28e8fa9c0dd9).
# x = x0 + 3^E w, B=(x+1)/9, L=floor(log2 B).  Claim: if
#  (A) x0 has no ancestor y0>=1 with K*y0 <= B0=(x0+1)/9, and
#  (B') (2^mu*w+2) * 2^(L+1-mu) * K > 3^(L+1-mu) * (B+K)   [or mu > L+1],
#       mu = mu(E) = least m such that some z0>=1 has T^m(z0)=x0 with exactly E odd steps, z0 odd,
# then no y>=1 with K*y<=B and T^i(y)=x for some i<=L+1.
import sys, random
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def mu(x0,E,slack):
    # least number of backward steps with exactly E odd-back steps (ending on one); search m <= 1.585E+slack
    import math
    Mmax=int(E*math.log2(3)+slack)
    best=None; stack=[(x0,0,0)]; visited=0
    while stack:
        u,o,m=stack.pop(); visited+=1
        if o==E:
            if best is None or m<best: best=m
            continue
        lim=(best-1) if best is not None else Mmax
        if m+(E-o)>lim: continue
        stack.append((2*u,o,m+1))
        if u%3==2: stack.append(((2*u-1)//3,o+1,m+1))
    return best,visited,Mmax
def condA(x0,K):
    B0=(x0+1)//9
    for y in range(1,B0//K+1):
        z=y;seen=0
        while z!=1 and seen<10**5:
            if z==x0: return False
            z=T(z);seen+=1
    return True
def condB(x0,E,w,K,m):
    x=x0+3**E*w; B=(x+1)//9; L=B.bit_length()-1
    if m is None: return None
    r=L+1-m
    if r<0: return True
    return (2**m*w+2)*2**r*K > 3**r*(B+K)
def brute(x,K):
    B=(x+1)//9; lim=B//K; f=B.bit_length()
    def rec(u,f):
        if 0<u<=lim: return True
        if f==0: return False
        if u*2**f>lim*3**f: return False
        if u%3==2 and rec((2*u-1)//3,f-1): return True
        return rec(2*u,f-1)
    return rec(x,f)
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='val':
        random.seed(int(sys.argv[2])); K=int(sys.argv[3]); stats={}
        for trial in range(int(sys.argv[4])):
            x0=9*random.randrange(1,4000)-1; E=random.randrange(2,12); w=random.randrange(1,300)
            x=x0+3**E*w
            A=condA(x0,K); m,_,_=mu(x0,E,40); Bp=condB(x0,E,w,K,m) if m is not None else True
            br=brute(x,K)
            key=(A,Bp,br); stats[key]=stats.get(key,0)+1
            if A and Bp and br: print('COUNTEREXAMPLE',x0,E,w)
        print('K',K,'(A,B\',brute):count',stats)
    if mode=='mu':
        a0=102080177;B0=10+144*a0;x0=9*B0-1
        import math
        for E in range(int(sys.argv[2]),int(sys.argv[3])):
            m,vis,Mmax=mu(x0,E,float(sys.argv[4]))
            print('E',E,'mu',m,'delta=mu-1.585E',None if m is None else round(m-E*math.log2(3),2),'Mmax',Mmax,'visited',vis,flush=True)
