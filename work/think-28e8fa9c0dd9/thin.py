# Thin-family theorem checks for think-28e8fa9c0dd9 (worker Numpty).
# x0 = 9*B0-1, B0 = 10+144*a0, a0 = 102080177.  Family: B = B0 + 144*3^F*v, x = x0 + 3^E*w, E=F+4, w=16v.
import sys, math
sys.setrecursionlimit(100000)
K=196609; a0=102080177; B0=10+144*a0; x0=9*B0-1
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def condA():
    # no ancestor y0 >= 1 of x0 with K*y0 <= B0  (every y0 <= B0/K is iterated to 1)
    lim=B0//K; bad=[]
    for y in range(1,lim+1):
        z=y
        while z!=1:
            if z==x0: bad.append(y);break
            z=T(z)
    return lim,bad
def condB(E,W):
    # nodes z0 of the backward tree of x0 right after exactly E odd-back steps with z0 < C
    C=(x0*W)//9 + (x0*(x0+1))//3**(E+2) + 1
    found=[];cnt=[0]
    stack=[(x0,0)]
    while stack:
        u,o=stack.pop(); cnt[0]+=1
        r=E-o
        if o==E:
            if u<C: found.append(u)
            continue
        if u*2**r >= (C+1)*3**r: continue
        stack.append((2*u,o))
        if u%3==2: stack.append(((2*u-1)//3,o+1))
    return found,cnt[0]
def live0(B):
    n=4*B-1;x=n
    for f in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
if __name__=='__main__':
    if sys.argv[1]=='A': print('condA: lim,bad =',condA())
    if sys.argv[1]=='B':
        W=int(sys.argv[2])
        for E in range(int(sys.argv[3]),int(sys.argv[4])):
            f,c=condB(E,W); print('E',E,'W',W,'bad nodes',len(f),f[:3],'visited',c,flush=True)
