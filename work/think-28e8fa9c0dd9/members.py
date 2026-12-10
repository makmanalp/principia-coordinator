import sys, math
sys.path.insert(0,'<repo>/work/think-28e8fa9c0dd9')
from thin2 import T, condB
K=196609; a0=102080177; B0=10+144*a0; x0=9*B0-1
MU={29:41,30:42,31:45,32:46,33:47,34:50,35:52,36:53,37:56,38:57,39:60,40:62}
def live0(B):
    n=4*B-1;x=n
    for f in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
def wmax(E,m):
    # largest w (binary search) with condB true for all w' <= w (condB is monotone decreasing in w? check by scan of powers)
    lo=1;hi=1
    while condB(x0,E,hi,K,m): hi*=2
    while hi-lo>1:
        mid=(lo+hi)//2
        if condB(x0,E,mid,K,m): lo=mid
        else: hi=mid
    return lo
if __name__=='__main__':
    if sys.argv[1]=='wmax':
        for E,m in MU.items():
            w=wmax(E,m); print('E',E,'mu',m,'w_max',w,'log2 %.2f'%math.log2(w),'v_max',w//16)
        for E in (100,300,1000,5000):
            m=int(E*math.log2(3))+1; w=wmax(E,m); print('generic E',E,'mu>=',m,'w_max log2 %.2f'%math.log2(w))
    if sys.argv[1]=='live':
        E=int(sys.argv[2]); F=E-4; V=int(sys.argv[3]); m=MU[E]; n=0; cert=0; mx=0
        for v in range(1,V):
            B=B0+144*3**F*v
            if not live0(B): continue
            n+=1
            if condB(x0,E,16*v,K,m): cert+=1; mx=max(mx,B)
        print('E',E,'F',F,'v<',V,'live',n,'certified no-upper-ancestor',cert,'max certified B bits',mx.bit_length(),flush=True)
